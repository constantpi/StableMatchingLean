import StableMatching.Rotation.ConstructExpose
import StableMatching.Rotation.Execution

namespace StableMatching
namespace SMP
namespace Rotation

/-- 相手が異なるかどうかの `Decidable` インスタンス。 -/
instance isChangedPartnerDecidable
    {smp : SMP n}
    (M N : StableMatching smp)
    (m : Man smp) :
    Decidable (is_changed_partner M N m) := by
  unfold is_changed_partner
  infer_instance

/-- `ChangedMan M N` の `DecidableEq` インスタンス。 -/
instance changedManDecidableEq
    {smp : SMP n}
    (M N : StableMatching smp) :
    DecidableEq (ChangedMan M N) := by
  unfold ChangedMan
  infer_instance

/-- `ChangedMan M N` の `Fintype` インスタンス。 -/
instance changedManFintype
    {smp : SMP n}
    (M N : StableMatching smp) :
    Fintype (ChangedMan M N) := by
  unfold ChangedMan
  infer_instance

/-- `revPath`（新しい順）から `target` に到達する直前までの要素を取り出す。 -/
def takeUntil {α : Type*} [DecidableEq α] (target : α) : List α → List α
  | [] => []
  | x :: xs => if x = target then [] else x :: takeUntil target xs

/-- `revPath`（新しい順）が `head` の直前までの `f` の軌道であること。 -/
def IsRevOrbit {α : Type*} (f : α → α) : α → List α → Prop
  | _, [] => True
  | head, prev :: rest => f prev = head ∧ IsRevOrbit f prev rest

/-- `l` の隣接要素がすべて `f` で結ばれていること。 -/
def IsOrbitChain {α : Type*} (f : α → α) (l : List α) : Prop :=
  ∀ (i : ℕ) (h : i + 1 < l.length), f l[i] = l[i + 1]

/-- `cyc` が長さ 2 以上の重複のない `f`-サイクルであること。 -/
def IsCycleList {α : Type*} (f : α → α) (cyc : List α) : Prop :=
  ∃ hlen : 1 < cyc.length,
    cyc.Nodup ∧
    IsOrbitChain f cyc ∧
    f (cyc.getLast (List.ne_nil_of_length_pos (by omega))) = cyc[0]'(by omega)

/-- `takeUntil` で切り出して反転した列は重複のない `f`-軌道であり、末尾の次が `head` になる。 -/
theorem takeUntil_spec {α : Type*} [DecidableEq α]
    (f : α → α) (target : α) :
    ∀ (head : α) (revPath : List α),
      target ∈ revPath →
      revPath.Nodup →
      IsRevOrbit f head revPath →
      let seg := target :: (takeUntil target revPath).reverse
      seg.Nodup ∧
      (∀ x ∈ seg, x ∈ revPath) ∧
      IsOrbitChain f seg ∧
      f (seg.getLast (List.cons_ne_nil _ _)) = head := by
  intro head revPath hmem hnodup horbit
  induction revPath generalizing head with
  | nil =>
      cases hmem
  | cons prev rest ih =>
      dsimp only
      rcases List.nodup_cons.mp hnodup with ⟨hprev_not_mem, hrest_nodup⟩
      rcases horbit with ⟨hfprev, hrest_orbit⟩
      by_cases hEq : prev = target
      · subst hEq
        refine ⟨by simp [takeUntil], ?_, ?_, ?_⟩
        · intro x hx
          simp [takeUntil] at hx
          simp [hx]
        · intro i hi
          simp [takeUntil] at hi
        · simpa [takeUntil] using hfprev
      · have hmem_rest : target ∈ rest := by
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact False.elim (hEq rfl)
          · exact hrest
        obtain ⟨hseg'_nodup, hseg'_sub, hseg'_chain, hseg'_last⟩ :=
          ih prev hmem_rest hrest_nodup hrest_orbit
        set seg' := target :: (takeUntil target rest).reverse with hseg'
        have hseg_eq : target :: (takeUntil target (prev :: rest)).reverse = seg' ++ [prev] := by
          simp [takeUntil, hEq, seg']
        have hprev_not_seg' : prev ∉ seg' := fun h => hprev_not_mem (hseg'_sub prev h)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hseg_eq]
          exact List.nodup_append.mpr
            ⟨hseg'_nodup, List.nodup_singleton prev, fun x hx y hy hxy => by
              simp only [List.mem_singleton] at hy
              subst hy
              subst hxy
              exact hprev_not_seg' hx⟩
        · rw [hseg_eq]
          intro x hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact List.mem_cons_of_mem prev (hseg'_sub x hx')
          · simp only [List.mem_singleton] at hx'
            subst hx'
            exact List.mem_cons_self
        · rw [hseg_eq]
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hi' : i + 1 < seg'.length
          · have hi0 : i < seg'.length := by omega
            rw [List.getElem_append_left hi0, List.getElem_append_left hi']
            exact hseg'_chain i hi'
          · have hi0 : i < seg'.length := by omega
            rw [List.getElem_append_left hi0]
            rw [List.getElem_append_right (by omega)]
            have hidx : i + 1 - seg'.length = 0 := by omega
            simp only [hidx, List.getElem_cons_zero]
            have hlast : seg'[i] = seg'.getLast (List.cons_ne_nil _ _) := by
              rw [List.getLast_eq_getElem]
              congr 1
              omega
            rw [hlast]
            exact hseg'_last
        · simp [takeUntil, hEq, hfprev]

/-- `revPath`（新しい順）に沿って自己写像 `f` の軌道を辿り、最初に閉じたサイクルを返す。 -/
def findCycleAux {α : Type*} [DecidableEq α]
    (f : α → α) : ℕ → α → List α → Option (List α)
  | 0, _, _ => none
  | fuel + 1, curr, revPath =>
      if curr ∈ revPath then
        some (curr :: (takeUntil curr revPath).reverse)
      else
        findCycleAux f fuel (f curr) (curr :: revPath)

/-- 有限型上の自己写像に対して、十分なステップ数があれば `findCycleAux` は必ず重複のないサイクルを返す。 -/
theorem findCycleAux_spec {α : Type*} [DecidableEq α] [Fintype α]
    (f : α → α) (hnoFix : ∀ x, f x ≠ x) :
    ∀ (fuel : ℕ) (curr : α) (revPath : List α),
      revPath.Nodup →
      IsRevOrbit f curr revPath →
      Fintype.card α < fuel + revPath.length →
      ∃ cyc : List α,
        findCycleAux f fuel curr revPath = some cyc ∧
        IsCycleList f cyc := by
  intro fuel
  induction fuel with
  | zero =>
      intro curr revPath hnodup _ hlen
      have hle : revPath.length ≤ Fintype.card α := List.Nodup.length_le_card hnodup
      omega
  | succ fuel ih =>
      intro curr revPath hnodup horbit hlen
      unfold findCycleAux
      by_cases hmem : curr ∈ revPath
      · simp only [if_pos hmem]
        obtain ⟨hcyc_nodup, _, hcyc_chain, hcyc_last⟩ :=
          takeUntil_spec f curr curr revPath hmem hnodup horbit
        set cyc := curr :: (takeUntil curr revPath).reverse with hcyc
        have hlen_gt : 1 < cyc.length := by
          by_contra hnot
          have hlen_eq : cyc.length = 1 := by
            simp only [cyc, List.length_cons] at hnot ⊢
            omega
          have hnil : (takeUntil curr revPath).reverse = [] := by
            simp only [cyc, List.length_cons] at hlen_eq
            exact List.eq_nil_of_length_eq_zero (by omega)
          have hlast_eq : cyc.getLast (List.cons_ne_nil _ _) = curr := by
            simp [cyc, hnil]
          rw [hlast_eq] at hcyc_last
          exact hnoFix curr hcyc_last
        exact ⟨cyc, rfl, hlen_gt, hcyc_nodup, hcyc_chain, by simpa [cyc] using hcyc_last⟩
      · simp only [if_neg hmem]
        have hnodup' : (curr :: revPath).Nodup := List.nodup_cons.mpr ⟨hmem, hnodup⟩
        have horbit' : IsRevOrbit f (f curr) (curr :: revPath) := ⟨rfl, horbit⟩
        have hlen' : Fintype.card α < fuel + (curr :: revPath).length := by
          simp only [List.length_cons]
          omega
        exact ih (f curr) (curr :: revPath) hnodup' horbit' hlen'

/-- `M < N` のとき、`next_changed_man` に沿った長さ 2 以上の単純サイクルを計算する。 -/
def findChangedCycle
    {smp : SMP n}
    (M N : StableMatching smp)
    (hMN : M < N) :
    { cyc : List (ChangedMan M N) //
      IsCycleList (next_changed_man M N hMN.le) cyc } :=
  let p : Fin n → Prop := fun i => is_changed_partner M N ⟨i⟩
  have hex : ∃ i : Fin n, p i := by
    obtain ⟨⟨m, hm⟩⟩ := changed_man_nonempty M N hMN
    exact ⟨m.val, hm⟩
  let i₀ : Fin n := Fin.find p hex
  let m₀ : ChangedMan M N := ⟨⟨i₀⟩, Fin.find_spec (p := p) hex⟩
  let f := next_changed_man M N hMN.le
  have hcard : Fintype.card (ChangedMan M N) < (n + 1) + ([] : List (ChangedMan M N)).length := by
    have hle : Fintype.card (ChangedMan M N) ≤ Fintype.card smp.Man := by
      change Fintype.card {m : smp.Man // is_changed_partner M N m} ≤ Fintype.card smp.Man
      exact Fintype.card_subtype_le (is_changed_partner M N)
    rw [smp.card_man] at hle
    simp only [List.length_nil]
    omega
  have hsome : (findCycleAux f (n + 1) m₀ []).isSome := by
    obtain ⟨cyc, hcyc, _⟩ :=
      findCycleAux_spec f (next_changed_man_no_fixed_point M N hMN.le)
        (n + 1) m₀ [] List.nodup_nil trivial hcard
    simp [hcyc]
  let cyc := (findCycleAux f (n + 1) m₀ []).get hsome
  have hspec : IsCycleList f cyc := by
    obtain ⟨cyc', hcyc', hcycle⟩ :=
      findCycleAux_spec f (next_changed_man_no_fixed_point M N hMN.le)
        (n + 1) m₀ [] List.nodup_nil trivial hcard
    have hEq : cyc = cyc' :=
      Option.some.inj ((Option.some_get hsome).trans hcyc')
    subst hEq
    exact hcycle
  ⟨cyc, hspec⟩

/-- `M < N` に対して、`M` 上で露出しており除去後も `N` 以下となる回転を計算する。 -/
def findExposedRotationBetween
    {smp : SMP n}
    (M N : StableMatching smp)
    (hMN : M < N) :
    { ρ : ExposedRotation smp // ρ.M = M ∧ ρ.eliminate ≤ N } :=
  let cycRes := findChangedCycle M N hMN
  let cyc := cycRes.1
  let k := cyc.length
  let hk : 1 < k := cycRes.2.1
  let manChanged : Fin k → ChangedMan M N := fun i => cyc[i]
  have h_inj : Function.Injective manChanged := by
    intro i j hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff cycRes.2.2.1).mp hEq)
  have h_next : ∀ i : Fin k, manChanged (cycleNext hk i) = next_changed_man M N hMN.le (manChanged i) := by
    intro i
    change cyc[(i.val + 1) % k]'(Nat.mod_lt _ (by omega)) = next_changed_man M N hMN.le cyc[i.val]
    by_cases hi : i.val + 1 < k
    · have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt hi
      simp only [hmod]
      exact (cycRes.2.2.2.1 i.val hi).symm
    · have hi_eq : i.val + 1 = k := by omega
      have hmod : (i.val + 1) % k = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [hmod]
      have hlast : cyc[i.val] = cyc.getLast (List.ne_nil_of_length_pos (by omega)) := by
        rw [List.getLast_eq_getElem]
        congr 1
        omega
      rw [hlast]
      exact cycRes.2.2.2.2.symm
  let man' : Fin k → smp.Man := fun i => (manChanged i).1
  let woman : Fin k → smp.Woman := fun i => M.matching.partnerOfMan (manChanged i).1
  have hman_injective : Function.Injective man' := by
    intro i j hEq
    exact h_inj (Subtype.ext hEq)
  have h_matched : ∀ i, M.matching.partnerOfMan (man' i) = woman i := fun _ => rfl
  have movesDown : ∀ i : Fin k, woman i ≺[man' i] woman (cycleNext hk i) := by
    intro i
    simp only [man', woman, h_next i, next_changed_man, Matching.partnerOfMan_partnerOfWoman]
    exact (get_exposed_rotation_candidate_partner M N hMN.le (manChanged i).1 (manChanged i).2).2.1.1.1
  have nextAcceptsAux : ∀ i : Fin k, man' i ≺[woman (cycleNext hk i)] man' (cycleNext hk i) := by
    intro i
    simp only [man', woman, h_next i, next_changed_man, Matching.partnerOfMan_partnerOfWoman]
    exact (get_exposed_rotation_candidate_partner M N hMN.le (manChanged i).1 (manChanged i).2).2.1.1.2
  have nextAccepts : ∀ i : Fin k, man' (cyclePrev hk i) ≺[woman i] man' i := by
    intro i
    have h := nextAcceptsAux (cyclePrev hk i)
    have hnext_prev : cycleNext hk (cyclePrev hk i) = i := by
      apply Fin.ext
      simp only [cycleNext, cyclePrev]
      have hadd : i.val + k - 1 + 1 = i.val + k := by omega
      rw [Nat.mod_add_mod]
      simp only [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    rwa [hnext_prev] at h
  have nextIsBest : ∀ (i : Fin k) (w : smp.Woman),
      (woman i ≺[man' i] w) →
      (man' i ≺[w] M.matching.partnerOfWoman w) →
      woman (cycleNext hk i) ≼[man' i] w := by
    intro i w hw_better hm_better
    simp only [man', woman, h_next i, next_changed_man, Matching.partnerOfMan_partnerOfWoman]
    exact (get_exposed_rotation_candidate_partner M N hMN.le (manChanged i).1 (manChanged i).2).2.1.2
      w ⟨hw_better, hm_better⟩
  let ρ : ExposedRotation smp := {
    M := M
    k := k
    hk := hk
    man := man'
    woman := woman
    man_injective := hman_injective
    matched := h_matched
    movesDown := movesDown
    nextAccepts := nextAccepts
    nextIsBest := nextIsBest
  }
  have hElimLe : ρ.eliminate ≤ N := by
    intro m
    by_cases hm : ρ.ContainsMan m
    · obtain ⟨i, rfl⟩ := hm
      rw [ρ.eliminate_partnerOfMan_man i]
      simp only [ρ, man', woman, h_next i, next_changed_man, Matching.partnerOfMan_partnerOfWoman]
      exact (get_exposed_rotation_candidate_partner M N hMN.le (manChanged i).1 (manChanged i).2).2.2.2
    · rw [ρ.eliminate_partnerOfMan_of_not_contains m hm]
      exact hMN.le m
  ⟨ρ, rfl, hElimLe⟩

/-- 全男性の現在パートナーの順位の総和。 -/
def totalManRank {smp : SMP n} (M : StableMatching smp) : ℕ :=
  ∑ m : smp.Man, (smp.manRank m (M.matching.partnerOfMan m)).val

/-- `M ≤ N` ならば全男性の順位の総和も単調に増加する。 -/
theorem totalManRank_le_of_le
    {smp : SMP n}
    {M N : StableMatching smp}
    (hMN : M ≤ N) :
    totalManRank M ≤ totalManRank N := by
  unfold totalManRank
  apply Finset.sum_le_sum
  intro m _
  exact hMN m

/-- 露出回転を 1 回除去すると全男性の順位の総和は真に増加する。 -/
theorem totalManRank_lt_eliminate
    {smp : SMP n}
    (ρ : ExposedRotation smp) :
    totalManRank ρ.M < totalManRank ρ.eliminate := by
  unfold totalManRank
  apply Finset.sum_lt_sum
  · intro m _
    exact ρ.covBy_eliminate.le m
  · let i₀ : Fin ρ.k := ⟨0, by have := ρ.hk; omega⟩
    refine ⟨ρ.man i₀, Finset.mem_univ _, ?_⟩
    rw [ρ.matched i₀, ρ.eliminate_partnerOfMan_man i₀]
    exact ρ.movesDown i₀

/-- `M ≤ N` に対して、`M` から `N` へ至る露出回転の除去列を計算する。 -/
def eliminationSequenceBetween
    {smp : SMP n}
    (M N : StableMatching smp)
    (hMN : M ≤ N) : List (ExposedRotation smp) :=
  if hEq : M = N then
    []
  else
    let hLt : M < N := lt_of_le_of_ne hMN hEq
    let res := findExposedRotationBetween M N hLt
    res.1 :: eliminationSequenceBetween res.1.eliminate N res.2.2
termination_by totalManRank N - totalManRank M
decreasing_by
  have h1 : totalManRank M < totalManRank res.1.eliminate := by
    have h := totalManRank_lt_eliminate res.1
    simpa only [res.2.1] using h
  have h2 : totalManRank res.1.eliminate ≤ totalManRank N :=
    totalManRank_le_of_le res.2.2
  change totalManRank N - totalManRank res.1.eliminate < totalManRank N - totalManRank M
  omega

/-- `eliminationSequenceBetween` の出力は `M` から `N` への合法な回転除去列を与える。 -/
theorem eliminationSequenceBetween_isEliminationSequence
    {smp : SMP n}
    (M N : StableMatching smp)
    (hMN : M ≤ N) :
    IsEliminationSequence M
      ((eliminationSequenceBetween M N hMN).map ExposedRotation.toRotation) N := by
  rw [eliminationSequenceBetween]
  split_ifs with hEq
  · subst hEq
    exact IsEliminationSequence.nil M
  · set hLt : M < N := lt_of_le_of_ne hMN hEq
    set res := findExposedRotationBetween M N hLt
    have hTail := eliminationSequenceBetween_isEliminationSequence res.1.eliminate N res.2.2
    rw [List.map_cons]
    have hCons := IsEliminationSequence.cons res.1 hTail
    simpa only [res.2.1] using hCons
termination_by totalManRank N - totalManRank M
decreasing_by
  have h1 : totalManRank M < totalManRank res.1.eliminate := by
    have h := totalManRank_lt_eliminate res.1
    simpa only [res.2.1] using h
  have h2 : totalManRank res.1.eliminate ≤ totalManRank N :=
    totalManRank_le_of_le res.2.2
  change totalManRank N - totalManRank res.1.eliminate < totalManRank N - totalManRank M
  omega

end Rotation
end SMP
end StableMatching
