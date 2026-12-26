import StableMatching.Algorithm.GaleShapley.Optimality
import StableMatching.Rotation.EliminationSequence

namespace StableMatching
namespace SMP
namespace Rotation

/-- 男性最適マッチングから女性最適マッチングまでの全露出回転を線形拡張順に列挙する。 -/
def allExposedRotations (smp : SMP n) : List (ExposedRotation smp) :=
  eliminationSequenceBetween smp.galeShapley smp.womanOptimal
    (galeShapley_le smp smp.womanOptimal)

/-- Gusfield の Type 1 辺：`τ₁` の変更後ペアが `τ₂` の変更前ペアに一致すること。 -/
def Type1Edge {smp : SMP n} (τ₁ τ₂ : ExposedRotation smp) : Prop :=
  ∃ (a : Fin τ₁.k) (b : Fin τ₂.k),
    τ₁.man a = τ₂.man b ∧ τ₁.woman (cycleNext τ₁.hk a) = τ₂.woman b

/-- `Type1Edge` の `Decidable` インスタンス。 -/
instance type1EdgeDecidable {smp : SMP n} (τ₁ τ₂ : ExposedRotation smp) :
    Decidable (Type1Edge τ₁ τ₂) := by
  unfold Type1Edge
  infer_instance

/-- Gusfield の Type 2 辺：`τ₂` で男性が飛び越えた女性 `w` の相手を、`τ₁` がその男性をまたいで改善すること。 -/
def Type2Edge {smp : SMP n} (τ₁ τ₂ : ExposedRotation smp) : Prop :=
  ∃ (a : Fin τ₁.k) (b : Fin τ₂.k),
    (τ₂.woman b ≺[τ₂.man b] τ₁.woman a) ∧
    (τ₁.woman a ≺[τ₂.man b] τ₂.woman (cycleNext τ₂.hk b)) ∧
    (τ₁.man (cyclePrev τ₁.hk a) ≺[τ₁.woman a] τ₂.man b) ∧
    (τ₂.man b ≺[τ₁.woman a] τ₁.man a)

/-- `Type2Edge` の `Decidable` インスタンス。 -/
instance type2EdgeDecidable {smp : SMP n} (τ₁ τ₂ : ExposedRotation smp) :
    Decidable (Type2Edge τ₁ τ₂) := by
  unfold Type2Edge
  infer_instance

/-- 回転グラフの有向辺（Type 1 辺または Type 2 辺）。 -/
def RotationGraphEdge {smp : SMP n} (τ₁ τ₂ : ExposedRotation smp) : Prop :=
  Type1Edge τ₁ τ₂ ∨ Type2Edge τ₁ τ₂

/-- `RotationGraphEdge` の `Decidable` インスタンス。 -/
instance rotationGraphEdgeDecidable {smp : SMP n} (τ₁ τ₂ : ExposedRotation smp) :
    Decidable (RotationGraphEdge τ₁ τ₂) := by
  unfold RotationGraphEdge
  infer_instance

/-- `xs` が `M` から `N` へ連なる露出回転の連鎖であること。 -/
inductive IsExposedChain {smp : SMP n} :
    StableMatching smp → List (ExposedRotation smp) → StableMatching smp → Prop where
  | nil (M : StableMatching smp) :
      IsExposedChain M [] M
  | cons {xs : List (ExposedRotation smp)} {N : StableMatching smp}
      (τ : ExposedRotation smp)
      (hTail : IsExposedChain τ.eliminate xs N) :
      IsExposedChain τ.M (τ :: xs) N

/-- `IsExposedChain` は `IsEliminationSequence` を与える。 -/
theorem IsExposedChain.toIsEliminationSequence {smp : SMP n}
    {M N : StableMatching smp} {xs : List (ExposedRotation smp)}
    (h : IsExposedChain M xs N) :
    IsEliminationSequence M (xs.map ExposedRotation.toRotation) N := by
  induction h with
  | nil M => exact IsEliminationSequence.nil M
  | cons τ _ ih => exact IsEliminationSequence.cons τ ih

/-- `IsExposedChain` の始点は終点以下である。 -/
theorem IsExposedChain.le {smp : SMP n}
    {M N : StableMatching smp} {xs : List (ExposedRotation smp)}
    (h : IsExposedChain M xs N) : M ≤ N :=
  h.toIsEliminationSequence.le

/-- `eliminationSequenceBetween` は `IsExposedChain` を満たす。 -/
theorem eliminationSequenceBetween_isExposedChain
    {smp : SMP n}
    (M N : StableMatching smp)
    (hMN : M ≤ N) :
    IsExposedChain M (eliminationSequenceBetween M N hMN) N := by
  rw [eliminationSequenceBetween]
  split_ifs with hEq
  · subst hEq
    exact IsExposedChain.nil M
  · set hLt : M < N := lt_of_le_of_ne hMN hEq
    set res := findExposedRotationBetween M N hLt
    have hTail := eliminationSequenceBetween_isExposedChain res.1.eliminate N res.2.2
    have hCons := IsExposedChain.cons res.1 hTail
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

/-- `allExposedRotations smp` は `⊥` から `⊤` への露出回転の連鎖である。 -/
theorem allExposedRotations_isExposedChain (smp : SMP n) :
    IsExposedChain (⊥ : StableMatching smp) (allExposedRotations smp) (⊤ : StableMatching smp) := by
  rw [← galeShapley_eq_bot smp, ← womanOptimal_eq_top smp]
  exact eliminationSequenceBetween_isExposedChain smp.galeShapley smp.womanOptimal
    (galeShapley_le smp smp.womanOptimal)

/-- `allExposedRotations smp` は `⊥` から `⊤` への合法な回転除去列である。 -/
theorem allExposedRotations_isEliminationSequence (smp : SMP n) :
    IsEliminationSequence (⊥ : StableMatching smp)
      ((allExposedRotations smp).map ExposedRotation.toRotation) (⊤ : StableMatching smp) :=
  (allExposedRotations_isExposedChain smp).toIsEliminationSequence

/-- `allExposedRotations smp` の添字と `Rotation smp` の対応は全単射である。 -/
theorem allExposedRotations_bijective (smp : SMP n) :
    Function.Bijective
      (fun i : Fin (allExposedRotations smp).length => (allExposedRotations smp)[i].toRotation) := by
  have hLin := (allExposedRotations_isEliminationSequence smp).linearExtension
  have hBot : (⊥ : StableMatching smp).toRotationLowerSet = ⊥ := by
    change stableMatchingOrderIsoLowerSet (⊥ : StableMatching smp) = ⊥
    exact map_bot stableMatchingOrderIsoLowerSet
  have hTop : (⊤ : StableMatching smp).toRotationLowerSet = ⊤ := by
    change stableMatchingOrderIsoLowerSet (⊤ : StableMatching smp) = ⊤
    exact map_top stableMatchingOrderIsoLowerSet
  constructor
  · intro i j hEq
    by_contra hNe
    have hPair := List.pairwise_iff_getElem.mp hLin.2.2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hNe) with hlt | hgt
    · have hNot := hPair i.val j.val (by simp) (by simp) hlt
      simp only [List.getElem_map] at hNot
      exact hNot (le_of_eq hEq.symm)
    · have hNot := hPair j.val i.val (by simp) (by simp) hgt
      simp only [List.getElem_map] at hNot
      exact hNot (le_of_eq hEq)
  · intro ρ
    have hMem : ρ ∈ (allExposedRotations smp).map ExposedRotation.toRotation := by
      rw [hLin.2.1, hBot, hTop]
      exact ⟨trivial, id⟩
    obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hMem
    simp only [List.length_map, List.getElem_map] at hi hEq
    exact ⟨⟨i, hi⟩, hEq⟩

/-- `allExposedRotations smp` は回転半順序の線形拡張順に並んでいる。 -/
theorem allExposedRotations_le_imp_index_le (smp : SMP n)
    {i j : Fin (allExposedRotations smp).length}
    (hLe : (allExposedRotations smp)[i].toRotation ≤ (allExposedRotations smp)[j].toRotation) :
    i ≤ j := by
  by_contra hNot
  have hgt : j.val < i.val := by
    have : j < i := lt_of_not_ge hNot
    exact this
  have hLin := (allExposedRotations_isEliminationSequence smp).linearExtension
  have hPair := List.pairwise_iff_getElem.mp hLin.2.2
  have hNotLe := hPair j.val i.val (by simp) (by simp) hgt
  simp only [List.getElem_map] at hNotLe
  exact hNotLe hLe

/-- 安定ペア `(m, w)` に対し、任意の安定マッチング `J` で `J(w) ≺[w] m` ならば `w ≺[m] J(m)`。 -/
private theorem woman_better_imp_man_worse_of_stablePair {smp : SMP n}
    {S J : StableMatching smp} {m : smp.Man} {w : smp.Woman}
    (hPair : S.matching.partnerOfMan m = w)
    (hW : J.matching.partnerOfWoman w ≺[w] m) :
    w ≺[m] J.matching.partnerOfMan m := by
  apply (m.prefers_iff_not_prefersOrEqual _ _).mpr
  intro hLe
  set P := J ⊔ S
  have hPm : P.matching.partnerOfMan m = w := by
    rw [Lattice.sup_partnerOfMan]
    unfold Lattice.menWorsePartner
    rw [hPair]
    by_cases hlt : J.matching.partnerOfMan m ≺[m] w
    · simp [hlt]
    · simp only [if_neg hlt]
      exact m.prefersOrEqual_antisymm hLe ((m.prefersOrEqual_iff_not_prefers _ _).mpr hlt)
  have hPw : P.matching.partnerOfWoman w = m := by
    rw [← hPm]
    exact P.matching.partnerOfWoman_partnerOfMan m
  have hLeW := (Lattice.le_iff_women_reverse J P).mp le_sup_left w
  rw [hPw] at hLeW
  exact (w.prefers_iff_not_prefersOrEqual _ _).mp hW hLeW

/-- 露出回転の `toSupIrred` 値は参加男性の変更前ペアの境界元に等しい。 -/
private theorem exposed_toSupIrred_val {smp : SMP n}
    (τ : ExposedRotation smp) (a : Fin τ.k) :
    (toSupIrred τ.toRotation).1 = Lattice.partnerThreshold (τ.man a) (τ.woman a) := by
  have hChg : τ.toSMEdge.IsChangedPair (τ.man a) (τ.woman a) :=
    (τ.toSMEdge_isChangedPair_iff (τ.man a) (τ.woman a)).mpr ⟨a, rfl, rfl⟩
  exact τ.toSMEdge.supIrred_eq_partnerThreshold hChg

/-- 露出回転 `τ` に対応する `SupIrred` 元以上の任意の安定マッチングでは、参加男性の相手は変更後相手以下（同等以上に悪い）。 -/
private theorem after_prefersOrEqual_of_supIrred_le {smp : SMP n}
    (τ : ExposedRotation smp) (a : Fin τ.k) {J : StableMatching smp}
    (hLe : (toSupIrred τ.toRotation).1 ≤ J) :
    τ.woman (cycleNext τ.hk a) ≼[τ.man a] J.matching.partnerOfMan (τ.man a) := by
  have hWorse : ∃ P : StableMatching smp, τ.woman a ≺[τ.man a] P.matching.partnerOfMan (τ.man a) :=
    ⟨τ.eliminate, by rw [τ.eliminate_partnerOfMan_man a]; exact τ.movesDown a⟩
  rw [exposed_toSupIrred_val τ a] at hLe
  have hPref : τ.woman a ≺[τ.man a] J.matching.partnerOfMan (τ.man a) :=
    (Lattice.partnerThreshold_le_iff (τ.man a) (τ.woman a) hWorse J).mp hLe
  set w' := J.matching.partnerOfMan (τ.man a) with hw'
  apply τ.nextIsBest a w' hPref
  set P := τ.M ⊔ J
  have hPm : P.matching.partnerOfMan (τ.man a) = w' := by
    rw [Lattice.sup_partnerOfMan]
    unfold Lattice.menWorsePartner
    rw [τ.matched a, ← hw']
    simp [hPref]
  have hPw : P.matching.partnerOfWoman w' = τ.man a := by
    rw [← hPm]
    exact P.matching.partnerOfWoman_partnerOfMan (τ.man a)
  have hLeW := (Lattice.le_iff_women_reverse τ.M P).mp le_sup_left w'
  rw [hPw] at hLeW
  apply (w'.prefers_iff_prefersOrEqual_and_ne _ _).mpr
  refine ⟨hLeW, ?_⟩
  intro hEq
  have hSame : τ.M.matching.partnerOfMan (τ.man a) = w' := by
    rw [hEq]
    exact τ.M.matching.partnerOfMan_partnerOfWoman w'
  rw [τ.matched a] at hSame
  rw [hSame] at hPref
  exact (τ.man a).prefers_irrefl w' hPref

/-- Type 1 辺 `τ₁ → τ₂` は回転の半順序 `τ₁.toRotation ≤ τ₂.toRotation` を含意する。 -/
theorem type1Edge_le {smp : SMP n} {τ₁ τ₂ : ExposedRotation smp}
    (h : Type1Edge τ₁ τ₂) :
    τ₁.toRotation ≤ τ₂.toRotation := by
  obtain ⟨a, b, hMan, hWoman⟩ := h
  have hPref : τ₁.woman a ≺[τ₁.man a] τ₂.woman b := by
    rw [← hWoman]
    exact τ₁.movesDown a
  change (toSupIrred τ₁.toRotation).1 ≤ (toSupIrred τ₂.toRotation).1
  rw [exposed_toSupIrred_val τ₁ a, exposed_toSupIrred_val τ₂ b, ← hMan]
  unfold Lattice.partnerThreshold
  apply Finset.inf_mono
  intro P hP
  rw [Finset.mem_filter] at hP ⊢
  exact ⟨hP.1, lt_trans hPref hP.2⟩

/-- Type 2 辺 `τ₁ → τ₂` は回転の半順序 `τ₁.toRotation ≤ τ₂.toRotation` を含意する。 -/
theorem type2Edge_le {smp : SMP n} {τ₁ τ₂ : ExposedRotation smp}
    (h : Type2Edge τ₁ τ₂) :
    τ₁.toRotation ≤ τ₂.toRotation := by
  obtain ⟨a, b, _, hw_lt_after, _, hm_lt_m₁⟩ := h
  set J₂ := (toSupIrred τ₂.toRotation).1 with hJ₂
  have hAfterLe : τ₂.woman (cycleNext τ₂.hk b) ≼[τ₂.man b] J₂.matching.partnerOfMan (τ₂.man b) :=
    after_prefersOrEqual_of_supIrred_le τ₂ b le_rfl
  have hw_lt_J₂ : τ₁.woman a ≺[τ₂.man b] J₂.matching.partnerOfMan (τ₂.man b) :=
    lt_of_lt_of_le hw_lt_after hAfterLe
  have hJ₂w_le_m : J₂.matching.partnerOfWoman (τ₁.woman a) ≼[τ₁.woman a] τ₂.man b := by
    apply ((τ₁.woman a).prefersOrEqual_iff_not_prefers _ _).mpr
    intro hm_lt_J₂w
    exact J₂.isStable (τ₂.man b) (τ₁.woman a) ⟨hw_lt_J₂, hm_lt_J₂w⟩
  have hJ₂w_lt_m₁ : J₂.matching.partnerOfWoman (τ₁.woman a) ≺[τ₁.woman a] τ₁.man a :=
    lt_of_le_of_lt hJ₂w_le_m hm_lt_m₁
  have hw_lt_J₂m₁ : τ₁.woman a ≺[τ₁.man a] J₂.matching.partnerOfMan (τ₁.man a) :=
    woman_better_imp_man_worse_of_stablePair (τ₁.matched a) hJ₂w_lt_m₁
  have hWorse₁ : ∃ P : StableMatching smp, τ₁.woman a ≺[τ₁.man a] P.matching.partnerOfMan (τ₁.man a) :=
    ⟨τ₁.eliminate, by rw [τ₁.eliminate_partnerOfMan_man a]; exact τ₁.movesDown a⟩
  change (toSupIrred τ₁.toRotation).1 ≤ J₂
  rw [exposed_toSupIrred_val τ₁ a]
  exact (Lattice.partnerThreshold_le_iff (τ₁.man a) (τ₁.woman a) hWorse₁ J₂).mpr hw_lt_J₂m₁

/-- 回転グラフの有向辺は回転の半順序を含意する。 -/
theorem rotationGraphEdge_le {smp : SMP n} {τ₁ τ₂ : ExposedRotation smp}
    (h : RotationGraphEdge τ₁ τ₂) :
    τ₁.toRotation ≤ τ₂.toRotation := by
  rcases h with h₁ | h₂
  · exact type1Edge_le h₁
  · exact type2Edge_le h₂

/-- 連鎖の接頭部分を取り出しても連鎖になる。 -/
private theorem IsExposedChain.take_prefix {smp : SMP n}
    {M N : StableMatching smp} {xs : List (ExposedRotation smp)}
    (h : IsExposedChain M xs N) :
    ∀ (j : ℕ) (hj : j < xs.length),
      IsExposedChain M (xs.take j) xs[j].M := by
  induction h with
  | nil M =>
      intro j hj
      simp at hj
  | cons τ hTail ih =>
      intro j hj
      cases j with
      | zero =>
          exact IsExposedChain.nil τ.M
      | succ j' =>
          simp only [List.length_cons] at hj
          have hj' := Nat.lt_of_succ_lt_succ hj
          simpa only [List.take_succ_cons, List.getElem_cons_succ] using
            IsExposedChain.cons τ (ih j' hj')

/-- 連鎖の 2 添字 `t < j` の間の部分列も連鎖になる。 -/
private theorem IsExposedChain.slice_between {smp : SMP n}
    {M N : StableMatching smp} {xs : List (ExposedRotation smp)}
    (h : IsExposedChain M xs N) :
    ∀ (t j : ℕ) (htj : t < j) (hj : j < xs.length),
      IsExposedChain xs[t].eliminate ((xs.drop (t + 1)).take (j - (t + 1))) xs[j].M := by
  induction h with
  | nil M =>
      intro t j _ hj
      simp at hj
  | cons τ hTail ih =>
      intro t j htj hj
      cases t with
      | zero =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [List.length_cons] at hj
              have hj' := Nat.lt_of_succ_lt_succ hj
              simpa only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero,
                Nat.succ_sub_succ_eq_sub, Nat.sub_zero, List.getElem_cons_succ] using
                hTail.take_prefix j' hj'
      | succ t' =>
          cases j with
          | zero => omega
          | succ j' =>
              simp only [List.length_cons] at hj
              have htj' : t' < j' := by omega
              have hj' := Nat.lt_of_succ_lt_succ hj
              simpa only [List.getElem_cons_succ, List.drop_succ_cons,
                Nat.succ_sub_succ_eq_sub] using
                ih t' j' htj' hj'

/-- 連鎖内で女性の相手が `m` をまたいで改善するステップが存在する。 -/
private theorem exists_crossing_step_in_chain {smp : SMP n}
    {M N : StableMatching smp} {xs : List (ExposedRotation smp)}
    (h : IsExposedChain M xs N)
    (w : smp.Woman) (m : smp.Man)
    (hStart : m ≺[w] M.matching.partnerOfWoman w)
    (hEnd : N.matching.partnerOfWoman w ≺[w] m) :
    ∃ (t : Fin xs.length),
      (m ≺[w] xs[t].M.matching.partnerOfWoman w) ∧
      (xs[t].eliminate.matching.partnerOfWoman w ≼[w] m) := by
  induction h with
  | nil M =>
      exact False.elim ((w.prefers_asymm hStart) hEnd)
  | cons τ hTail ih =>
      by_cases hStep : m ≺[w] τ.eliminate.matching.partnerOfWoman w
      · obtain ⟨t, ht₁, ht₂⟩ := ih hStep hEnd
        exact ⟨⟨t.val + 1, Nat.succ_lt_succ t.isLt⟩, ht₁, ht₂⟩
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, hStart, (w.prefersOrEqual_iff_not_prefers _ _).mpr hStep⟩

/-- 連鎖中で `t < j` の両方に男性 `m` が参加するなら、`t` から `j` へ Type 1 辺の連鎖が存在する。 -/
private theorem type1_chain_in_exposedChain {smp : SMP n}
    {M N : StableMatching smp} {xs : List (ExposedRotation smp)}
    (hChain : IsExposedChain M xs N)
    (m : smp.Man) :
    ∀ (d : ℕ) (t j : Fin xs.length),
      j.val - t.val = d →
      t < j →
      xs[t].ContainsMan m →
      xs[j].ContainsMan m →
      Relation.ReflTransGen (fun a b : Fin xs.length => Type1Edge xs[a] xs[b]) t j := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
      intro t j hd htj ht hj
      have hSlice := hChain.slice_between t.val j.val htj j.isLt
      obtain ⟨a, ha⟩ := ht
      obtain ⟨b, hb⟩ := hj
      by_cases hSame : xs[t].eliminate.matching.partnerOfMan m = xs[j].M.matching.partnerOfMan m
      · apply Relation.ReflTransGen.single
        refine ⟨a, b, ha.trans hb.symm, ?_⟩
        have h1 : xs[t].eliminate.matching.partnerOfMan m = xs[t].woman (cycleNext xs[t].hk a) := by
          rw [← ha, xs[t].eliminate_partnerOfMan_man a]
        have h2 : xs[j].M.matching.partnerOfMan m = xs[j].woman b := by
          rw [← hb, xs[j].matched b]
        rw [← h1, ← h2, hSame]
      · -- `t+1 .. j-1` の中で `m` が参加する最初の回転 `s` をとる
        have hExists : ∃ k : Fin (j.val - (t.val + 1)),
            (xs[t.val + 1 + k.val]'(by omega)).ContainsMan m := by
          have hNE := (hSlice.toIsEliminationSequence.partnerOfMan_ne_iff_exists_containsMan m).mp hSame
          obtain ⟨ρ, hMem, hCon⟩ := hNE
          rw [List.mem_map] at hMem
          obtain ⟨τ, hτMem, hτEq⟩ := hMem
          obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hτMem
          have hk_lt : k < j.val - (t.val + 1) := by
            simp only [List.length_take, List.length_drop] at hk
            omega
          have hτ_eq : τ = xs[t.val + 1 + k]'(by omega) := by
            rw [← hEq, List.getElem_take, List.getElem_drop]
          refine ⟨⟨k, hk_lt⟩, ?_⟩
          have hCon' : (xs[t.val + 1 + k]'(by omega)).toRotation.ContainsMan m := by
            rwa [← hτ_eq, hτEq]
          have hNe := ((xs[t.val + 1 + k]'(by omega)).toSMEdge.toRotation_containsMan_iff m).mp hCon'
          have hChg : (xs[t.val + 1 + k]'(by omega)).toSMEdge.IsChangedPair m
              ((xs[t.val + 1 + k]'(by omega)).M.matching.partnerOfMan m) :=
            ⟨rfl, hNe.symm⟩
          obtain ⟨c, hc, _⟩ := ((xs[t.val + 1 + k]'(by omega)).toSMEdge_isChangedPair_iff _ _).mp hChg
          exact ⟨c, hc.symm⟩
        let p : Fin (j.val - (t.val + 1)) → Prop := fun k =>
          (xs[t.val + 1 + k.val]'(by omega)).ContainsMan m
        let k₀ : Fin (j.val - (t.val + 1)) := Fin.find p hExists
        let s : Fin xs.length := ⟨t.val + 1 + k₀.val, by omega⟩
        have hs : xs[s].ContainsMan m := Fin.find_spec (p := p) hExists
        have hts : t < s := by
          change t.val < t.val + 1 + k₀.val
          omega
        have hsj : s < j := by
          change t.val + 1 + k₀.val < j.val
          omega
        -- `t` と `s` の間には `m` が参加する回転がないので `Type1Edge xs[t] xs[s]`
        have hSliceTS := hChain.slice_between t.val s.val hts s.isLt
        have hSameTS : xs[t].eliminate.matching.partnerOfMan m = xs[s].M.matching.partnerOfMan m := by
          by_contra hNeTS
          have hExTS := (hSliceTS.toIsEliminationSequence.partnerOfMan_ne_iff_exists_containsMan m).mp hNeTS
          obtain ⟨ρ, hMem, hCon⟩ := hExTS
          rw [List.mem_map] at hMem
          obtain ⟨τ, hτMem, hτEq⟩ := hMem
          obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hτMem
          have hk_lt : k < k₀.val := by
            simp only [List.length_take, List.length_drop, s] at hk
            omega
          have hτ_eq : τ = xs[t.val + 1 + k]'(by omega) := by
            rw [← hEq, List.getElem_take, List.getElem_drop]
          have hCon' : (xs[t.val + 1 + k]'(by omega)).toRotation.ContainsMan m := by
            rwa [← hτ_eq, hτEq]
          have hNe' := ((xs[t.val + 1 + k]'(by omega)).toSMEdge.toRotation_containsMan_iff m).mp hCon'
          obtain ⟨c, hc, _⟩ := ((xs[t.val + 1 + k]'(by omega)).toSMEdge_isChangedPair_iff _ _).mp ⟨rfl, hNe'.symm⟩
          exact Fin.find_min hExists (j := ⟨k, by omega⟩) hk_lt ⟨c, hc.symm⟩
        obtain ⟨b', hb'⟩ := hs
        have hEdgeTS : Type1Edge xs[t] xs[s] := by
          refine ⟨a, b', ha.trans hb'.symm, ?_⟩
          have h1 : xs[t].eliminate.matching.partnerOfMan m = xs[t].woman (cycleNext xs[t].hk a) := by
            simpa only [ha] using xs[t].eliminate_partnerOfMan_man a
          have h2 : xs[s].M.matching.partnerOfMan m = xs[s].woman b' := by
            simpa only [hb'] using xs[s].matched b'
          rw [← h1, ← h2, hSameTS]
        have hTailPath := ih (j.val - s.val) (by change j.val - (t.val + 1 + k₀.val) < d; omega)
          s j rfl hsj ⟨b', hb'⟩ ⟨b, hb⟩
        exact Relation.ReflTransGen.head hEdgeTS hTailPath

/-- 関係 `R` について下方に閉じた集合は `ReflTransGen R` についても下方に閉じている。 -/
private theorem mem_of_reflTransGen_closed {α : Type*} {R : α → α → Prop} {D : Set α}
    (hClosed : ∀ a b, R a b → b ∈ D → a ∈ D)
    {a b : α} (h : Relation.ReflTransGen R a b) (hb : b ∈ D) : a ∈ D := by
  induction h with
  | refl => exact hb
  | tail _ hStep ih => exact ih (hClosed _ _ hStep hb)

/-- `RotationGraphEdge` について下方に閉じた添字集合 `D` は、線形拡張順に適用して安定マッチングを構成できる（一般の連鎖版）。 -/
private theorem exists_matching_of_graphClosed_aux {smp : SMP n}
    (L : List (ExposedRotation smp))
    (hChain : IsExposedChain (⊥ : StableMatching smp) L (⊤ : StableMatching smp))
    (hBij : Function.Bijective (fun i : Fin L.length => L[i].toRotation))
    (D : Set (Fin L.length))
    (hClosed : ∀ a b : Fin L.length,
      RotationGraphEdge L[a] L[b] → b ∈ D → a ∈ D) :
    ∃ M : StableMatching smp,
      ∀ i : Fin L.length,
        L[i].toRotation ∈ M.toRotationLowerSet ↔ i ∈ D := by
  classical
  -- `r ≤ L.length` について、`D ∩ {0, ..., r-1}` を適用して得られる安定マッチングを帰納的に構成する
  have hStep : ∀ (r : ℕ), r ≤ L.length →
      ∃ M : StableMatching smp,
        (∀ i : Fin L.length, L[i].toRotation ∈ M.toRotationLowerSet ↔ i.val < r ∧ i ∈ D) ∧
        (∀ (i : Fin L.length), i.val < r → i ∈ D → ∀ (a : Fin L[i].k),
          M.matching.partnerOfWoman (L[i].woman a) ≼[L[i].woman a]
            L[i].man (cyclePrev L[i].hk a)) := by
    intro r
    induction r with
    | zero =>
        intro _
        refine ⟨⊥, ?_, ?_⟩
        · intro i
          have hBot : (⊥ : StableMatching smp).toRotationLowerSet = ⊥ :=
            map_bot stableMatchingOrderIsoLowerSet
          simp [hBot]
        · intro i hi
          omega
    | succ r ih =>
        intro hr
        obtain ⟨M, hMem, hWomen⟩ := ih (by omega)
        let j : Fin L.length := ⟨r, hr⟩
        by_cases hjD : j ∈ D
        · -- `L[j]` が `M` 上で露出していることを示して除去する
          have hPrefix : IsExposedChain (⊥ : StableMatching smp) (L.take r) L[j].M :=
            hChain.take_prefix r hr
          have hPrefixLin := hPrefix.toIsEliminationSequence.linearExtension
          have hBot : (⊥ : StableMatching smp).toRotationLowerSet = ⊥ :=
            map_bot stableMatchingOrderIsoLowerSet
          have hPrefixMem : ∀ i : Fin L.length,
              L[i].toRotation ∈ L[j].M.toRotationLowerSet ↔ i.val < r := by
            intro i
            constructor
            · intro hIn
              have hInList : L[i].toRotation ∈ (L.take r).map ExposedRotation.toRotation := by
                have := (hPrefixLin.2.1 L[i].toRotation).mpr ⟨hIn, by simp [hBot]⟩
                exact this
              rw [List.mem_map] at hInList
              obtain ⟨τ, hτMem, hτEq⟩ := hInList
              obtain ⟨k, hk, hEq⟩ := List.mem_iff_getElem.mp hτMem
              have hk_lt : k < r := by
                simp only [List.length_take] at hk
                omega
              have hτ_eq : τ = L[k]'(by omega) := by
                rw [← hEq, List.getElem_take]
              rw [hτ_eq] at hτEq
              have hIdxEq : (⟨k, by omega⟩ : Fin L.length) = i :=
                hBij.1 hτEq
              have : k = i.val := congrArg Fin.val hIdxEq
              omega
            · intro hlt
              have hInList : L[i].toRotation ∈ (L.take r).map ExposedRotation.toRotation := by
                rw [List.mem_map]
                refine ⟨L[i], ?_, rfl⟩
                rw [List.mem_iff_getElem]
                refine ⟨i.val, by simp only [List.length_take]; omega, by simp [List.getElem_take]⟩
              exact ((hPrefixLin.2.1 L[i].toRotation).mp hInList).1
          -- `M ≤ L[j].M` である
          have hM_le_LjM : M ≤ L[j].M := by
            apply (stableMatchingOrderIsoLowerSet (smp := smp)).le_iff_le.mp
            intro ρ hρ
            obtain ⟨i, rfl⟩ := hBij.2 ρ
            exact (hPrefixMem i).mpr ((hMem i).mp hρ).1
          -- `L[j]` の各男性 `m` について `M(m) = L[j].M(m)`（Type 1 閉性より）
          have hMatched : ∀ b : Fin L[j].k, M.matching.partnerOfMan (L[j].man b) = L[j].woman b := by
            intro b
            rw [← L[j].matched b]
            by_contra hNe
            have hSeq := eliminationSequenceBetween_isEliminationSequence M L[j].M hM_le_LjM
            obtain ⟨ρ, hρMem, hρCon⟩ :=
              (hSeq.partnerOfMan_ne_iff_exists_containsMan (L[j].man b)).mp hNe
            obtain ⟨hρInLjM, hρNotInM⟩ := (hSeq.linearExtension.2.1 ρ).mp hρMem
            obtain ⟨t, rfl⟩ := hBij.2 ρ
            have ht_lt : t.val < r := (hPrefixMem t).mp hρInLjM
            have ht_notD : t ∉ D := fun htD => hρNotInM ((hMem t).mpr ⟨ht_lt, htD⟩)
            have ht_con : L[t].ContainsMan (L[j].man b) := by
              have hNeT := (L[t].toSMEdge.toRotation_containsMan_iff (L[j].man b)).mp hρCon
              obtain ⟨c, hc, _⟩ := (L[t].toSMEdge_isChangedPair_iff _ _).mp ⟨rfl, hNeT.symm⟩
              exact ⟨c, hc.symm⟩
            have hPath := type1_chain_in_exposedChain hChain (L[j].man b) (j.val - t.val) t j rfl
              (by change t.val < r; exact ht_lt) ht_con ⟨b, rfl⟩
            have htD : t ∈ D :=
              mem_of_reflTransGen_closed (fun a b hab => hClosed a b (Or.inl hab)) hPath hjD
            exact ht_notD htD
          -- `nextIsBest` が `M` 上でも成立する（Type 2 閉性より）
          have hNextIsBest : ∀ (b : Fin L[j].k) (w : smp.Woman),
              (L[j].woman b ≺[L[j].man b] w) →
              (L[j].man b ≺[w] M.matching.partnerOfWoman w) →
              L[j].woman (cycleNext L[j].hk b) ≼[L[j].man b] w := by
            intro b w hw_gt hm_gt_Mw
            by_contra hNot
            have hw_lt_after : w ≺[L[j].man b] L[j].woman (cycleNext L[j].hk b) :=
              ((L[j].man b).prefers_iff_not_prefersOrEqual _ _).mpr hNot
            -- `L[j].M` において `L[j].M(w) ≺[w] L[j].man b`
            have hLjMw_le_m : L[j].M.matching.partnerOfWoman w ≼[w] L[j].man b := by
              apply (w.prefersOrEqual_iff_not_prefers _ _).mpr
              intro hm_lt_LjMw
              have := L[j].nextIsBest b w hw_gt hm_lt_LjMw
              exact hNot this
            have hLjMw_lt_m : L[j].M.matching.partnerOfWoman w ≺[w] L[j].man b := by
              apply (w.prefers_iff_prefersOrEqual_and_ne _ _).mpr
              refine ⟨hLjMw_le_m, ?_⟩
              intro hEq
              have : L[j].M.matching.partnerOfMan (L[j].man b) = w := by
                rw [← hEq]
                exact L[j].M.matching.partnerOfMan_partnerOfWoman w
              rw [L[j].matched b] at this
              rw [this] at hw_gt
              exact (L[j].man b).prefers_irrefl w hw_gt
            -- `⊥(w) ≽[w] M(w) ≻[w] L[j].man b` なので、接頭連鎖 `L.take r` の中にまたぐステップ `t < r` がある
            have hBot_gt_m : L[j].man b ≺[w] (⊥ : StableMatching smp).matching.partnerOfWoman w := by
              have hLeW := (Lattice.le_iff_women_reverse (⊥ : StableMatching smp) M).mp bot_le w
              exact lt_of_lt_of_le hm_gt_Mw hLeW
            obtain ⟨tFin, htStart, htEnd⟩ :=
              exists_crossing_step_in_chain hPrefix w (L[j].man b) hBot_gt_m hLjMw_lt_m
            have ht_lt : tFin.val < r := by
              have := tFin.isLt
              simp only [List.length_take] at this
              omega
            let t : Fin L.length := ⟨tFin.val, by omega⟩
            have hEqLt : (L.take r)[tFin] = L[t] := List.getElem_take
            rw [hEqLt] at htStart htEnd
            -- `w` の相手が `L[t]` で変わるので `w` は `L[t]` に含まれる
            have hw_con : L[t].ContainsWoman w := by
              by_contra hNotW
              have hSameW := L[t].eliminatedMatching_partnerOfWoman_of_not_contains w hNotW
              change L[t].eliminatedMatching.partnerOfWoman w ≼[w] L[j].man b at htEnd
              rw [hSameW] at htEnd
              exact (w.prefers_iff_not_prefersOrEqual _ _).mp htStart htEnd
            obtain ⟨a, ha⟩ := hw_con
            have htStart' : L[j].man b ≺[L[t].woman a] L[t].man a := by
              rw [ha]
              simpa only [← ha, L[t].matching_partnerOfWoman_woman a] using htStart
            have htEnd' : L[t].man (cyclePrev L[t].hk a) ≼[L[t].woman a] L[j].man b := by
              rw [ha]
              have hEqElim : L[t].eliminate.matching.partnerOfWoman (L[t].woman a) =
                  L[t].man (cyclePrev L[t].hk a) :=
                L[t].eliminatedMatching_partnerOfWoman_woman a
              simpa only [← ha, hEqElim] using htEnd
            -- `L[t].man (cyclePrev a) ≠ L[j].man b`（もし等しければ `L[t].eliminate ≤ L[j].M` より `w ≼[m] L[j].woman b` となり矛盾）
            have htEndStrict : L[t].man (cyclePrev L[t].hk a) ≺[L[t].woman a] L[j].man b := by
              apply ((L[t].woman a).prefers_iff_prefersOrEqual_and_ne _ _).mpr
              refine ⟨htEnd', ?_⟩
              intro hEq
              have hElim_le_LjM : L[t].eliminate ≤ L[j].M :=
                (hChain.slice_between t.val j.val (by change t.val < r; exact ht_lt) hr).le
              have hm_partner : L[t].eliminate.matching.partnerOfMan (L[j].man b) = w := by
                rw [← hEq, L[t].eliminate_partnerOfMan_man, L[t].cycleNext_cyclePrev a, ha]
              have hLeM := hElim_le_LjM (L[j].man b)
              rw [hm_partner, L[j].matched b] at hLeM
              exact ((L[j].man b).prefers_iff_not_prefersOrEqual _ _).mp hw_gt hLeM
            have hType2 : Type2Edge L[t] L[j] :=
              ⟨a, b, by simpa only [ha] using hw_gt, by simpa only [ha] using hw_lt_after,
                htEndStrict, htStart'⟩
            have htD : t ∈ D := hClosed t j (Or.inr hType2) hjD
            have hMw_le : M.matching.partnerOfWoman (L[t].woman a) ≼[L[t].woman a]
                L[t].man (cyclePrev L[t].hk a) :=
              hWomen t ht_lt htD a
            have hMw_lt_m : M.matching.partnerOfWoman (L[t].woman a) ≺[L[t].woman a] L[j].man b :=
              lt_of_le_of_lt hMw_le htEndStrict
            rw [ha] at hMw_lt_m
            exact (w.prefers_asymm hm_gt_Mw) hMw_lt_m
          -- `L[j]` と同じペアを持つ露出回転 `τ'` を `M` 上で構成する
          let τ' : ExposedRotation smp := {
            M := M
            k := L[j].k
            hk := L[j].hk
            man := L[j].man
            woman := L[j].woman
            man_injective := L[j].man_injective
            matched := hMatched
            movesDown := L[j].movesDown
            nextAccepts := L[j].nextAccepts
            nextIsBest := hNextIsBest
          }
          have hEqRot : τ'.toRotation = L[j].toRotation := by
            apply ExposedRotation.equivalent_implies_toRotation_eq
            intro m w
            rfl
          have hDiff := τ'.toSMEdge.toRotationLowerSet_target_diff_source
          have hM_le_elim : M ≤ τ'.eliminate := τ'.covBy_eliminate.le
          refine ⟨τ'.eliminate, ?_, ?_⟩
          · intro i
            constructor
            · intro hIn
              by_cases hInM : L[i].toRotation ∈ M.toRotationLowerSet
              · obtain ⟨hlt, hiD⟩ := (hMem i).mp hInM
                exact ⟨by omega, hiD⟩
              · have hMemDiff : L[i].toRotation ∈
                    (τ'.toSMEdge.target.toRotationLowerSet : Set (Rotation smp)) \
                    (τ'.toSMEdge.source.toRotationLowerSet : Set (Rotation smp)) :=
                  ⟨hIn, hInM⟩
                rw [hDiff, Set.mem_singleton_iff] at hMemDiff
                have hRotEq : L[i].toRotation = L[j].toRotation :=
                  hMemDiff.trans hEqRot
                have hij : i = j := hBij.1 hRotEq
                subst hij
                exact ⟨Nat.lt_succ_self r, hjD⟩
            · rintro ⟨hlt, hiD⟩
              by_cases hEqr : i.val = r
              · have hij : i = j := Fin.ext hEqr
                subst hij
                have hInDiff : τ'.toRotation ∈
                    (τ'.toSMEdge.target.toRotationLowerSet : Set (Rotation smp)) \
                    (τ'.toSMEdge.source.toRotationLowerSet : Set (Rotation smp)) := by
                  rw [hDiff]
                  exact Set.mem_singleton _
                rw [← hEqRot]
                exact hInDiff.1
              · have hlt' : i.val < r := by omega
                have hInM : L[i].toRotation ∈ M.toRotationLowerSet := (hMem i).mpr ⟨hlt', hiD⟩
                exact (stableMatchingOrderIsoLowerSet.monotone hM_le_elim) hInM
          · intro i hlt hiD a
            by_cases hEqr : i.val = r
            · have hij : i = j := Fin.ext hEqr
              subst hij
              have hEqW := τ'.eliminatedMatching_partnerOfWoman_woman a
              change τ'.eliminatedMatching.partnerOfWoman (L[j].woman a) ≼[L[j].woman a]
                L[j].man (cyclePrev L[j].hk a)
              rw [hEqW]
              exact (L[j].woman a).prefersOrEqual_refl _
            · have hlt' : i.val < r := by omega
              have hPrev := hWomen i hlt' hiD a
              have hMono := (Lattice.le_iff_women_reverse M τ'.eliminate).mp hM_le_elim (L[i].woman a)
              exact (L[i].woman a).prefersOrEqual_trans hMono hPrev
        · -- `j ∉ D` のときは `M` をそのまま引き継ぐ
          refine ⟨M, ?_, ?_⟩
          · intro i
            rw [hMem i]
            constructor
            · rintro ⟨hlt, hiD⟩
              exact ⟨by omega, hiD⟩
            · rintro ⟨hlt, hiD⟩
              have hNe : i.val ≠ r := by
                intro hEqr
                have hij : i = j := Fin.ext hEqr
                subst hij
                exact hjD hiD
              exact ⟨by omega, hiD⟩
          · intro i hlt hiD a
            have hNe : i.val ≠ r := by
              intro hEqr
              have hij : i = j := Fin.ext hEqr
              subst hij
              exact hjD hiD
            exact hWomen i (by omega) hiD a
  obtain ⟨M, hMem, _⟩ := hStep L.length le_rfl
  refine ⟨M, fun i => ?_⟩
  rw [hMem i]
  exact ⟨fun h => h.2, fun h => ⟨i.isLt, h⟩⟩

/-- 回転グラフ（Type 1 辺 ∪ Type 2 辺）の推移反射閉包は、既存の `Rotation smp` の半順序と一致する。 -/
theorem reflTransGen_rotationGraphEdge_iff_le (smp : SMP n)
    (i j : Fin (allExposedRotations smp).length) :
    Relation.ReflTransGen
      (fun a b : Fin (allExposedRotations smp).length =>
        RotationGraphEdge (allExposedRotations smp)[a] (allExposedRotations smp)[b]) i j ↔
      (allExposedRotations smp)[i].toRotation ≤ (allExposedRotations smp)[j].toRotation := by
  constructor
  · intro hPath
    induction hPath with
    | refl => exact le_rfl
    | tail _ hStep ih => exact ih.trans (rotationGraphEdge_le hStep)
  · intro hLe
    let D : Set (Fin (allExposedRotations smp).length) :=
      {a | Relation.ReflTransGen
        (fun x y : Fin (allExposedRotations smp).length =>
          RotationGraphEdge (allExposedRotations smp)[x] (allExposedRotations smp)[y]) a j}
    have hClosed : ∀ a b : Fin (allExposedRotations smp).length,
        RotationGraphEdge (allExposedRotations smp)[a] (allExposedRotations smp)[b] →
        b ∈ D → a ∈ D := by
      intro a b hab hb
      exact Relation.ReflTransGen.head hab hb
    obtain ⟨M, hMem⟩ := exists_matching_of_graphClosed_aux
      (allExposedRotations smp)
      (allExposedRotations_isExposedChain smp)
      (allExposedRotations_bijective smp)
      D hClosed
    have hjInM : (allExposedRotations smp)[j].toRotation ∈ M.toRotationLowerSet :=
      (hMem j).mpr Relation.ReflTransGen.refl
    have hiInM : (allExposedRotations smp)[i].toRotation ∈ M.toRotationLowerSet :=
      M.toRotationLowerSet.lower hLe hjInM
    exact (hMem i).mp hiInM

end Rotation
end SMP
end StableMatching
