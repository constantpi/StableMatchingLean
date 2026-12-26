import StableMatching.Rotation.ComputableBirkhoff

namespace StableMatching
namespace SMP
namespace Rotation
namespace RotationPoset

/-- `cur` が先頭 `r` 個まで決定済み（`r` 以降は `false`）で、すでに下方閉性を満たしていること。 -/
private def IsPartialDownset {smp : SMP n} (P : RotationPoset smp)
    (r : ℕ) (cur : Vector Bool P.size) : Prop :=
  (∀ i : Fin P.size, r ≤ i.val → cur[i] = false) ∧
  (∀ a b : P.Elem, a ≤ b → cur[b.idx] = true → cur[a.idx] = true)

/-- 添字 `i` のすべての前駆要素（`< i`）が `cur` に含まれているか判定する。 -/
private def canInclude {smp : SMP n} (P : RotationPoset smp)
    (cur : Vector Bool P.size) (i : Fin P.size) : Bool :=
  (List.finRange i.val).all fun j =>
    let jf : Fin P.size := ⟨j.val, lt_trans j.isLt i.isLt⟩
    !P.reach[jf][i] || cur[jf]

private theorem canInclude_eq_true_iff {smp : SMP n} (P : RotationPoset smp)
    (cur : Vector Bool P.size) (i : Fin P.size) :
    canInclude P cur i = true ↔
      ∀ j : Fin P.size, j.val < i.val → P.reach[j][i] = true → cur[j] = true := by
  unfold canInclude
  rw [List.all_eq_true]
  constructor
  · intro h j hjlt hReach
    have hRes := h ⟨j.val, hjlt⟩ (List.mem_finRange _)
    dsimp only at hRes
    have hRes' : (!P.reach[j][i] || cur[j]) = true := by
      simpa only [Fin.getElem_fin] using hRes
    rw [hReach] at hRes'
    simpa using hRes'
  · intro h j _
    dsimp only
    let jf : Fin P.size := ⟨j.val, lt_trans j.isLt i.isLt⟩
    cases hR : P.reach[jf][i]
    · simp only [Bool.not_false, Bool.true_or]
    · simp only [Bool.not_true, Bool.false_or]
      exact h jf j.isLt hR

private theorem isPartialDownset_false_step {smp : SMP n} {P : RotationPoset smp}
    {r : ℕ} {cur : Vector Bool P.size} (hcur : IsPartialDownset P r cur) :
    IsPartialDownset P (r + 1) cur :=
  ⟨fun i hi => hcur.1 i (by omega), hcur.2⟩

private theorem isPartialDownset_true_step {smp : SMP n} {P : RotationPoset smp}
    {r : ℕ} (hrlt : r < P.size) {cur : Vector Bool P.size}
    (hcur : IsPartialDownset P r cur)
    (hCan : canInclude P cur ⟨r, hrlt⟩ = true) :
    IsPartialDownset P (r + 1) (cur.set r true) := by
  have hCan' := (canInclude_eq_true_iff P cur ⟨r, hrlt⟩).mp hCan
  constructor
  · intro j hj
    have hNe : r ≠ j.val := by omega
    simp only [Fin.getElem_fin, Vector.getElem_set, if_neg hNe]
    exact hcur.1 j (by omega)
  · intro a b hab hb
    by_cases hbr : r = b.idx.val
    · by_cases har : r = a.idx.val
      · simp only [Fin.getElem_fin, Vector.getElem_set, if_pos har]
      · have ha_le_b : a.idx ≤ b.idx := P.le_imp_index_le a.idx b.idx hab
        have ha_lt : a.idx.val < r := by
          have : a.idx.val ≤ b.idx.val := ha_le_b
          omega
        have hReach : P.reach[a.idx][(⟨r, hrlt⟩ : Fin P.size)] = true := by
          have hbeq : b.idx = ⟨r, hrlt⟩ := Fin.ext hbr.symm
          have hab' : P.reach[a.idx][b.idx] = true := hab
          simpa only [← hbeq] using hab'
        simp only [Fin.getElem_fin, Vector.getElem_set, if_neg har]
        exact hCan' a.idx ha_lt hReach
    · simp only [Fin.getElem_fin, Vector.getElem_set, if_neg hbr] at hb
      by_cases har : r = a.idx.val
      · simp only [Fin.getElem_fin, Vector.getElem_set, if_pos har]
      · simp only [Fin.getElem_fin, Vector.getElem_set, if_neg har]
        exact hcur.2 a b hab hb

/-- トポロジカル順に下方閉集合を DFS で重複なく列挙する補助関数。 -/
private def enumerateDownsetsAux {smp : SMP n} (P : RotationPoset smp)
    (r : ℕ) (hr : r ≤ P.size) (cur : Vector Bool P.size)
    (hcur : IsPartialDownset P r cur) : List P.Downset :=
  if hEq : r = P.size then
    [⟨cur, hcur.2⟩]
  else
    have hrlt : r < P.size := by omega
    let falseBranch :=
      enumerateDownsetsAux P (r + 1) (by omega) cur (isPartialDownset_false_step hcur)
    if hCan : canInclude P cur ⟨r, hrlt⟩ = true then
      let trueBranch :=
        enumerateDownsetsAux P (r + 1) (by omega) (cur.set r true)
          (isPartialDownset_true_step hrlt hcur hCan)
      falseBranch ++ trueBranch
    else
      falseBranch
termination_by P.size - r

private theorem mem_enumerateDownsetsAux_iff {smp : SMP n} (P : RotationPoset smp)
    (r : ℕ) (hr : r ≤ P.size) (cur : Vector Bool P.size)
    (hcur : IsPartialDownset P r cur) (D : P.Downset) :
    D ∈ enumerateDownsetsAux P r hr cur hcur ↔
      ∀ j : Fin P.size, j.val < r → D.mem[j] = cur[j] := by
  rw [enumerateDownsetsAux]
  by_cases hEq : r = P.size
  · rw [dif_pos hEq]
    subst hEq
    simp only [List.mem_singleton]
    constructor
    · rintro rfl j _
      rfl
    · intro hAll
      apply Downset.ext
      apply Vector.ext
      intro j hj
      exact hAll ⟨j, hj⟩ hj
  · rw [dif_neg hEq]
    dsimp only
    have hrlt : r < P.size := by omega
    by_cases hCan : canInclude P cur ⟨r, hrlt⟩ = true
    · rw [dif_pos hCan]
      rw [List.mem_append,
        mem_enumerateDownsetsAux_iff P (r + 1) (by omega) cur _ D,
        mem_enumerateDownsetsAux_iff P (r + 1) (by omega) (cur.set r true) _ D]
      constructor
      · rintro (hF | hT) j hjlt
        · exact hF j (by omega)
        · have h := hT j (by omega)
          have hNe : r ≠ j.val := by omega
          simpa only [Fin.getElem_fin, Vector.getElem_set, if_neg hNe] using h
      · intro hPre
        cases hDr : D.mem[(⟨r, hrlt⟩ : Fin P.size)]
        · left
          intro j hjlt
          by_cases hjeq : j.val = r
          · have hjf : j = ⟨r, hrlt⟩ := Fin.ext hjeq
            rw [hjf, hDr, hcur.1 ⟨r, hrlt⟩ le_rfl]
          · exact hPre j (by omega)
        · right
          intro j hjlt
          by_cases hjeq : r = j.val
          · have hjf : j = ⟨r, hrlt⟩ := Fin.ext hjeq.symm
            rw [hjf, hDr]
            simp only [Fin.getElem_fin, Vector.getElem_set, ↓reduceIte]
          · simp only [Fin.getElem_fin, Vector.getElem_set, if_neg hjeq]
            exact hPre j (by omega)
    · rw [dif_neg hCan]
      rw [mem_enumerateDownsetsAux_iff P (r + 1) (by omega) cur _ D]
      constructor
      · intro hF j hjlt
        exact hF j (by omega)
      · intro hPre j hjlt
        by_cases hjeq : j.val = r
        · have hjf : j = ⟨r, hrlt⟩ := Fin.ext hjeq
          rw [hjf, hcur.1 ⟨r, hrlt⟩ le_rfl]
          cases hDr : D.mem[(⟨r, hrlt⟩ : Fin P.size)]
          · rfl
          · exfalso
            apply hCan
            rw [canInclude_eq_true_iff]
            intro k hklt hReach
            rw [← hPre k hklt]
            exact D.lower ⟨k⟩ ⟨⟨r, hrlt⟩⟩ hReach hDr
        · exact hPre j (by omega)
termination_by P.size - r

private theorem nodup_enumerateDownsetsAux {smp : SMP n} (P : RotationPoset smp)
    (r : ℕ) (hr : r ≤ P.size) (cur : Vector Bool P.size)
    (hcur : IsPartialDownset P r cur) :
    (enumerateDownsetsAux P r hr cur hcur).Nodup := by
  rw [enumerateDownsetsAux]
  by_cases hEq : r = P.size
  · rw [dif_pos hEq]
    exact List.nodup_singleton _
  · rw [dif_neg hEq]
    dsimp only
    have hrlt : r < P.size := by omega
    by_cases hCan : canInclude P cur ⟨r, hrlt⟩ = true
    · rw [dif_pos hCan]
      rw [List.nodup_append]
      refine ⟨nodup_enumerateDownsetsAux P (r + 1) (by omega) cur _,
        nodup_enumerateDownsetsAux P (r + 1) (by omega) (cur.set r true) _, ?_⟩
      intro D₁ hD₁ D₂ hD₂ hEqD
      subst hEqD
      have h1 := (mem_enumerateDownsetsAux_iff P (r + 1) (by omega) cur _ D₁).mp hD₁
        ⟨r, hrlt⟩ (Nat.lt_succ_self r)
      have h2 := (mem_enumerateDownsetsAux_iff P (r + 1) (by omega) (cur.set r true) _ D₁).mp hD₂
        ⟨r, hrlt⟩ (Nat.lt_succ_self r)
      rw [hcur.1 ⟨r, hrlt⟩ le_rfl] at h1
      simp only [Fin.getElem_fin, Vector.getElem_set, ↓reduceIte] at h1 h2
      rw [h1] at h2
      exact Bool.false_ne_true h2
    · rw [dif_neg hCan]
      exact nodup_enumerateDownsetsAux P (r + 1) (by omega) cur _
termination_by P.size - r

/-- `RotationPoset` のすべての下方閉集合を重複なく列挙する（出力数あたり多項式時間）。 -/
def allDownsets {smp : SMP n} (P : RotationPoset smp) : List P.Downset :=
  let init : Vector Bool P.size := Vector.replicate P.size false
  have hInit : IsPartialDownset P 0 init := by
    constructor
    · intro i _; simp [init]
    · intro _ b _ hb; simp [init] at hb
  enumerateDownsetsAux P 0 (Nat.zero_le _) init hInit

/-- 任意の下方閉集合は `P.allDownsets` に含まれる。 -/
theorem mem_allDownsets {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    D ∈ P.allDownsets := by
  exact (mem_enumerateDownsetsAux_iff P 0 (Nat.zero_le _) _ _ D).mpr (fun j hj => by omega)

/-- `P.allDownsets` は重複を持たない。 -/
theorem allDownsets_nodup {smp : SMP n} (P : RotationPoset smp) :
    P.allDownsets.Nodup :=
  nodup_enumerateDownsetsAux P 0 (Nat.zero_le _) _ _

/-- 回転 poset `P` からすべての安定マッチングを重複なく列挙する（出力数あたり多項式時間）。 -/
def allStableMatchings {smp : SMP n} (P : RotationPoset smp) : List (StableMatching smp) :=
  P.allDownsets.map P.ofDownset

/-- 任意の安定マッチングは `P.allStableMatchings` に含まれる。 -/
theorem mem_allStableMatchings {smp : SMP n} (P : RotationPoset smp) (M : StableMatching smp) :
    M ∈ P.allStableMatchings := by
  unfold allStableMatchings
  rw [List.mem_map]
  exact ⟨P.toDownset M, P.mem_allDownsets (P.toDownset M), P.ofDownset_toDownset M⟩

/-- `P.allStableMatchings` は重複を持たない。 -/
theorem allStableMatchings_nodup {smp : SMP n} (P : RotationPoset smp) :
    P.allStableMatchings.Nodup := by
  unfold allStableMatchings
  apply List.Nodup.map _ P.allDownsets_nodup
  intro D₁ D₂ hEq
  have h := congrArg P.toDownset hEq
  simpa only [P.toDownset_ofDownset] using h

end RotationPoset
end Rotation

/-- すべての安定マッチングを重複なく列挙する（出力数あたり多項式時間）。 -/
def allStableMatchings (smp : SMP n) : List (StableMatching smp) :=
  smp.rotationPoset.allStableMatchings

/-- 任意の安定マッチングは `smp.allStableMatchings` に含まれる。 -/
theorem mem_allStableMatchings (smp : SMP n) (M : StableMatching smp) :
    M ∈ smp.allStableMatchings :=
  smp.rotationPoset.mem_allStableMatchings M

/-- `smp.allStableMatchings` は重複を持たない。 -/
theorem allStableMatchings_nodup (smp : SMP n) :
    smp.allStableMatchings.Nodup :=
  smp.rotationPoset.allStableMatchings_nodup

/-- `smp.allStableMatchings` の長さは安定マッチングの総数に等しい。 -/
theorem length_allStableMatchings (smp : SMP n) :
    smp.allStableMatchings.length = Fintype.card (StableMatching smp) := by
  have hEq : smp.allStableMatchings.toFinset = Finset.univ := by
    ext M
    simp [mem_allStableMatchings]
  rw [← List.toFinset_card_of_nodup (allStableMatchings_nodup smp), hEq, Finset.card_univ]

end SMP
end StableMatching
