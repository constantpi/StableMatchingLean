import StableMatching.Rotation.ComputableBirkhoff

namespace StableMatching
namespace SMP

/-- `(m, w)` が安定ペアである（ある安定マッチングに含まれる）こと。 -/
def IsStablePair (smp : SMP n) (m : smp.Man) (w : smp.Woman) : Prop :=
  ∃ M : StableMatching smp, M.matching.partnerOfMan m = w

/-- `(m, w)` が固定ペアである（すべての安定マッチングに含まれる）こと。 -/
def IsFixedPair (smp : SMP n) (m : smp.Man) (w : smp.Woman) : Prop :=
  ∀ M : StableMatching smp, M.matching.partnerOfMan m = w

/-- `(m, w)` が固定ペアであることと、男性最適・女性最適の両方で相手が `w` であることは同値。 -/
theorem isFixedPair_iff (smp : SMP n) (m : smp.Man) (w : smp.Woman) :
    smp.IsFixedPair m w ↔
      smp.galeShapley.matching.partnerOfMan m = w ∧
      smp.womanOptimal.matching.partnerOfMan m = w := by
  constructor
  · intro h
    exact ⟨h smp.galeShapley, h smp.womanOptimal⟩
  · rintro ⟨hMin, hMax⟩ M
    have h1 : w ≼[m] M.matching.partnerOfMan m := by
      rw [← hMin]
      exact galeShapley_le smp M m
    have h2 : M.matching.partnerOfMan m ≼[m] w := by
      rw [← hMax]
      exact le_womanOptimal smp M m
    exact m.prefersOrEqual_antisymm h2 h1

/-- 固定ペアかどうかの多項式時間判定。 -/
instance isFixedPairDecidable (smp : SMP n) (m : smp.Man) (w : smp.Woman) :
    Decidable (smp.IsFixedPair m w) :=
  decidable_of_iff
    (smp.galeShapley.matching.partnerOfMan m = w ∧ smp.womanOptimal.matching.partnerOfMan m = w)
    (isFixedPair_iff smp m w).symm

/-- すべての固定ペアを重複なく列挙する（多項式時間）。 -/
def fixedPairs (smp : SMP n) : List (smp.Man × smp.Woman) :=
  let Mmin := smp.galeShapley
  let Mmax := smp.womanOptimal
  (Man.iterator (smp := smp)).filterMap fun m =>
    let w := Mmin.matching.partnerOfMan m
    if w = Mmax.matching.partnerOfMan m then some (m, w) else none

/-- `Man.iterator` は重複を持たない。 -/
private theorem man_iterator_nodup (smp : SMP n) :
    (Man.iterator (smp := smp)).Nodup := by
  unfold Man.iterator
  rw [List.nodup_ofFn]
  intro i j h
  exact congrArg Man.val h

/-- 任意の男性は `Man.iterator` に含まれる。 -/
private theorem mem_man_iterator {smp : SMP n} (m : smp.Man) :
    m ∈ (Man.iterator (smp := smp)) := by
  cases m with
  | mk i => simp [Man.iterator]

/-- `(m, w)` が `smp.fixedPairs` に含まれることと固定ペアであることは同値。 -/
theorem mem_fixedPairs_iff (smp : SMP n) (m : smp.Man) (w : smp.Woman) :
    (m, w) ∈ smp.fixedPairs ↔ smp.IsFixedPair m w := by
  rw [isFixedPair_iff]
  unfold fixedPairs
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨m', _, hSome⟩
    split_ifs at hSome with hEq
    · simp only [Option.some.injEq, Prod.mk.injEq] at hSome
      rcases hSome with ⟨rfl, rfl⟩
      exact ⟨rfl, hEq.symm⟩
  · rintro ⟨hMin, hMax⟩
    refine ⟨m, mem_man_iterator m, ?_⟩
    have hEq : smp.galeShapley.matching.partnerOfMan m = smp.womanOptimal.matching.partnerOfMan m :=
      hMin.trans hMax.symm
    simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
    exact hMax

/-- `smp.fixedPairs` は重複を持たない。 -/
theorem fixedPairs_nodup (smp : SMP n) : smp.fixedPairs.Nodup := by
  unfold fixedPairs
  apply List.Nodup.filterMap _ (man_iterator_nodup smp)
  intro m₁ m₂ p h₁ h₂
  dsimp only at h₁ h₂
  split_ifs at h₁ with hEq₁
  · split_ifs at h₂ with hEq₂
    · simp only [Option.mem_def, Option.some.injEq] at h₁ h₂
      have hProd : (m₁, smp.galeShapley.matching.partnerOfMan m₁) =
          (m₂, smp.galeShapley.matching.partnerOfMan m₂) := h₁.trans h₂.symm
      exact (Prod.mk.inj hProd).1
    · simp at h₂
  · simp at h₁

namespace Rotation
namespace RotationPoset

/-- 回転 poset `P` からすべての安定ペアを多項式時間で列挙する。 -/
def stablePairs {smp : SMP n} (P : RotationPoset smp) : List (smp.Man × smp.Woman) :=
  let base := (Man.iterator (smp := smp)).map fun m => (m, smp.galeShapley.matching.partnerOfMan m)
  let rotPairs := (List.finRange P.size).flatMap fun i =>
    let τ := P.rotations[i]
    (List.finRange τ.k).map fun a => (τ.man a, τ.woman (cycleNext τ.hk a))
  base ++ rotPairs

/-- 合法な回転除去列において、終点のパートナーは始点のパートナーか、列中の回転の変更後パートナーに一致する。 -/
private theorem partnerOfMan_of_isEliminationSequence {smp : SMP n}
    {M N : StableMatching smp} {rs : List (Rotation smp)}
    (hSeq : IsEliminationSequence M rs N) (m : smp.Man) :
    N.matching.partnerOfMan m = M.matching.partnerOfMan m ∨
      ∃ τ : ExposedRotation smp,
        τ.toRotation ∈ rs ∧
        ∃ a : Fin τ.k, τ.man a = m ∧ τ.woman (cycleNext τ.hk a) = N.matching.partnerOfMan m := by
  induction hSeq with
  | nil M => exact Or.inl rfl
  | cons τ hTail ih =>
      rcases ih with hEq | ⟨τ', hMem, a, ha, hw⟩
      · by_cases hm : τ.ContainsMan m
        · obtain ⟨a, ha⟩ := hm
          refine Or.inr ⟨τ, List.mem_cons_self, a, ha, ?_⟩
          rw [hEq, ← ha, τ.eliminate_partnerOfMan_man a]
        · left
          rw [hEq, τ.eliminate_partnerOfMan_of_not_contains m hm]
      · exact Or.inr ⟨τ', List.mem_cons_of_mem _ hMem, a, ha, hw⟩

/-- `(m, w)` が `P.stablePairs` に含まれることと安定ペアであることは同値。 -/
theorem mem_stablePairs_iff {smp : SMP n} (P : RotationPoset smp)
    (m : smp.Man) (w : smp.Woman) :
    (m, w) ∈ P.stablePairs ↔ smp.IsStablePair m w := by
  unfold stablePairs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro (⟨m', _, hEq⟩ | ⟨i, a, hEq⟩)
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨smp.galeShapley, rfl⟩
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact ⟨P.rotations[i].eliminate, P.rotations[i].eliminate_partnerOfMan_man a⟩
  · rintro ⟨M, hMw⟩
    have hSeq := eliminationSequenceBetween_isEliminationSequence
      smp.galeShapley M (galeShapley_le smp M)
    rcases partnerOfMan_of_isEliminationSequence hSeq m with hBase | ⟨τ, _, a, ha, hw⟩
    · left
      refine ⟨m, mem_man_iterator m, ?_⟩
      rw [← hMw, hBase]
    · right
      obtain ⟨i, hiEq⟩ := P.bijective_toRotation.2 τ.toRotation
      have hEdgeEquiv : P.rotations[i].toSMEdge.Equivalent τ.toSMEdge :=
        (SMEdge.toRotation_eq_iff _ _).mp hiEq
      have hChg : τ.toSMEdge.IsChangedPair m (τ.woman a) :=
        (τ.toSMEdge_isChangedPair_iff m (τ.woman a)).mpr ⟨a, ha.symm, rfl⟩
      have hChgI : P.rotations[i].toSMEdge.IsChangedPair m (τ.woman a) :=
        (hEdgeEquiv m (τ.woman a)).mpr hChg
      obtain ⟨b, hbm, _⟩ := (P.rotations[i].toSMEdge_isChangedPair_iff m (τ.woman a)).mp hChgI
      have hTargetEq := SMEdge.target_partnerOfMan_eq_of_isChangedPair m (τ.woman a) hChgI hChg
      refine ⟨i, b, Prod.ext hbm.symm ?_⟩
      have h1 : P.rotations[i].toSMEdge.target.matching.partnerOfMan m =
          P.rotations[i].woman (cycleNext P.rotations[i].hk b) := by
        change P.rotations[i].eliminate.matching.partnerOfMan m = _
        rw [hbm, P.rotations[i].eliminate_partnerOfMan_man b]
      have h2 : τ.toSMEdge.target.matching.partnerOfMan m = w := by
        change τ.eliminate.matching.partnerOfMan m = w
        rw [← ha, τ.eliminate_partnerOfMan_man a, hw, hMw]
      rw [← h1, hTargetEq, h2]

/-- 異なる 2 つの回転が同じ変更後ペアを持つことはない。 -/
private theorem ne_afterPair_of_lt_rotation {smp : SMP n}
    {τ₁ τ₂ : ExposedRotation smp}
    (hLt : τ₁.toRotation < τ₂.toRotation)
    (a : Fin τ₁.k) (b : Fin τ₂.k)
    (hMan : τ₁.man a = τ₂.man b) :
    τ₁.woman (cycleNext τ₁.hk a) ≠ τ₂.woman (cycleNext τ₂.hk b) := by
  intro hAfterEq
  -- `τ₁.toRotation ∈ τ₂.M.toRotationLowerSet` を示す
  have hDiff := τ₂.toSMEdge.toRotationLowerSet_target_diff_source
  have hInTarget : τ₂.toRotation ∈ τ₂.eliminate.toRotationLowerSet := by
    have hMem : τ₂.toRotation ∈
        (τ₂.toSMEdge.target.toRotationLowerSet : Set (Rotation smp)) \
        (τ₂.toSMEdge.source.toRotationLowerSet : Set (Rotation smp)) := by
      rw [hDiff]
      exact Set.mem_singleton _
    exact hMem.1
  have hτ₁InTarget : τ₁.toRotation ∈ τ₂.eliminate.toRotationLowerSet :=
    τ₂.eliminate.toRotationLowerSet.lower hLt.le hInTarget
  have hτ₁InSource : τ₁.toRotation ∈ τ₂.M.toRotationLowerSet := by
    by_contra hNotIn
    have hMem : τ₁.toRotation ∈
        (τ₂.toSMEdge.target.toRotationLowerSet : Set (Rotation smp)) \
        (τ₂.toSMEdge.source.toRotationLowerSet : Set (Rotation smp)) :=
      ⟨hτ₁InTarget, hNotIn⟩
    rw [hDiff, Set.mem_singleton_iff] at hMem
    exact hLt.ne hMem
  have hChg₁ : τ₁.toSMEdge.IsChangedPair (τ₁.man a) (τ₁.woman a) :=
    (τ₁.toSMEdge_isChangedPair_iff _ _).mpr ⟨a, rfl, rfl⟩
  have hWorse₁ : ∃ Q : StableMatching smp,
      τ₁.woman a ≺[τ₁.man a] Q.matching.partnerOfMan (τ₁.man a) :=
    ⟨τ₁.eliminate, by rw [τ₁.eliminate_partnerOfMan_man a]; exact τ₁.movesDown a⟩
  have hSup₁ : (toSupIrred τ₁.toRotation).1 = Lattice.partnerThreshold (τ₁.man a) (τ₁.woman a) :=
    τ₁.toSMEdge.supIrred_eq_partnerThreshold hChg₁
  have hSupLe : (toSupIrred τ₁.toRotation).1 ≤ τ₂.M :=
    (StableMatching.mem_toRotationLowerSet_iff τ₂.M τ₁.toRotation).mp hτ₁InSource
  rw [hSup₁] at hSupLe
  have hFromSource : τ₁.toSMEdge.source.matching.partnerOfMan (τ₁.man a) ≺[τ₁.man a]
      τ₂.M.matching.partnerOfMan (τ₁.man a) := by
    change τ₁.M.matching.partnerOfMan (τ₁.man a) ≺[τ₁.man a] τ₂.M.matching.partnerOfMan (τ₁.man a)
    rw [τ₁.matched a]
    exact (Lattice.partnerThreshold_le_iff (τ₁.man a) (τ₁.woman a) hWorse₁ τ₂.M).mp hSupLe
  have hToTarget : τ₂.M.matching.partnerOfMan (τ₁.man a) ≺[τ₁.man a]
      τ₁.toSMEdge.target.matching.partnerOfMan (τ₁.man a) := by
    change τ₂.M.matching.partnerOfMan (τ₁.man a) ≺[τ₁.man a]
      τ₁.eliminate.matching.partnerOfMan (τ₁.man a)
    rw [τ₁.eliminate_partnerOfMan_man a, hAfterEq, hMan, τ₂.matched b]
    exact τ₂.movesDown b
  exact τ₁.toSMEdge.not_exists_intermediate_stable_partner (τ₁.man a)
    (τ₂.M.matching.partnerOfMan (τ₁.man a)) hFromSource hToTarget ⟨τ₂.M, rfl⟩

/-- `P.stablePairs` は重複を持たない。 -/
theorem stablePairs_nodup {smp : SMP n} (P : RotationPoset smp) : P.stablePairs.Nodup := by
  unfold stablePairs
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · -- base の重複なし
    apply List.Nodup.map _ (man_iterator_nodup smp)
    intro m₁ m₂ h
    exact (Prod.mk.inj h).1
  · -- rotPairs の重複なし
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro i _
      apply List.Nodup.map _ (List.nodup_finRange _)
      intro a b h
      exact P.rotations[i].man_injective (Prod.mk.inj h).1
    · apply (List.nodup_finRange P.size).imp_of_mem
      · intro i j _ _ hij
        intro p hp₁ hp₂
        simp only [List.mem_map, List.mem_finRange, true_and] at hp₁ hp₂
        obtain ⟨a, rfl⟩ := hp₁
        obtain ⟨b, hb⟩ := hp₂
        rcases Prod.mk.inj hb with ⟨hMan, hWoman⟩
        have hCon₁ : P.rotations[i].toRotation.ContainsMan (P.rotations[i].man a) :=
          ⟨P.rotations[i].woman a,
            (P.rotations[i].toSMEdge_isChangedPair_iff _ _).mpr ⟨a, rfl, rfl⟩⟩
        have hCon₂ : P.rotations[j].toRotation.ContainsMan (P.rotations[i].man a) :=
          ⟨P.rotations[j].woman b,
            (P.rotations[j].toSMEdge_isChangedPair_iff _ _).mpr ⟨b, hMan.symm, rfl⟩⟩
        have hNeRot : P.rotations[i].toRotation ≠ P.rotations[j].toRotation :=
          fun hEq => hij (P.bijective_toRotation.1 hEq)
        rcases le_total_of_containsMan (P.rotations[i].man a) hCon₁ hCon₂ with hLe | hLe
        · exact ne_afterPair_of_lt_rotation (lt_of_le_of_ne hLe hNeRot) a b hMan.symm hWoman.symm
        · exact ne_afterPair_of_lt_rotation (lt_of_le_of_ne hLe hNeRot.symm) b a hMan hWoman
  · -- base と rotPairs は互いに素
    intro p hpBase q hpRot hEqpq
    subst hEqpq
    simp only [List.mem_map] at hpBase
    obtain ⟨m, _, rfl⟩ := hpBase
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hpRot
    obtain ⟨i, a, hEq⟩ := hpRot
    rcases Prod.mk.inj hEq with ⟨hMan, hWoman⟩
    have hLe : smp.galeShapley.matching.partnerOfMan m ≼[m] P.rotations[i].M.matching.partnerOfMan m :=
      galeShapley_le smp P.rotations[i].M m
    rw [← hWoman, ← hMan, P.rotations[i].matched a] at hLe
    exact ((P.rotations[i].man a).prefers_iff_not_prefersOrEqual _ _).mp
      (P.rotations[i].movesDown a) hLe

end RotationPoset
end Rotation

/-- すべての安定ペアを重複なく列挙する（多項式時間）。 -/
def stablePairs (smp : SMP n) : List (smp.Man × smp.Woman) :=
  smp.rotationPoset.stablePairs

/-- `(m, w)` が `smp.stablePairs` に含まれることと安定ペアであることは同値。 -/
theorem mem_stablePairs_iff (smp : SMP n) (m : smp.Man) (w : smp.Woman) :
    (m, w) ∈ smp.stablePairs ↔ smp.IsStablePair m w :=
  smp.rotationPoset.mem_stablePairs_iff m w

/-- `smp.stablePairs` は重複を持たない。 -/
theorem stablePairs_nodup (smp : SMP n) : smp.stablePairs.Nodup :=
  smp.rotationPoset.stablePairs_nodup

/-- 安定ペアかどうかの多項式時間判定。 -/
instance isStablePairDecidable (smp : SMP n) (m : smp.Man) (w : smp.Woman) :
    Decidable (smp.IsStablePair m w) :=
  decidable_of_iff ((m, w) ∈ smp.stablePairs) (mem_stablePairs_iff smp m w)

end SMP
end StableMatching
