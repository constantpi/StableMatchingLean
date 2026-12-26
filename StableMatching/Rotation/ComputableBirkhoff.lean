import StableMatching.Rotation.ComputablePoset

namespace StableMatching
namespace SMP
namespace Rotation

namespace RotationPoset

/-- `RotationPoset` 上の計算可能な下方閉集合（真偽値ベクトル表現）。 -/
structure Downset {smp : SMP n} (P : RotationPoset smp) where
  /-- 各回転 `i` が下方閉集合に含まれるかどうか。 -/
  mem : Vector Bool P.size
  /-- 下方閉性：`a ≤ b` かつ `b ∈ D` ならば `a ∈ D`。 -/
  lower : ∀ a b : P.Elem, a ≤ b → mem[b.idx] = true → mem[a.idx] = true

namespace Downset

variable {smp : SMP n} {P : RotationPoset smp}

/-- `Downset` の外延性（真偽値ベクトルが一致すれば等しい）。 -/
@[ext]
theorem ext {D₁ D₂ : P.Downset} (h : D₁.mem = D₂.mem) : D₁ = D₂ := by
  cases D₁; cases D₂
  cases h
  rfl

/-- `Downset` の等価性判定。 -/
instance : DecidableEq P.Downset :=
  fun D₁ D₂ =>
    decidable_of_iff (D₁.mem = D₂.mem) ⟨ext, fun h => by rw [h]⟩

/-- `Downset` 上の包含による半順序。 -/
instance : PartialOrder P.Downset where
  le D₁ D₂ := ∀ i : Fin P.size, D₁.mem[i] = true → D₂.mem[i] = true
  le_refl _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ i hi := h₂₃ i (h₁₂ i hi)
  le_antisymm D₁ D₂ h₁₂ h₂₁ := by
    apply ext
    apply Vector.ext
    intro i hi
    let fi : Fin P.size := ⟨i, hi⟩
    cases h1 : D₁.mem[fi] <;> cases h2 : D₂.mem[fi]
    · rfl
    · exact False.elim (by simpa [h1] using h₂₁ fi h2)
    · exact False.elim (by simpa [h2] using h₁₂ fi h1)
    · rfl

/-- `Downset` の半順序 `≤` の決定可能性。 -/
instance : DecidableLE P.Downset :=
  fun D₁ D₂ =>
    show Decidable (∀ i : Fin P.size, D₁.mem[i] = true → D₂.mem[i] = true) by infer_instance

/-- 計算可能な `Downset` に対応する理論層上の `LowerSet (Rotation smp)`。 -/
noncomputable def toLowerSet (D : P.Downset) : LowerSet (Rotation smp) where
  carrier := {ρ | ∃ i : Fin P.size, D.mem[i] = true ∧ P.rotations[i].toRotation = ρ}
  lower' := by
    rintro ρ σ hσρ ⟨j, hj, rfl⟩
    obtain ⟨i, rfl⟩ := P.bijective_toRotation.2 σ
    have hLe : (⟨i⟩ : P.Elem) ≤ ⟨j⟩ := (P.reach_iff_le i j).mpr hσρ
    exact ⟨i, D.lower ⟨i⟩ ⟨j⟩ hLe hj, rfl⟩

/-- `P.rotations[i].toRotation` が `D.toLowerSet` に属することと `D.mem[i] = true` は同値。 -/
@[simp]
theorem mem_toLowerSet_iff (D : P.Downset) (i : Fin P.size) :
    P.rotations[i].toRotation ∈ D.toLowerSet ↔ D.mem[i] = true := by
  constructor
  · rintro ⟨j, hj, hEq⟩
    have hij : j = i := P.bijective_toRotation.1 hEq
    rwa [← hij]
  · intro hi
    exact ⟨i, hi, rfl⟩

end Downset

/-- 露出回転 `τ` が安定マッチング `M` の下方閉集合に属するかどうかの同値条件。 -/
private theorem mem_toRotationLowerSet_iff_prefers {smp : SMP n}
    (M : StableMatching smp) (τ : ExposedRotation smp) (a : Fin τ.k) :
    τ.toRotation ∈ M.toRotationLowerSet ↔
      τ.woman a ≺[τ.man a] M.matching.partnerOfMan (τ.man a) := by
  rw [StableMatching.mem_toRotationLowerSet_iff]
  have hChg : τ.toSMEdge.IsChangedPair (τ.man a) (τ.woman a) :=
    (τ.toSMEdge_isChangedPair_iff (τ.man a) (τ.woman a)).mpr ⟨a, rfl, rfl⟩
  have hSup : (toSupIrred τ.toRotation).1 = Lattice.partnerThreshold (τ.man a) (τ.woman a) :=
    τ.toSMEdge.supIrred_eq_partnerThreshold hChg
  have hWorse : ∃ Q : StableMatching smp, τ.woman a ≺[τ.man a] Q.matching.partnerOfMan (τ.man a) :=
    ⟨τ.eliminate, by rw [τ.eliminate_partnerOfMan_man a]; exact τ.movesDown a⟩
  rw [hSup]
  exact Lattice.partnerThreshold_le_iff (τ.man a) (τ.woman a) hWorse M

/-- 安定マッチングに対応する計算可能な下方閉集合を求める（$O(K)$）。 -/
def toDownset {smp : SMP n} (P : RotationPoset smp) (M : StableMatching smp) : P.Downset where
  mem := Vector.ofFn fun i : Fin P.size =>
    let τ := P.rotations[i]
    let a₀ : Fin τ.k := ⟨0, by have := τ.hk; omega⟩
    decide (τ.woman a₀ ≺[τ.man a₀] M.matching.partnerOfMan (τ.man a₀))
  lower := by
    intro a b hab hb
    simp only [Fin.getElem_fin, Vector.getElem_ofFn, decide_eq_true_eq] at hb ⊢
    let τa := P.rotations[a.idx]
    let τb := P.rotations[b.idx]
    let a₀ : Fin τa.k := ⟨0, by have := τa.hk; omega⟩
    let b₀ : Fin τb.k := ⟨0, by have := τb.hk; omega⟩
    have hbIn : τb.toRotation ∈ M.toRotationLowerSet :=
      (mem_toRotationLowerSet_iff_prefers M τb b₀).mpr hb
    have hLe : τa.toRotation ≤ τb.toRotation := (P.reach_iff_le a.idx b.idx).mp hab
    have haIn : τa.toRotation ∈ M.toRotationLowerSet := M.toRotationLowerSet.lower hLe hbIn
    exact (mem_toRotationLowerSet_iff_prefers M τa a₀).mp haIn

/-- `toDownset` で得た計算可能な下方閉集合は、理論層の `M.toRotationLowerSet` と一致する。 -/
theorem toDownset_toLowerSet {smp : SMP n} (P : RotationPoset smp) (M : StableMatching smp) :
    (P.toDownset M).toLowerSet = M.toRotationLowerSet := by
  ext ρ
  obtain ⟨i, rfl⟩ := P.bijective_toRotation.2 ρ
  dsimp only
  change P.rotations[i].toRotation ∈ (P.toDownset M).toLowerSet ↔
    P.rotations[i].toRotation ∈ M.toRotationLowerSet
  rw [Downset.mem_toLowerSet_iff]
  let τ := P.rotations[i]
  let a₀ : Fin τ.k := ⟨0, by have := τ.hk; omega⟩
  simp only [toDownset, Fin.getElem_fin, Vector.getElem_ofFn, decide_eq_true_eq]
  exact (mem_toRotationLowerSet_iff_prefers M τ a₀).symm

/-- 露出回転 `τ` の変更後ペアを男性側のパートナー配列へ反映する。 -/
private def applyRotationToManVec {smp : SMP n} (τ : ExposedRotation smp)
    (manP : Vector smp.Woman n) : Vector smp.Woman n :=
  (List.finRange τ.k).foldl
    (fun acc a => acc.set (τ.man a).val (τ.woman (cycleNext τ.hk a)))
    manP

/-- 露出回転 `τ` の変更後ペアを女性側のパートナー配列へ反映する。 -/
private def applyRotationToWomanVec {smp : SMP n} (τ : ExposedRotation smp)
    (womanP : Vector smp.Man n) : Vector smp.Man n :=
  (List.finRange τ.k).foldl
    (fun acc a => acc.set (τ.woman a).val (τ.man (cyclePrev τ.hk a)))
    womanP

private theorem foldl_applyManVec {smp : SMP n} (τ : ExposedRotation smp)
    (l : List (Fin τ.k)) (manP : Vector smp.Woman n) (m : smp.Man) :
    (l.foldl (fun acc a => acc.set (τ.man a).val (τ.woman (cycleNext τ.hk a))) manP)[m.val] =
      if h : ∃ a ∈ l, τ.man a = m then
        τ.woman (cycleNext τ.hk (τ.indexOf m (by obtain ⟨a, _, ha⟩ := h; exact ⟨a, ha⟩)))
      else
        manP[m.val] := by
  induction l generalizing manP with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, ih]
      by_cases hInTail : ∃ b ∈ l, τ.man b = m
      · have hInAll : ∃ b ∈ a :: l, τ.man b = m := by
          obtain ⟨b, hb, hbm⟩ := hInTail
          exact ⟨b, List.mem_cons_of_mem a hb, hbm⟩
        simp only [dif_pos hInTail, dif_pos hInAll]
      · simp only [dif_neg hInTail]
        by_cases ham : τ.man a = m
        · have hInAll : ∃ b ∈ a :: l, τ.man b = m := ⟨a, List.mem_cons_self, ham⟩
          simp only [dif_pos hInAll]
          have hValEq : (τ.man a).val.val = m.val.val := congrArg (fun x : smp.Man => x.val.val) ham
          simp only [Fin.getElem_fin, Vector.getElem_set, if_pos hValEq]
          congr 2
          exact (τ.indexOf_eq m _ a ham).symm
        · have hNotAll : ¬ ∃ b ∈ a :: l, τ.man b = m := by
            rintro ⟨b, hb, hbm⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ham hbm
            · exact hInTail ⟨b, hb', hbm⟩
          simp only [dif_neg hNotAll]
          have hValNe : (τ.man a).val.val ≠ m.val.val := by
            intro h
            apply ham
            have hFin : (τ.man a).val = m.val := Fin.ext h
            cases h1 : τ.man a
            cases m
            simp only [h1] at hFin
            exact congrArg Man.mk hFin
          simp only [Fin.getElem_fin, Vector.getElem_set, if_neg hValNe]

private theorem foldl_applyWomanVec {smp : SMP n} (τ : ExposedRotation smp)
    (l : List (Fin τ.k)) (womanP : Vector smp.Man n) (w : smp.Woman) :
    (l.foldl (fun acc a => acc.set (τ.woman a).val (τ.man (cyclePrev τ.hk a))) womanP)[w.val] =
      if h : ∃ a ∈ l, τ.woman a = w then
        τ.man (cyclePrev τ.hk (τ.indexOfWoman w (by obtain ⟨a, _, ha⟩ := h; exact ⟨a, ha⟩)))
      else
        womanP[w.val] := by
  induction l generalizing womanP with
  | nil => simp
  | cons a l ih =>
      simp only [List.foldl_cons, ih]
      by_cases hInTail : ∃ b ∈ l, τ.woman b = w
      · have hInAll : ∃ b ∈ a :: l, τ.woman b = w := by
          obtain ⟨b, hb, hbw⟩ := hInTail
          exact ⟨b, List.mem_cons_of_mem a hb, hbw⟩
        simp only [dif_pos hInTail, dif_pos hInAll]
      · simp only [dif_neg hInTail]
        by_cases haw : τ.woman a = w
        · have hInAll : ∃ b ∈ a :: l, τ.woman b = w := ⟨a, List.mem_cons_self, haw⟩
          simp only [dif_pos hInAll]
          have hValEq : (τ.woman a).val.val = w.val.val := congrArg (fun x : smp.Woman => x.val.val) haw
          simp only [Fin.getElem_fin, Vector.getElem_set, if_pos hValEq]
          congr 2
          exact (τ.indexOfWoman_eq w _ a haw).symm
        · have hNotAll : ¬ ∃ b ∈ a :: l, τ.woman b = w := by
            rintro ⟨b, hb, hbw⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact haw hbw
            · exact hInTail ⟨b, hb', hbw⟩
          simp only [dif_neg hNotAll]
          have hValNe : (τ.woman a).val.val ≠ w.val.val := by
            intro h
            apply haw
            have hFin : (τ.woman a).val = w.val := Fin.ext h
            cases h1 : τ.woman a
            cases w
            simp only [h1] at hFin
            exact congrArg Woman.mk hFin
          simp only [Fin.getElem_fin, Vector.getElem_set, if_neg hValNe]

private theorem applyRotationToManVec_get {smp : SMP n} (τ : ExposedRotation smp)
    (manP : Vector smp.Woman n) (m : smp.Man) :
    (applyRotationToManVec τ manP)[m.val] =
      if hm : τ.ContainsMan m then
        τ.woman (cycleNext τ.hk (τ.indexOf m hm))
      else
        manP[m.val] := by
  unfold applyRotationToManVec
  rw [foldl_applyManVec]
  by_cases hm : τ.ContainsMan m
  · have hEx : ∃ a ∈ List.finRange τ.k, τ.man a = m := by
      obtain ⟨a, ha⟩ := hm
      exact ⟨a, List.mem_finRange a, ha⟩
    simp only [dif_pos hEx, dif_pos hm]
  · have hNotEx : ¬ ∃ a ∈ List.finRange τ.k, τ.man a = m := by
      rintro ⟨a, _, ha⟩
      exact hm ⟨a, ha⟩
    simp only [dif_neg hNotEx, dif_neg hm]

private theorem applyRotationToWomanVec_get {smp : SMP n} (τ : ExposedRotation smp)
    (womanP : Vector smp.Man n) (w : smp.Woman) :
    (applyRotationToWomanVec τ womanP)[w.val] =
      if hw : τ.ContainsWoman w then
        τ.man (cyclePrev τ.hk (τ.indexOfWoman w hw))
      else
        womanP[w.val] := by
  unfold applyRotationToWomanVec
  rw [foldl_applyWomanVec]
  by_cases hw : τ.ContainsWoman w
  · have hEx : ∃ a ∈ List.finRange τ.k, τ.woman a = w := by
      obtain ⟨a, ha⟩ := hw
      exact ⟨a, List.mem_finRange a, ha⟩
    simp only [dif_pos hEx, dif_pos hw]
  · have hNotEx : ¬ ∃ a ∈ List.finRange τ.k, τ.woman a = w := by
      rintro ⟨a, _, ha⟩
      exact hw ⟨a, ha⟩
    simp only [dif_neg hNotEx, dif_neg hw]

/-- `τ` と同じ回転を表す `τ'` を除去したときのパートナーは、`applyRotationToManVec` / `applyRotationToWomanVec` と一致する。 -/
private theorem applyRotation_eq_eliminate_of_toRotation_eq {smp : SMP n}
    {τ τ' : ExposedRotation smp} (hEq : τ'.toRotation = τ.toRotation)
    {manP : Vector smp.Woman n} {womanP : Vector smp.Man n}
    (hMan : ∀ m : smp.Man, manP[m.val] = τ'.M.matching.partnerOfMan m)
    (hWoman : ∀ w : smp.Woman, womanP[w.val] = τ'.M.matching.partnerOfWoman w) :
    (∀ m : smp.Man, (applyRotationToManVec τ manP)[m.val] = τ'.eliminate.matching.partnerOfMan m) ∧
    (∀ w : smp.Woman, (applyRotationToWomanVec τ womanP)[w.val] = τ'.eliminate.matching.partnerOfWoman w) := by
  have hEquiv : τ'.Equivalent τ := ExposedRotation.toRotation_eq_implies_equivalent hEq
  have hEdgeEquiv : τ'.toSMEdge.Equivalent τ.toSMEdge := (SMEdge.toRotation_eq_iff _ _).mp hEq
  have hManAfter : ∀ m : smp.Man,
      (applyRotationToManVec τ manP)[m.val] = τ'.eliminate.matching.partnerOfMan m := by
    intro m
    rw [applyRotationToManVec_get]
    by_cases hm : τ.ContainsMan m
    · simp only [dif_pos hm]
      let a := τ.indexOf m hm
      have ham : τ.man a = m := τ.man_indexOf m hm
      have hChg : τ.toSMEdge.IsChangedPair m (τ.woman a) :=
        (τ.toSMEdge_isChangedPair_iff m (τ.woman a)).mpr ⟨a, ham.symm, rfl⟩
      have hChg' : τ'.toSMEdge.IsChangedPair m (τ.woman a) := (hEdgeEquiv m (τ.woman a)).mpr hChg
      have hTarget := SMEdge.target_partnerOfMan_eq_of_isChangedPair m (τ.woman a) hChg' hChg
      change τ.woman (cycleNext τ.hk a) = τ'.toSMEdge.target.matching.partnerOfMan m
      rw [hTarget]
      change τ.woman (cycleNext τ.hk a) = τ.eliminate.matching.partnerOfMan m
      rw [← ham, τ.eliminate_partnerOfMan_man a]
    · simp only [dif_neg hm, hMan m]
      have hm' : ¬ τ'.ContainsMan m := by
        rintro ⟨b, rfl⟩
        obtain ⟨a, ha, _⟩ := (hEquiv (τ'.man b) (τ'.woman b)).mp ⟨b, rfl, rfl⟩
        exact hm ⟨a, ha.symm⟩
      exact (τ'.eliminate_partnerOfMan_of_not_contains m hm').symm
  refine ⟨hManAfter, fun w => ?_⟩
  apply τ'.eliminate.matching.partnerOfMan_injective
  rw [τ'.eliminate.matching.partnerOfMan_partnerOfWoman w, ← hManAfter]
  rw [applyRotationToWomanVec_get]
  by_cases hw : τ.ContainsWoman w
  · simp only [dif_pos hw]
    rw [applyRotationToManVec_get]
    set a := τ.indexOfWoman w hw
    have haw : τ.woman a = w := τ.woman_indexOfWoman w hw
    have hm : τ.ContainsMan (τ.man (cyclePrev τ.hk a)) := ⟨cyclePrev τ.hk a, rfl⟩
    simp only [dif_pos hm]
    rw [τ.indexOf_eq _ hm (cyclePrev τ.hk a) rfl, τ.cycleNext_cyclePrev a, haw]
  · simp only [dif_neg hw, hWoman w]
    rw [applyRotationToManVec_get]
    have hm : ¬ τ.ContainsMan (τ'.M.matching.partnerOfWoman w) := by
      rintro ⟨a, ha⟩
      obtain ⟨b, hbm, hbw⟩ := (hEquiv (τ.man a) (τ.woman a)).mpr ⟨a, rfl, rfl⟩
      have hPartner : τ'.M.matching.partnerOfMan (τ'.M.matching.partnerOfWoman w) = τ.woman a := by
        rw [← ha, hbm, τ'.matched b, ← hbw]
      rw [τ'.M.matching.partnerOfMan_partnerOfWoman w] at hPartner
      exact hw ⟨a, hPartner.symm⟩
    simp only [dif_neg hm, hMan]
    exact τ'.M.matching.partnerOfMan_partnerOfWoman w

/-- 下方閉集合 `D` の先頭 `r` 個の回転を線形拡張順にパートナー配列へ適用する。 -/
private def ofDownsetLoop {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    ℕ → Vector smp.Woman n × Vector smp.Man n
  | 0 =>
      let M₀ := smp.galeShapley.matching
      (Vector.ofFn fun i : Fin n => M₀.partnerOfMan ⟨i⟩,
       Vector.ofFn fun i : Fin n => M₀.partnerOfWoman ⟨i⟩)
  | r + 1 =>
      let prev := ofDownsetLoop P D r
      if hr : r < P.size then
        let i : Fin P.size := ⟨r, hr⟩
        if D.mem[i] then
          (applyRotationToManVec P.rotations[i] prev.1,
           applyRotationToWomanVec P.rotations[i] prev.2)
        else
          prev
      else
        prev

/-- 下方閉集合 `D` の先頭 `r` 個に対応する理論層上の `LowerSet`。 -/
private noncomputable def prefixLowerSet {smp : SMP n} (P : RotationPoset smp)
    (D : P.Downset) (r : ℕ) : LowerSet (Rotation smp) where
  carrier := {ρ | ∃ i : Fin P.size, i.val < r ∧ D.mem[i] = true ∧ P.rotations[i].toRotation = ρ}
  lower' := by
    rintro ρ σ hσρ ⟨j, hjlt, hjMem, rfl⟩
    obtain ⟨i, rfl⟩ := P.bijective_toRotation.2 σ
    have hReach : P.reach[i][j] = true := (P.reach_iff_le i j).mpr hσρ
    have hi_le_j : i ≤ j := P.le_imp_index_le i j hReach
    exact ⟨i, lt_of_le_of_lt hi_le_j hjlt, D.lower ⟨i⟩ ⟨j⟩ hReach hjMem, rfl⟩

private theorem prefixLowerSet_zero {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    prefixLowerSet P D 0 = ⊥ := by
  ext ρ
  simp [prefixLowerSet]

private theorem prefixLowerSet_size {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    prefixLowerSet P D P.size = D.toLowerSet := by
  ext ρ
  constructor
  · rintro ⟨i, _, hiMem, rfl⟩; exact ⟨i, hiMem, rfl⟩
  · rintro ⟨i, hiMem, rfl⟩; exact ⟨i, i.isLt, hiMem, rfl⟩

private theorem ofDownsetLoop_spec {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    ∀ (r : ℕ) (_hr : r ≤ P.size),
      let M_r := StableMatching.ofRotationLowerSet (prefixLowerSet P D r)
      (∀ m : smp.Man, (ofDownsetLoop P D r).1[m.val] = M_r.matching.partnerOfMan m) ∧
      (∀ w : smp.Woman, (ofDownsetLoop P D r).2[w.val] = M_r.matching.partnerOfWoman w) := by
  intro r
  induction r with
  | zero =>
      intro _
      dsimp only
      have hBotEq : StableMatching.ofRotationLowerSet (prefixLowerSet P D 0) = smp.galeShapley := by
        rw [prefixLowerSet_zero, galeShapley_eq_bot smp]
        exact map_bot (stableMatchingOrderIsoLowerSet (smp := smp)).symm
      rw [hBotEq]
      constructor
      · intro m
        simp only [ofDownsetLoop, Fin.getElem_fin, Vector.getElem_ofFn]
      · intro w
        simp only [ofDownsetLoop, Fin.getElem_fin, Vector.getElem_ofFn]
  | succ r ih =>
      intro hr
      dsimp only
      have hrlt : r < P.size := by omega
      obtain ⟨ihMan, ihWoman⟩ := ih (by omega)
      let i : Fin P.size := ⟨r, hrlt⟩
      by_cases hiMem : D.mem[i] = true
      · have hNotIn : P.rotations[i].toRotation ∉ prefixLowerSet P D r := by
          rintro ⟨j, hjlt, _, hEq⟩
          have hji : j = i := P.bijective_toRotation.1 hEq
          have : j.val = r := congrArg Fin.val hji
          omega
        have hInsert : (prefixLowerSet P D (r + 1) : Set (Rotation smp)) =
            insert P.rotations[i].toRotation (prefixLowerSet P D r : Set (Rotation smp)) := by
          ext ρ
          constructor
          · rintro ⟨j, hjlt, hjMem, rfl⟩
            by_cases hEqr : j.val = r
            · have hji : j = i := Fin.ext hEqr
              subst hji
              exact Or.inl rfl
            · exact Or.inr ⟨j, by omega, hjMem, rfl⟩
          · rintro (rfl | ⟨j, hjlt, hjMem, rfl⟩)
            · exact ⟨i, Nat.lt_succ_self r, hiMem, rfl⟩
            · exact ⟨j, by omega, hjMem, rfl⟩
        obtain ⟨τ', hM', hElim', hRot'⟩ :=
          ExposedRotation.exists_of_lowerSet_insert
            (prefixLowerSet P D r) (prefixLowerSet P D (r + 1))
            P.rotations[i].toRotation hNotIn hInsert
        have hStepEq := applyRotation_eq_eliminate_of_toRotation_eq hRot'
          (fun m => by rw [ihMan m, ← hM'])
          (fun w => by rw [ihWoman w, ← hM'])
        have hLoopEq : ofDownsetLoop P D (r + 1) =
            (applyRotationToManVec P.rotations[i] (ofDownsetLoop P D r).1,
             applyRotationToWomanVec P.rotations[i] (ofDownsetLoop P D r).2) := by
          rw [ofDownsetLoop]
          dsimp only
          rw [dif_pos hrlt, if_pos hiMem]
        rw [hLoopEq, ← hElim']
        exact hStepEq
      · have hSameSet : prefixLowerSet P D (r + 1) = prefixLowerSet P D r := by
          ext ρ
          constructor
          · rintro ⟨j, hjlt, hjMem, rfl⟩
            have hNe : j.val ≠ r := by
              intro hEqr
              have hji : j = i := Fin.ext hEqr
              subst hji
              exact hiMem hjMem
            exact ⟨j, by omega, hjMem, rfl⟩
          · rintro ⟨j, hjlt, hjMem, rfl⟩
            exact ⟨j, by omega, hjMem, rfl⟩
        have hLoopEq : ofDownsetLoop P D (r + 1) = ofDownsetLoop P D r := by
          rw [ofDownsetLoop]
          dsimp only
          rw [dif_pos hrlt, if_neg hiMem]
        rw [hLoopEq, hSameSet]
        exact ⟨ihMan, ihWoman⟩

/-- 計算可能な下方閉集合から対応する安定マッチングを多項式時間（$O(n^2)$）で復元する。 -/
def ofDownset {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) : StableMatching smp :=
  let vecs := ofDownsetLoop P D P.size
  have hSpec :
      (∀ m : smp.Man, vecs.1[m.val] = (StableMatching.ofRotationLowerSet D.toLowerSet).matching.partnerOfMan m) ∧
      (∀ w : smp.Woman, vecs.2[w.val] = (StableMatching.ofRotationLowerSet D.toLowerSet).matching.partnerOfWoman w) := by
    have h := ofDownsetLoop_spec P D P.size le_rfl
    simpa only [prefixLowerSet_size] using h
  let M : Matching smp :=
    { equiv :=
        { toFun := fun m => vecs.1[m.val]
          invFun := fun w => vecs.2[w.val]
          left_inv := fun m => by
            dsimp only
            rw [hSpec.1 m, hSpec.2]
            exact (StableMatching.ofRotationLowerSet D.toLowerSet).matching.partnerOfWoman_partnerOfMan m
          right_inv := fun w => by
            dsimp only
            rw [hSpec.2 w, hSpec.1]
            exact (StableMatching.ofRotationLowerSet D.toLowerSet).matching.partnerOfMan_partnerOfWoman w } }
  have hEqM : M = (StableMatching.ofRotationLowerSet D.toLowerSet).matching := by
    ext m
    exact hSpec.1 m
  { matching := M
    isStable := hEqM ▸ (StableMatching.ofRotationLowerSet D.toLowerSet).isStable }

/-- `ofDownset` は理論層の `StableMatching.ofRotationLowerSet` と一致する。 -/
theorem ofDownset_eq_ofRotationLowerSet {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    P.ofDownset D = StableMatching.ofRotationLowerSet D.toLowerSet := by
  ext m
  change (ofDownsetLoop P D P.size).1[m.val] =
    (StableMatching.ofRotationLowerSet D.toLowerSet).matching.partnerOfMan m
  have h := (ofDownsetLoop_spec P D P.size le_rfl).1 m
  simpa only [prefixLowerSet_size] using h

/-- 安定マッチングを下方閉集合へ写して復元すると元に戻る。 -/
@[simp]
theorem ofDownset_toDownset {smp : SMP n} (P : RotationPoset smp) (M : StableMatching smp) :
    P.ofDownset (P.toDownset M) = M := by
  rw [ofDownset_eq_ofRotationLowerSet, toDownset_toLowerSet,
    StableMatching.ofRotationLowerSet_toRotationLowerSet]

/-- 下方閉集合から安定マッチングを復元して下方閉集合へ戻すと元に戻る。 -/
@[simp]
theorem toDownset_ofDownset {smp : SMP n} (P : RotationPoset smp) (D : P.Downset) :
    P.toDownset (P.ofDownset D) = D := by
  apply Downset.ext
  apply Vector.ext
  intro i hi
  let fi : Fin P.size := ⟨i, hi⟩
  have hLower : (P.toDownset (P.ofDownset D)).toLowerSet = D.toLowerSet := by
    rw [toDownset_toLowerSet, ofDownset_eq_ofRotationLowerSet,
      StableMatching.toRotationLowerSet_ofRotationLowerSet]
  have hIff : (P.toDownset (P.ofDownset D)).mem[fi] = true ↔ D.mem[fi] = true := by
    rw [← Downset.mem_toLowerSet_iff, ← Downset.mem_toLowerSet_iff, hLower]
  cases h1 : (P.toDownset (P.ofDownset D)).mem[fi] <;> cases h2 : D.mem[fi]
  · rfl
  · exact False.elim (by simpa [h1] using hIff.mpr h2)
  · exact False.elim (by simpa [h2] using hIff.mp h1)
  · rfl

/-- 計算可能な下方閉集合と安定マッチングの間の計算可能な順序同型。 -/
def downsetOrderIsoStableMatching {smp : SMP n} (P : RotationPoset smp) :
    P.Downset ≃o StableMatching smp where
  toFun := P.ofDownset
  invFun := P.toDownset
  left_inv := P.toDownset_ofDownset
  right_inv := P.ofDownset_toDownset
  map_rel_iff' := by
    intro D₁ D₂
    change P.ofDownset D₁ ≤ P.ofDownset D₂ ↔
      ∀ i : Fin P.size, D₁.mem[i] = true → D₂.mem[i] = true
    rw [ofDownset_eq_ofRotationLowerSet, ofDownset_eq_ofRotationLowerSet]
    rw [← (stableMatchingOrderIsoLowerSet (smp := smp)).le_iff_le]
    simp only [StableMatching.ofRotationLowerSet, OrderIso.apply_symm_apply]
    constructor
    · intro hSub i hi
      exact (Downset.mem_toLowerSet_iff D₂ i).mp (hSub ((Downset.mem_toLowerSet_iff D₁ i).mpr hi))
    · intro hLe ρ hρ
      obtain ⟨i, rfl⟩ := P.bijective_toRotation.2 ρ
      exact (Downset.mem_toLowerSet_iff D₂ i).mpr (hLe i ((Downset.mem_toLowerSet_iff D₁ i).mp hρ))

end RotationPoset
end Rotation
end SMP
end StableMatching
