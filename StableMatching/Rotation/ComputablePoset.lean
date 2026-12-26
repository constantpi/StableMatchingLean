import StableMatching.Rotation.RotationGraph

namespace StableMatching
namespace SMP
namespace Rotation

/-- `m` 未満の中間頂点のみを経由して `i` から `j` へ到達可能であることを表す補助述語。 -/
private inductive BoundedPath {k : ℕ} (R : Fin k → Fin k → Prop) : ℕ → Fin k → Fin k → Prop where
  | refl (m : ℕ) (i : Fin k) : BoundedPath R m i i
  | step (m : ℕ) {i j : Fin k} (h : R i j) : BoundedPath R m i j
  | trans {m : ℕ} {i mid j : Fin k} (hmid : mid.val < m)
      (h₁ : BoundedPath R m i mid) (h₂ : BoundedPath R m mid j) : BoundedPath R m i j

private theorem BoundedPath.mono {k : ℕ} {R : Fin k → Fin k → Prop}
    {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) {i j : Fin k} (h : BoundedPath R m₁ i j) :
    BoundedPath R m₂ i j := by
  induction h with
  | refl i => exact BoundedPath.refl m₂ i
  | step h => exact BoundedPath.step m₂ h
  | trans hmid _ _ ih₁ ih₂ => exact BoundedPath.trans (lt_of_lt_of_le hmid hle) ih₁ ih₂

private theorem boundedPath_zero_iff {k : ℕ} {R : Fin k → Fin k → Prop} (i j : Fin k) :
    BoundedPath R 0 i j ↔ i = j ∨ R i j := by
  constructor
  · intro h
    cases h with
    | refl _ => exact Or.inl rfl
    | step h => exact Or.inr h
    | trans hmid _ _ => omega
  · rintro (rfl | h)
    · exact BoundedPath.refl 0 i
    · exact BoundedPath.step 0 h

private theorem boundedPath_succ_iff {k : ℕ} {R : Fin k → Fin k → Prop}
    (m : ℕ) (i j : Fin k) :
    BoundedPath R (m + 1) i j ↔
      BoundedPath R m i j ∨
        ∃ hm : m < k, BoundedPath R m i ⟨m, hm⟩ ∧ BoundedPath R m ⟨m, hm⟩ j := by
  constructor
  · intro h
    induction h with
    | refl x => exact Or.inl (BoundedPath.refl m x)
    | step h => exact Or.inl (BoundedPath.step m h)
    | @trans a mid b hmid _ _ ih₁ ih₂ =>
        by_cases hlt : mid.val < m
        · rcases ih₁ with p₁ | ⟨hm, q₁, q₂⟩
          · rcases ih₂ with p₂ | ⟨hm, r₁, r₂⟩
            · exact Or.inl (BoundedPath.trans hlt p₁ p₂)
            · exact Or.inr ⟨hm, BoundedPath.trans hlt p₁ r₁, r₂⟩
          · rcases ih₂ with p₂ | ⟨_, _, r₂⟩
            · exact Or.inr ⟨hm, q₁, BoundedPath.trans hlt q₂ p₂⟩
            · exact Or.inr ⟨hm, q₁, r₂⟩
        · have hm_eq : mid.val = m := by omega
          have hm : m < k := hm_eq ▸ mid.isLt
          have hmid_eq : mid = ⟨m, hm⟩ := Fin.ext hm_eq
          subst hmid_eq
          have hLeft : BoundedPath R m a ⟨m, hm⟩ := by
            rcases ih₁ with p₁ | ⟨_, q₁, _⟩
            · exact p₁
            · exact q₁
          have hRight : BoundedPath R m ⟨m, hm⟩ b := by
            rcases ih₂ with p₂ | ⟨_, _, r₂⟩
            · exact p₂
            · exact r₂
          exact Or.inr ⟨hm, hLeft, hRight⟩
  · rintro (h | ⟨hm, h₁, h₂⟩)
    · exact h.mono (Nat.le_succ m)
    · exact BoundedPath.trans (Nat.lt_succ_self m)
        (h₁.mono (Nat.le_succ m)) (h₂.mono (Nat.le_succ m))

private theorem boundedPath_full_iff {k : ℕ} {R : Fin k → Fin k → Prop} (i j : Fin k) :
    BoundedPath R k i j ↔ Relation.ReflTransGen R i j := by
  constructor
  · intro h
    induction h with
    | refl _ => exact Relation.ReflTransGen.refl
    | step h => exact Relation.ReflTransGen.single h
    | trans _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact BoundedPath.refl k i
    | @tail b c _ hbc ih =>
        exact BoundedPath.trans b.isLt ih (BoundedPath.step k hbc)

/-- Floyd–Warshall 法の 1 ステップ（中間頂点 `mid` を経由する経路を追加）。 -/
def warshallStep {k : ℕ} (table : Vector (Vector Bool k) k) (mid : Fin k) :
    Vector (Vector Bool k) k :=
  Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      table[i][j] || (table[i][mid] && table[mid][j])

/-- Floyd–Warshall 法を `m` ステップ進めた到達可能性テーブル。 -/
def warshallLoop (k : ℕ) (edge : Fin k → Fin k → Bool) : ℕ → Vector (Vector Bool k) k
  | 0 => Vector.ofFn fun i => Vector.ofFn fun j => decide (i = j) || edge i j
  | m + 1 =>
      let prev := warshallLoop k edge m
      if hm : m < k then
        warshallStep prev ⟨m, hm⟩
      else
        prev

/-- 有向グラフ `edge` の反射推移閉包を Floyd–Warshall 法で前計算する（$O(k^3)$）。 -/
def warshallClosure (k : ℕ) (edge : Fin k → Fin k → Bool) : Vector (Vector Bool k) k :=
  warshallLoop k edge k

private theorem warshallLoop_iff_boundedPath (k : ℕ) (edge : Fin k → Fin k → Bool) :
    ∀ (m : ℕ) (i j : Fin k),
      (warshallLoop k edge m)[i][j] = true ↔
        BoundedPath (fun a b => edge a b = true) m i j := by
  intro m
  induction m with
  | zero =>
      intro i j
      simp [warshallLoop, boundedPath_zero_iff]
  | succ m ih =>
      intro i j
      rw [boundedPath_succ_iff]
      by_cases hm : m < k
      · simp [warshallLoop, hm, warshallStep]
        exact or_congr (ih i j) (and_congr (ih i ⟨m, hm⟩) (ih ⟨m, hm⟩ j))
      · simp only [warshallLoop, dif_neg hm, ih]
        constructor
        · intro h
          exact Or.inl h
        · rintro (h | ⟨hm', _, _⟩)
          · exact h
          · exact False.elim (hm hm')

/-- `warshallClosure` は `edge` の反射推移閉包と一致する。 -/
theorem warshallClosure_iff_reflTransGen (k : ℕ) (edge : Fin k → Fin k → Bool)
    (i j : Fin k) :
    (warshallClosure k edge)[i][j] = true ↔
      Relation.ReflTransGen (fun a b => edge a b = true) i j := by
  rw [warshallClosure, warshallLoop_iff_boundedPath, boundedPath_full_iff]

/-- 計算可能な回転の半順序構造（トポロジカル順の回転配列と前計算済みの到達可能性表）。 -/
structure RotationPoset (smp : SMP n) where
  /-- 回転の総数。 -/
  size : ℕ
  /-- 線形拡張順に並んだ全露出回転。 -/
  rotations : Vector (ExposedRotation smp) size
  /-- 前計算済みの到達可能性表（`reach[i][j] = true ↔ i ≤ j`）。 -/
  reach : Vector (Vector Bool size) size
  /-- `rotations` の各要素が `Rotation smp` 全体と全単射に対応する。 -/
  bijective_toRotation : Function.Bijective (fun i : Fin size => rotations[i].toRotation)
  /-- 到達可能性表が `Rotation smp` の半順序と一致する。 -/
  reach_iff_le : ∀ i j : Fin size,
    reach[i][j] = true ↔ rotations[i].toRotation ≤ rotations[j].toRotation
  /-- 添字順が半順序の線形拡張になっている。 -/
  le_imp_index_le : ∀ i j : Fin size,
    reach[i][j] = true → i ≤ j

namespace RotationPoset

/-- `RotationPoset` の要素（`Fin P.size` の軽量ラッパー）。 -/
structure Elem {smp : SMP n} (P : RotationPoset smp) where
  /-- トポロジカル順の添字。 -/
  idx : Fin P.size
deriving DecidableEq, Fintype

/-- 要素に対応する具体的な露出回転を O(1) で取得する。 -/
def Elem.exposed {smp : SMP n} {P : RotationPoset smp} (e : P.Elem) : ExposedRotation smp :=
  P.rotations[e.idx]

/-- 要素に対応する理論層上の回転 `Rotation smp`。 -/
noncomputable def Elem.toRotation {smp : SMP n} {P : RotationPoset smp} (e : P.Elem) :
    Rotation smp :=
  e.exposed.toRotation

/-- `RotationPoset.Elem` 上の半順序（到達可能性表による O(1) 比較）。 -/
instance {smp : SMP n} (P : RotationPoset smp) : PartialOrder P.Elem where
  le a b := P.reach[a.idx][b.idx] = true
  le_refl a := (P.reach_iff_le a.idx a.idx).mpr le_rfl
  le_trans a b c hab hbc :=
    (P.reach_iff_le a.idx c.idx).mpr
      (((P.reach_iff_le a.idx b.idx).mp hab).trans ((P.reach_iff_le b.idx c.idx).mp hbc))
  le_antisymm a b hab hba := by
    have hEq := le_antisymm ((P.reach_iff_le a.idx b.idx).mp hab) ((P.reach_iff_le b.idx a.idx).mp hba)
    cases a; cases b
    congr 1
    exact P.bijective_toRotation.1 hEq

/-- `RotationPoset.Elem` 上の `≤` の O(1) 決定可能性。 -/
instance {smp : SMP n} (P : RotationPoset smp) : DecidableLE P.Elem :=
  fun a b => show Decidable (P.reach[a.idx][b.idx] = true) by infer_instance

/-- `RotationPoset.Elem` 上の `<` の O(1) 決定可能性。 -/
instance {smp : SMP n} (P : RotationPoset smp) : DecidableLT P.Elem :=
  fun a b =>
    decidable_of_iff (a ≤ b ∧ a ≠ b) lt_iff_le_and_ne.symm

/-- `RotationPoset.Elem` の半順序は添字順（線形拡張順）と整合する。 -/
theorem Elem.le_imp_idx_le {smp : SMP n} {P : RotationPoset smp}
    {a b : P.Elem} (h : a ≤ b) :
    a.idx ≤ b.idx :=
  P.le_imp_index_le a.idx b.idx h

/-- 計算可能な `RotationPoset` と既存の理論層 `Rotation smp` の間の順序同型。 -/
noncomputable def orderIsoRotation {smp : SMP n} (P : RotationPoset smp) :
    P.Elem ≃o Rotation smp where
  toEquiv :=
    { toFun := Elem.toRotation
      invFun := fun ρ => ⟨(Equiv.ofBijective _ P.bijective_toRotation).symm ρ⟩
      left_inv := fun ⟨i⟩ => by
        dsimp only
        congr 1
        exact (Equiv.ofBijective _ P.bijective_toRotation).symm_apply_apply i
      right_inv := fun ρ =>
        (Equiv.ofBijective _ P.bijective_toRotation).apply_symm_apply ρ }
  map_rel_iff' := by
    intro a b
    exact (P.reach_iff_le a.idx b.idx).symm

end RotationPoset

end Rotation

/-- 安定結婚問題 `smp` の計算可能な回転 poset を多項式時間で構築する。 -/
def rotationPoset (smp : SMP n) : Rotation.RotationPoset smp :=
  let L := Rotation.allExposedRotations smp
  let rotations : Vector (Rotation.ExposedRotation smp) L.length := ⟨L.toArray, L.size_toArray⟩
  let edge : Fin L.length → Fin L.length → Bool :=
    fun i j => decide (Rotation.RotationGraphEdge rotations[i] rotations[j])
  let reach := Rotation.warshallClosure L.length edge
  have hRotEq : ∀ i : Fin L.length, rotations[i] = L[i] := fun _ => rfl
  have hReachIff : ∀ i j : Fin L.length,
      reach[i][j] = true ↔ rotations[i].toRotation ≤ rotations[j].toRotation := by
    intro i j
    rw [Rotation.warshallClosure_iff_reflTransGen]
    have hEdgeIff : (fun a b : Fin L.length => edge a b = true) =
        (fun a b : Fin L.length => Rotation.RotationGraphEdge L[a] L[b]) := by
      funext a b
      simp [edge, hRotEq]
    rw [hEdgeIff]
    exact Rotation.reflTransGen_rotationGraphEdge_iff_le smp i j
  { size := L.length
    rotations := rotations
    reach := reach
    bijective_toRotation := Rotation.allExposedRotations_bijective smp
    reach_iff_le := hReachIff
    le_imp_index_le := fun i j h =>
      Rotation.allExposedRotations_le_imp_index_le smp ((hReachIff i j).mp h) }

end SMP
end StableMatching
