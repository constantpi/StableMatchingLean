import StableMatching.Lattice.Operations


namespace StableMatching
namespace SMP
namespace Lattice

/-- 男性側から見た安定マッチングの比較関係。 -/
def MenAtLeastAsGood
    {smp : SMP n}
    (S₁ S₂ : StableMatching smp) : Prop :=
  ∀ m : smp.Man, S₁.matching.partnerOfMan m ≼[m] S₂.matching.partnerOfMan m

instance : LE (StableMatching smp) where
  le := MenAtLeastAsGood

/-- le_reflの証明 -/
theorem le_refl_smp
    {smp : SMP n}
    (S : StableMatching smp) :
    S ≤ S := by
  intro m
  simp

/-- le_transの証明 -/
theorem le_trans_smp
    {smp : SMP n}
    (S₁ S₂ S₃ : StableMatching smp)
    (h₁₂ : S₁ ≤ S₂)
    (h₂₃ : S₂ ≤ S₃) :
    S₁ ≤ S₃ := by
  intro m
  have h₁₂m := h₁₂ m
  have h₂₃m := h₂₃ m
  exact Man.prefersOrEqual_trans m h₁₂m h₂₃m

/-- le_antisymmの証明 -/
theorem le_antisymm_smp
    {smp : SMP n}
    (S₁ S₂ : StableMatching smp)
    (h₁₂ : S₁ ≤ S₂)
    (h₂₁ : S₂ ≤ S₁) :
    S₁ = S₂ := by
  let ⟨M₁, h₁⟩ := S₁
  let ⟨M₂, h₂⟩ := S₂
  have hM : M₁ = M₂ := by
    ext m
    have h₁m := h₁₂ m
    have h₂m := h₂₁ m
    simp_all
    exact Man.prefersOrEqual_antisymm m h₁m h₂m
  simp [hM]

/-- SMPに半順序関係を定義-/
instance : PartialOrder (StableMatching smp) where
  le := MenAtLeastAsGood
  le_refl := le_refl_smp
  le_trans := le_trans_smp
  le_antisymm := le_antisymm_smp

/-- 男性側から見た安定マッチング比較関係の判定。 -/
instance menAtLeastAsGoodDecidable
    {smp : SMP n}
    (S₁ S₂ : StableMatching smp) :
    Decidable (MenAtLeastAsGood S₁ S₂) := by
  unfold MenAtLeastAsGood
  infer_instance

/-- 安定マッチングの半順序 `≤` の判定。 -/
instance stableMatchingDecidableLE
    {smp : SMP n} :
    DecidableLE (StableMatching smp) :=
  menAtLeastAsGoodDecidable

/-- 安定マッチングの厳密順序 `<` の判定。 -/
instance stableMatchingDecidableLT
    {smp : SMP n} :
    DecidableLT (StableMatching smp) :=
  fun S₁ S₂ =>
    decidable_of_iff (S₁ ≤ S₂ ∧ ¬ S₂ ≤ S₁) lt_iff_le_not_ge.symm

theorem le_iff_women_reverse
    (M₁ M₂ : StableMatching smp) :
    M₁ ≤ M₂ ↔
      ∀ w,
        M₂.matching.partnerOfWoman w ≼[w]
        M₁.matching.partnerOfWoman w := by
  constructor
  case mp =>
    intro h w
    by_contra h'
    have better1 : M₁.matching.partnerOfWoman w ≺[w] M₂.matching.partnerOfWoman w := by
      rw [← Woman.prefers_iff_not_prefersOrEqual] at h'
      exact h'
    set m := M₁.matching.partnerOfWoman w with hm
    have hw : M₁.matching.partnerOfMan m = w := by simp [hm]
    have better2 : w ≼[m] M₂.matching.partnerOfMan m := by
      rw [← hw]
      exact h m
    have better3 : w ≺[m] M₂.matching.partnerOfMan m := by
      by_contra h''
      rw [← Man.prefersOrEqual_iff_not_prefers] at h''
      have : M₂.matching.partnerOfMan m = w := Man.prefersOrEqual_antisymm m h'' better2
      have : M₂.matching.partnerOfWoman w = m := by simp [←this]
      simp [this] at better1
    --better1とbetter3から安定性に反することを導く
    have h_stable := M₂.isStable
    exact h_stable m w ⟨better3, better1⟩
  case mpr =>
    intro h m
    by_contra h'
    have better1 : M₂.matching.partnerOfMan m ≺[m] M₁.matching.partnerOfMan m := by
      rw [← Man.prefers_iff_not_prefersOrEqual] at h'
      exact h'
    set w := M₂.matching.partnerOfMan m with hw
    have hw' : M₂.matching.partnerOfWoman w = m := by simp [hw]
    have better2 : m ≼[w] M₁.matching.partnerOfWoman w := by
      rw [← hw']
      exact h w
    have better3 : m ≺[w] M₁.matching.partnerOfWoman w := by
      by_contra h''
      rw [← Woman.prefersOrEqual_iff_not_prefers] at h''
      have : M₁.matching.partnerOfWoman w = m := Woman.prefersOrEqual_antisymm w h'' better2
      have : M₁.matching.partnerOfMan m = w := by simp [←this]
      simp [this] at better1
    --better1とbetter3から安定性に反することを導く
    have h_stable := M₁.isStable
    exact h_stable m w ⟨better1, better3⟩

/-- M_1 < M_2 であるための必要十分条件 -/
theorem lt_iff_le_and_not_eq_man
    (M₁ M₂ : StableMatching smp) :
    M₁ < M₂ ↔
      M₁ ≤ M₂ ∧ ∃m, M₁.matching.partnerOfMan m ≺[m] M₂.matching.partnerOfMan m := by
  constructor
  case mp =>
    intro h
    constructor
    case left =>
      exact h.le
    case right =>
      have h_ne :∃ m, M₁.matching.partnerOfMan m ≠ M₂.matching.partnerOfMan m := by
        by_contra h'
        push Not at h'
        have h_eq : M₁ = M₂ := by
          ext m
          exact h' m
        exact h.ne h_eq
      obtain ⟨m, h_m⟩ := h_ne
      exists m
      have h_m' : M₁.matching.partnerOfMan m ≼[m] M₂.matching.partnerOfMan m := h.le m
      apply (Man.prefers_iff_not_prefersOrEqual m (M₁.matching.partnerOfMan m) (M₂.matching.partnerOfMan m)).mpr
      intro h_not
      have h_eq : M₁.matching.partnerOfMan m = M₂.matching.partnerOfMan m := Man.prefersOrEqual_antisymm m h_m' h_not
      contradiction
  case mpr =>
    intro h
    have h_ne : M₁ ≠ M₂ := by
      by_contra h_eq
      obtain ⟨m, h_m⟩ := h.right
      have h_eq' : M₁.matching.partnerOfMan m = M₂.matching.partnerOfMan m := by rw [h_eq]
      simp [h_eq'] at h_m
    exact lt_of_le_of_ne h.1 h_ne

end Lattice
end SMP
end StableMatching
