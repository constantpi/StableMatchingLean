import StableMatching.Lattice.Finite

namespace StableMatching
namespace SMP
namespace GSState

/-- どの安定マッチングにおける相手からもまだ拒否されていないことを表す不変条件。 -/
def noStablePartnerRejected
    {smp : SMP n}
    (s : GSState smp) : Prop :=
  ∀ (M : StableMatching smp) (m : smp.Man),
    s.hasProposed m (M.matching.partnerOfMan m) →
    s.engaged (M.matching.partnerOfMan m) = some m

/-- 初期状態ではどの安定相手からも拒否されていない。 -/
theorem initial_noStablePartnerRejected
    {smp : SMP n} :
    (GSState.initial smp).noStablePartnerRejected := by
  intro M m hprop
  simp [GSState.initial, hasProposed] at hprop

/-- 提案ステップは `noStablePartnerRejected` を保存する。 -/
theorem proposeStep_preserves_noStablePartnerRejected
    {smp : SMP n}
    (s : GSState smp)
    (m : smp.Man)
    (hm : ¬ s.isEngaged m)
    (hnext : s.nextRank m < n)
    (hvalid : s.ValidEngagement)
    (hgt : s.nextRank_gt_engagedRank)
    (hnoRej : s.noStablePartnerRejected) :
    (proposeStep s m hnext).noStablePartnerRejected := by
  intro M m' hprop
  set w := s.proposedWoman m hnext with hw
  set w' := M.matching.partnerOfMan m' with hw'
  by_cases hw_eq : w' = w
  · by_cases hm_eq : m' = m
    · -- m が自分の安定相手 w = M(m) に提案する場合、必ず受け入れられる
      subst m'
      have haccept : receivesProposal w m (s.engaged w) := by
        by_contra hnot
        cases heng : s.engaged w with
        | none =>
          simp [receivesProposal, heng] at hnot
        | some m₂ =>
          simp [receivesProposal, heng] at hnot
          have hm₂_ne : m₂ ≠ m := by
            intro h_eq
            subst h_eq
            exact hm ⟨w, heng⟩
          have hm₂_pref : m₂ ≺[w] m := by
            rcases Woman.prefers_total w hm₂_ne with h | h
            · exact h
            · exact False.elim (hnot h)
          set w₂ := M.matching.partnerOfMan m₂ with hw₂
          have hw₂_ne : w₂ ≠ w := by
            intro h_eq
            have h1 : M.matching.partnerOfMan m₂ = M.matching.partnerOfMan m := by
              rw [← hw₂, h_eq, ← hw_eq, hw']
            exact hm₂_ne (M.matching.partnerOfMan_injective m₂ m h1)
          have hw_pref_m₂ : w ≺[m₂] w₂ := by
            rcases Man.prefers_total m₂ hw₂_ne with h | h
            · exfalso
              have hprop₂ : s.hasProposed m₂ w₂ := by
                unfold hasProposed
                have hgt₂ := hgt m₂ w heng
                unfold Man.Prefers at h
                omega
              have heng₂ : s.engaged w₂ = some m₂ := hnoRej M m₂ hprop₂
              exact hw₂_ne (hvalid w₂ w m₂ heng₂ heng)
            · exact h
          have hw_partner : M.matching.partnerOfWoman w = m := by
            rw [← hw_eq, hw']
            exact M.matching.partnerOfWoman_partnerOfMan m
          exact M.isStable m₂ w ⟨hw_pref_m₂, by simpa [hw_partner] using hm₂_pref⟩
      rw [hw_eq]
      simp [proposeStep, ← hw, haccept]
    · -- 別の男性 m' ≠ m の安定相手 w = M(m') に m が提案する場合、m は拒否される
      have hprop_prev : s.hasProposed m' w' := by
        simpa [hasProposed, proposeStep, hm_eq] using hprop
      have heng_prev : s.engaged w' = some m' := hnoRej M m' hprop_prev
      have hnot_accept : ¬ receivesProposal w m (s.engaged w) := by
        rw [← hw_eq, heng_prev]
        simp only [receivesProposal]
        intro hm_pref
        set w_m := M.matching.partnerOfMan m with hwm
        have hwm_ne : w_m ≠ w := by
          intro h_eq
          have h1 : M.matching.partnerOfMan m = M.matching.partnerOfMan m' := by
            rw [← hwm, h_eq, ← hw_eq, hw']
          exact hm_eq (M.matching.partnerOfMan_injective m m' h1).symm
        have hw_pref_m : w ≺[m] w_m := by
          rcases Man.prefers_total m hwm_ne with h | h
          · exfalso
            have hrank_w : (smp.manRank m w).val = (s.nextRank m).val := by
              rw [hw]
              simp [proposedWoman]
            have hprop_m : s.hasProposed m w_m := by
              unfold hasProposed
              unfold Man.Prefers at h
              omega
            have heng_m : s.engaged w_m = some m := hnoRej M m hprop_m
            exact hm ⟨w_m, heng_m⟩
          · exact h
        have hw_partner : M.matching.partnerOfWoman w = m' := by
          rw [← hw_eq, hw']
          exact M.matching.partnerOfWoman_partnerOfMan m'
        exact M.isStable m w ⟨hw_pref_m, by simpa [hw_partner, hw_eq] using hm_pref⟩
      rw [hw_eq]
      simp [proposeStep, ← hw, hnot_accept]
      rw [← hw_eq]
      exact heng_prev
  · -- w' ≠ w の場合は w' の婚約状況も提案履歴も変わらない
    have hprop_prev : s.hasProposed m' w' :=
      (proposeStep_hasProposed_of_ne s m hnext w' hw_eq m').mp hprop
    rw [proposeStep_engaged_of_ne s m hnext w' hw_eq]
    exact hnoRej M m' hprop_prev

/-- 1 ステップ関数 `Step` は `noStablePartnerRejected` を保存する。 -/
theorem Step_preserves_noStablePartnerRejected
    {smp : SMP n}
    (vs : ValidGSState smp)
    (hnoRej : vs.state.noStablePartnerRejected) :
    (Step vs).state.noStablePartnerRejected := by
  unfold Step
  dsimp only
  split
  · exact hnoRej
  · rename_i m hfind
    have hspec := vs.state.findProposingMan_spec m hfind
    exact proposeStep_preserves_noStablePartnerRejected
      vs.state m hspec.1 hspec.2 vs.validEngagement vs.nextRank_gt_engagedRank hnoRej

/-- `GSiteration` は `noStablePartnerRejected` を保存する。 -/
theorem GSiteration_preserves_noStablePartnerRejected
    {smp : SMP n}
    (vs : ValidGSState smp)
    (k : ℕ)
    (hnoRej : vs.state.noStablePartnerRejected) :
    (GSiteration vs k).state.noStablePartnerRejected := by
  induction k with
  | zero => exact hnoRej
  | succ k ih => exact Step_preserves_noStablePartnerRejected (GSiteration vs k) ih

/-- `GSloop` の任意の反復回数において `noStablePartnerRejected` が成り立つ。 -/
theorem GSloop_noStablePartnerRejected
    {smp : SMP n}
    (k : ℕ) :
    (GSloop (smp := smp) k).state.noStablePartnerRejected :=
  GSiteration_preserves_noStablePartnerRejected _ k initial_noStablePartnerRejected

/-- 提案男性がいない状態で `noStablePartnerRejected` が成り立つなら出力は男性最適である。 -/
theorem menOptimal_of_noProposingMan
    {smp : SMP n}
    (s : ValidGSState smp)
    (hno : noProposingMan s)
    (hnoRej : s.state.noStablePartnerRejected)
    (M : StableMatching smp)
    (m : smp.Man) :
    (matching_of_noProposingMan s hno).partnerOfMan m ≼[m] M.matching.partnerOfMan m := by
  by_contra hnot
  have hpref : M.matching.partnerOfMan m ≺[m] (matching_of_noProposingMan s hno).partnerOfMan m :=
    (Man.prefers_iff_not_prefersOrEqual m _ _).mpr hnot
  set wG := (matching_of_noProposingMan s hno).partnerOfMan m with hwG
  set wM := M.matching.partnerOfMan m with hwM
  have hengG : s.state.engaged wG = some m :=
    engaged_of_matched_partner_of_man s hno m wG rfl
  have hgt := s.nextRank_gt_engagedRank m wG hengG
  have hprop : s.state.hasProposed m wM := by
    unfold hasProposed
    unfold Man.Prefers at hpref
    omega
  have hengM : s.state.engaged wM = some m := hnoRej M m hprop
  have hw_eq : wM = wG := s.validEngagement wM wG m hengM hengG
  rw [hw_eq] at hpref
  exact Man.prefers_irrefl m wG hpref

end GSState

/-- 男性提案型 Gale–Shapley の出力は任意の安定マッチング以下（男性最適）である。 -/
theorem galeShapley_le
    (smp : SMP n)
    (M : StableMatching smp) :
    smp.galeShapley ≤ M := by
  intro m
  exact GSState.menOptimal_of_noProposingMan
    (GSState.GSloop (smp := smp) (n * n + 1))
    GSState.GSloop_terminates_at_n2_plus_1
    (GSState.GSloop_noStablePartnerRejected (n * n + 1))
    M m

/-- 男性提案型 Gale–Shapley の出力は安定マッチング束の最小元 `⊥` に一致する。 -/
theorem galeShapley_eq_bot
    (smp : SMP n) :
    smp.galeShapley = ⊥ :=
  le_antisymm (galeShapley_le smp ⊥) bot_le

/-- 女性提案型の Gale–Shapley アルゴリズムで女性最適な安定マッチングを求める。 -/
def womanOptimal (smp : SMP n) : StableMatching smp :=
  (smp.swap.galeShapley).swap

/-- 任意の安定マッチングは女性最適マッチング以下である。 -/
theorem le_womanOptimal
    (smp : SMP n)
    (M : StableMatching smp) :
    M ≤ smp.womanOptimal := by
  rw [Lattice.le_iff_women_reverse]
  intro w
  have h := galeShapley_le smp.swap M.swap (smp.swapMan w)
  exact h

/-- 女性最適マッチングは安定マッチング束の最大元 `⊤` に一致する。 -/
theorem womanOptimal_eq_top
    (smp : SMP n) :
    smp.womanOptimal = ⊤ :=
  le_antisymm le_top (le_womanOptimal smp ⊤)

end SMP
end StableMatching
