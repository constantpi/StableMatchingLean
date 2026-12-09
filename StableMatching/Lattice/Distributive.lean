import StableMatching.Lattice.Lattice

namespace StableMatching
namespace SMP
namespace Lattice

theorem inf_sup_distrib
    {smp : SMP n}
    (M₁ M₂ M₃ : StableMatching smp) :
    M₁ ⊓ (M₂ ⊔ M₃) = (M₁ ⊓ M₂) ⊔ (M₁ ⊓ M₃) := by
  apply StableMatching.ext_partnerOfMan
  intro m
  apply manRank_injective m
  have hInf (P Q : StableMatching smp) :
      manRank m ((P ⊓ Q).matching.partnerOfMan m) =
        min (manRank m (P.matching.partnerOfMan m)) (manRank m (Q.matching.partnerOfMan m)) := by
    rw [inf_partnerOfMan, menBetterPartner, apply_ite (manRank m)]
    simp only [Man.Prefers, min_def', ← not_le, ite_not]
  have hSup (P Q : StableMatching smp) :
      manRank m ((P ⊔ Q).matching.partnerOfMan m) =
        max (manRank m (P.matching.partnerOfMan m)) (manRank m (Q.matching.partnerOfMan m)) := by
    rw [sup_partnerOfMan, menWorsePartner, apply_ite (manRank m)]
    simp only [Man.Prefers, max_def', ← not_le, ite_not]
  simp only [hInf, hSup, min_max_distrib_left]

theorem sup_inf_distrib
    {smp : SMP n}
    (M₁ M₂ M₃ : StableMatching smp) :
    M₁ ⊔ (M₂ ⊓ M₃) = (M₁ ⊔ M₂) ⊓ (M₁ ⊔ M₃) := by
  let _ : DistribLattice (StableMatching smp) :=
    DistribLattice.ofInfSupLe (fun P Q R => (inf_sup_distrib P Q R).le)
  exact sup_inf_left M₁ M₂ M₃

instance stableMatchingDistribLattice :
    DistribLattice (StableMatching smp) :=
  DistribLattice.ofInfSupLe (fun M₁ M₂ M₃ => (inf_sup_distrib M₁ M₂ M₃).le)


end Lattice
end SMP
end StableMatching
