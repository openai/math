module

public import OAI.NumberTheory.Langlands.GM.Portrait
import OAI.NumberTheory.Langlands.GM.ScaleWD

/-!
# Scaling within the connected orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM

open LocalWD

theorem Portrait.scale
    [PeriodRings] [LocalWDData] {p : ℕ} [Fact p.Prime]
    {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {n : Type} [Fintype n] [DecidableEq n]
    {J : Subgroup (Gl n (QpBar p))}
    {v : Convention K p} {B : Subfield (QpBar p)} {q : AbsGal K →* J}
    (P : Portrait v B q) (u : QpBar p) (hu : u ≠ 0) :
    ∃ a ∈ idComp (QpBar p) J, (∀ w, Commute a (P.r w).val) ∧
      a.val * P.N * (a⁻¹).val = u • P.N :=
  scaleWD P.works.closed _ (P.c.tautBasis (P.frame (taut_algebraic J))) P.r
    (P.c.taut_weil P.works _) u hu

end OAI.NumberTheory.Langlands.GM
