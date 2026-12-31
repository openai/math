module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Short
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Light
public import OAI.NumberTheory.Langlands.AF.Scales

/-! Amber embeds isometrically in the short category. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse

variable [Serre.Available.{0}] {I : Type} {U : UFrame I} {p : I → PIT.Film}
    (d : Dial (haze U p))

/-- Embedding of the period layer category. -/
def moon : AF (amber U p).C d.D :=
  d.stock.lift (light U p) fun X =>
    ⟨(amberPath p).finite_beam U X,
      1, by simpa [Out] using (amberPath p).depth_beam U X⟩

lemma moon_scales : (moon d).Scales 1 := by
  rw [AF.scales_one_iff]
  constructor
  · exact AF.Exact.of_seq (H := d.ι) (light_sat U p).exact d.stock.incl_faithful
  · intro X
    rw [Dial.len_eq]
    change (fee _ (light U p X)).toReal = _
    rw [fee_killed, ν_light, ENNReal.toReal_ofReal ((len _).nonneg X)]
    exact (amberPath p).depth_beam U X

lemma moon_sub {X} (S : Sb X) :
    d.ι.sub ((moon d).sub S) = (light U p).sub S :=
  ((moon_scales d).exact.seq_sub d.ι S).symm

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
