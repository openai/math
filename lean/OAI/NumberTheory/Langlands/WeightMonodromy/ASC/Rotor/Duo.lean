module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Lining

/-! Two-place sensor pins. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith} [Ambient R] [LMS.CompletionTheory.{0}] [FormComplete R]
  {K : GField} {S : Static} {M : Mount S R}
  (h : M.Valid) (C : Climate S)
  {p : Bool → R.Place} (l : ∀ i, Halo (p i))
  {I : Type} [Finite I] (r : Recipe K.G I)

/-- Primary and auxiliary references. After installing them, Hot is
neutral with cold score clear. The latch is preserved by both.
Their bell fees are quiet and cold respectively. -/
structure Duo (z : ∀ i, Pin (p i) M.r r.stock) (τ : ℝ) : Prop where
  neutral : (sew z).hot.bundle.Neutral
  clear (s : ℝ) : (sew z).hot.bundle.Clear (M.trait ((C.thermal r.Hot (-r.theta)).ge s))
  latch (i) : (p i).system.act (M.r.iso r.latch) (z i).double = (z i).double
  quiet (d : Drum R K) : d.Quiet h r C (d.bell (l false) (z false).hot)
  cold (d : Drum R K) : d.KeepsCold h C (-(τ * r.theta)) (d.bell (l true) (z true).hot)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
