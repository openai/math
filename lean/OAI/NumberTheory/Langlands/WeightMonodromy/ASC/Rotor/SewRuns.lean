module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Sew
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.RecipePalette
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.BraceCanopy
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.ForkClear

/-! Building a rotor by sewing. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

variable {R : Arith} [Ambient R] {S : Static} {G I : Type} [Finite I]
  (D : Recipe G I) {c : Climate S} {M : Mount S R}

theorem clear_pin (hM : M.Valid) {x : Fork M.r D.stock} (neutral : x.hot.bundle.Neutral)
    (c : Climate S) (s : ℝ) :
    x.core.Clear (M.trait ((D.palette c).k'.ge s)) := by
  change x.core.Clear (M.trait ((c.tag D.pin _).ge s))
  erw [Recipe.pin, Climate.tag_trans, Rack.ge_run]
  exact Fork.clear_rest hM neutral _

variable [LMS.CompletionTheory.{0}] [FormComplete R]
    {ι : Type} [Fintype ι] {p : ι → R.Place}

theorem Distinct.sew_runs (hM : M.Valid) (hc : c.Valid)
    {V : Reel R G} {away : Set (Place R)}
    (hp : Distinct p) (hv : ∀ v ∈ away, ∀ i, v.Coprime (p i))
    (z : ∀ i, Pin (p i) M.r D.stock) {C B τ : ℝ}
    (neutral : (sew z).hot.bundle.Neutral)
    (cold : ∀ s, (sew z).hot.bundle.Clear (M.trait ((c.thermal D.Hot (-D.theta)).ge s)))
    (fix : ∀ i, (p i).system.act (M.r.iso D.latch) (z i).double = (z i).double)
    (blows : Blows (D.palette c) (V.rate (sew z).core M.trait)
      (V.rate (sew z).full M.trait) C B τ) :
    Runs V away M (D.palette c) (sew z) C B τ where
  neutral := neutral
  same v h := hp.brace_canopy (hv v h) _ _
  keep := clear_pin D hM neutral c
  cold := Fork.clear_thermal hM neutral hc _ cold
  latch := hp.sew_latch z D.latch fix
  blows := blows

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
