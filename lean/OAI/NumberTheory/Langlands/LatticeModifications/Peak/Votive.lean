module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Settles
public import OAI.NumberTheory.Langlands.Probe.PricingAPI

/-!
# Votive reading: numerical inlet to the peak price proof

At positive apertures tending to zero, a staged pencil through each
peak gives an assay of the bare input. Its scaled fare should tend
to the input fare on raw objects. This *numeric* condition is
designed for the tiny lift application: ordinary passive flares
see the input up to a cone loss.

No growth bound hypothesis: this criterion already gives boundary
growth on a real interval near zero. With mass recovery on boxes
it should even pay for passing to the zoom.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open DG Supply Lab PIT Wall _root_.CategoryTheory Filter Topology


variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {o : v.Bids} {M : Metal} [Probe.PricingAPI]

/-- Label to read for the tiny X-axis. -/
def Arena.tick (v : Arena S B) (x y : Pod S B)
    (sat L a w : ℚ) : v.m.Q.ι → ℚ :=
  v.m.tag ((x.F.extendTo v.F ((w+L*a) • x.H)
      + y.F.extendTo v.F ((L*a - sat) • y.H), a), 0)

/-- A fare prescription on a raw stable input (e.g., raw complexes
of seeds). `Realizes` can be witnessed separately at each z. -/
abbrev Hear (C : DGCat.{0}) := ℂ → C.Obj → Fare

variable {C : DGCat.{0}} [Stable C]

/-- At every price of positive height, there is an enhanced evaluation
realizing all raw fares and carrying the sequence to an SRC sequence with
limiting fare `inp`. -/
def Realizes (f : Hear C) (Z : Diag seq C) (inp : ℂ → Fare) :=
  ∀ z : ℂ, 0 < z.im → ∃ (A : Metal) (i : Enh C A.C),
    A.price.Complete ∧ (∀ X, A.price.fare (i.ob X) = f z X) ∧
    ∃ Y, ∃ u : i.comp Z ⟶ Y,
      A.price.SRC u ∧ A.price.fare (Y.ob 0) = inp z

/-- Tiny numerical criterion. The bound L and pencil dimension
d need not be fixed in advance here. Pencils outside a neighborhood
can be arbitrary dials. -/
def Votive (q : Award x y) (sat : ℚ) (f : Hear C)
    (c : M.price.Complete)
    (Γ : Enh C ((v.test o).Rep M.C)) :=
  ∃ L : ℚ, ∃ d : Unit → ℕ, ∃ t : ℚ → Diag (Probe.shape ℚ d) (v.test o).T,
    (∀ᶠ a in 𝓝[>] (0:ℚ), ∀ w, ∃ p,
      (v.test o).rank p = 1 ∧
      (v.test o).label p = v.tick x y sat L a (w ()) ∧
      Nonempty ((t a).ob (Probe.corner d w) ≅ (v.test o).gen.obj p)) ∧
    ∀ z : ℂ, 0 < z.im → ∀ X,
      Tendsto
        (fun a : ℚ => (q.amount * (a:ℝ)^q.K.d)⁻¹ •
          (Probe.price d ⟨M.price,c⟩ (fun _ => z)).fare ((Γ.ob X).comp (t a)))
        (𝓝[>] (0:ℚ)) (𝓝 (f z X))

variable {p : Duo x y v}

/-- Target of the price proof: all readings in this scene with this
award (including this numerical normalization) which meet the tiny
criterion settle. -/
def Guaranteed (h : p.Links o) (q : Award x y) :=
  ∀ sat : ℚ, Duo.Askable h sat →
  ∀ (M : Metal) (c : M.price.Complete) (C : DGCat.{0}) (_ : Stable C)
    (Γ : Enh C ((v.test o).Rep M.C)) (fare : Hear C),
    Votive q sat fare c Γ →
    ∀ Z inp, Realizes fare Z inp →
      Settles h q sat M inp (Γ.comp Z)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
