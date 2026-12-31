module

public import OAI.NumberTheory.Langlands.AR.Stationary
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Diagram

/-!
# Kits (linear packets)

AR input for assembling a restriction diagram. Essentially a local diagram
at each of the finitely many places, sitting over the same arithmetic rows.
The capacity estimate uses one generic marker for all the local tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac

variable {V A G I : Type} {n : I → ℝ}

/-- Jets and their maps into existing slabs. -/
structure Jets {C : Ac} (slab : (A → ℝ) → Win C) (G : Type) where
  jet (r w : ℝ) (J : Band G) : Win C
  send (r w : ℝ) (J : Band G) (s u : ℝ) (K : Band G) : Mor (jet r w J) (jet s u K)
  emit (r w : ℝ) (J : Band G) (x : A → ℝ) : Mor (jet r w J) (slab x)

/-- Packet data. -/
structure Kit (R : AR n) (e : V → I) (A G : Type) where
  row : (A → ℝ) → R.C
  shrink (x y : A → ℝ) : Mor (row x) (row y)
  jets (v : V) : Jets (fun x => R.win (e v) (row x)) G
  mark (x : A → ℝ) (w : ℝ) (J : Band G) : Sb (R.gen (row x))

namespace Kit

variable {R : AR n} {e : V → I}
variable (K : Kit R e A G) (W : World V A G)

@[implicit_reducible]
def loc (v : V) : PlaceDiagram (R.L (e v)) A G where
  slab x := R.win (e v) (K.row x)
  shrink x y := (R.win (e v)).map (K.shrink x y)
  jet := (K.jets v).jet
  send := (K.jets v).send
  emit := (K.jets v).emit

variable [Fintype A]

/-- Compatibility of local diagrams with parameters and arithmetic. -/
structure Valid (c : R.Stationary) : Prop where
  injective : Function.Injective e
  weights v : W.n v = n (e v)
  len_row {x} (hx : 0 ≤ width x) : len R.G (R.gen (K.row x)) = width x
  basic v : (K.loc v).Basic W v 1
  ordinary {v} (hv : v ∈ W.ordinary) : (K.loc v).Ordinary W v 1
  move v {x} (hx : 0 ≤ width x) {r w J} (hr : W.hub v x ≤ r) (hw : 0 ≤ w) (hJ : W.Short J)
      (s a b : ℝ) :
    (c.clock (e v) (K.row x)).move s (((K.loc v).emit r w J x).seg a b).range =
      (((K.loc v).emit r w J x).seg (a+s) (b+s)).range
  marker v {x} (hx : 0 ≤ width x) {w J} (hw : 0 < w) (hJ : W.Short J) (a b : ℝ) :
    (((K.loc v).emit (W.hub v x) w J x).seg a b).range ≤
      R.sp (e v) (K.mark x w J) a b

/-- Capacity estimate. -/
def Bounded (B : Budget G) : Prop :=
  ∀ ⦃x⦄, 0 ≤ width x → ∀ ⦃d T w : ℝ⦄, 0 ≤ d → 0 ≤ T → 0 < w → ∀ ⦃J⦄, W.Short J →
    ∀ ⦃err⦄, B (width x) d T w J err → ∀ ⦃ε : ℝ⦄, 0 < ε →
    ∃ U : Sb (R.gen (K.row x)),
      -R.d (K.row x) U +
        ((d * (len R.G).sb U +
          T * ((len R.G).sb (U ⊔ K.mark x w J) - (len R.G).sb U) : ℝ) : EReal) ≤
      (width x * cost w J + d * mass w J + err + ε : ℝ)

end Kit

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
