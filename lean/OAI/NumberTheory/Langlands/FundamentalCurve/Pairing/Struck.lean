module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.PageLeaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Etching
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Legs.Single

import OAI.NumberTheory.Langlands.Harmonic.HarmonicPull
/-! # Composing on many legs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k] [Points k]
variable {n : ℕ} {K : Kit k}
variable {D : Display k} {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
variable {U : Setup D P} {X : D.Test}

variable {F : Panel K (K.ord n) X.base.unop} {m : Metering K}

/-- Section supplied on one leg. -/
def Struck (U : Setup D P) (X : D.Test) (F : Panel K (K.ord n) X.base.unop)
    (m : Metering K) (i : Fin n) : Prop :=
  ∃ h : K.H →ₗ[ℂ] Γₘ U.family.O,
    ∀ x, F.Engraves m (Legs.single ℝ i x) ((h x).app X)

omit [AddCommGroup P] [Module ℝ P] [Lattice P] in
theorem composed_of_struck (h : ∀ i, Struck U X F m i) :
    Composed U X F m := by
  choose f hf using h
  let g : K.V n →ₗ[ℂ] Γₘ U.family.O := ∑ i, (f i).comp (Legs.proj ℂ i).toLinearMap
  refine ⟨g,fun v => ?_⟩
  have he : U.family.atO (g.restrictScalars ℝ) X v = ∑ i, (f i (v i)).app X := by
    change Γₘ.eval X (g v) = _
    simp only [g, LinearMap.sum_apply, map_sum]
    rfl
  rw [he]
  simpa only [Legs.sum_single] using
    (Panel.Engraves.sum Finset.univ (fun i => hf i (v i)))

omit [Points k] in
theorem Kit.route_coord (K : Kit k) (i : Fin n) (v) :
    (K.route (Context.coord _ i).toOne).pullV v = Legs.single ℝ i (v 0) := by
  rw [K.route_pullV, Fin.sum_univ_one]
  change Legs.single ℝ i (K.H.pull 1 _) = _
  rw [Harmonic.pull_one]
  rfl

variable {D' : Display k} {P' : Type}
    {V : Setup D' P'} {Y : D'.Test} {G : Panel K (K.ord 1) Y.base.unop}
    {A : DisplayMap D D'}

omit [AddCommGroup P] [Module ℝ P] [Lattice P] in
theorem Bridge.struck [NeZero n] [HaveOmega k] [Points.HeightAPI k]
    {i : Fin n} (b : Bridge Y G m X F m A (K.route (Context.coord _ i).toOne))
    (w : m.Valid) (h : Composed V Y G m)
    (a : V.family.Mapping U.family A) :
    Struck U X F m i := by
  obtain ⟨f,hf⟩ := h
  refine ⟨(a.gpull.comp f).comp (Legs.once ℂ).toLinearEquiv.toLinearMap, fun x => ?_⟩
  have he : G.Engraves m (Legs.once ℂ x) ((f (Legs.once ℂ x)).app Y) := hf _
  have hx := b.engraves w w a he
  rw [Kit.route_coord, Legs.once_apply] at hx
  exact hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
