module

public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Modular curve models: interface

Used in the construction involving modular L-values.

We use a model of the compactified curve X₁(M), M ≥ 5, over ℚ with the cusp
at ∞ rational and with a rational q-expansion principle there. Over the
uncompactified curve we also use an elliptic curve with a rational section.
It has periods `Mz,1` (not `z,1`) and section given by `z`. Informally:
the base curve with its analytic uniformization is the curve classifying
embeddings of μ_M; our family is the quotient by the marked subgroup,
with a section from the duality pairing.

Instead of moduli descriptions or canonicity we use explicit analytic
properties throughout, and construct everything needed, including the
compactification and the rational structure, from scratch. `Model` collects
data and basic properties. There will be further data (regular functions
for dlog symbols). Existence statements and further properties (one-forms /
cusp forms identification) are separate.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter Topology
open UpperHalfPlane CongruenceSubgroup MatrixGroups
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

open OAI.NumberTheory.Transcendence.Analytic

abbrev Qc : (Sp ℚ).pt ℂ := Sp.pt (algebraMap ℚ ℂ)

def ChartAt {X Y : Type*} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
    (f : X → Y) (x : X) : Prop :=
  ∃ e : Chart X Y, x ∈ e.source ∧ ⇑e = f

/-- Compact and open curve and uniformization. -/
structure CurveModel (M : ℕ) where
  hM : 5 ≤ M

  X : SchFT ℚ
  Y : SchFT ℚ
  inc : Y ⟶ X
  [smooth_X : Smooth X.π]
  dim_X (x) : X.π.rdim x = 1
  [projective_X : IsProjective X.π]
  [affine_Y : IsAffine Y.X]
  [open_inc : IsOpenImmersion inc.hom]

  u : ℍ → Y.pt Qc
  chart_u (z : ℍ) : ChartAt (u ∘ ofComplex) (z : ℂ)
  surj_u : Function.Surjective u
  u_eq_iff {z w} :
    u z = u w ↔ ∃ γ ∈ Gamma1 M, γ • z = w
  u_conj (z) : (u z).val.map (conj : ℂ →+* ℂ) = (u (J • z)).val

  /-- Cusp parametrization. The positive integer width is characterized
  implicitly by `disk_q` and the local biholomorphism. -/
  disk : SL(2, ℤ) → ℂ → X.pt Qc
  width : SL(2, ℤ) → ℕ
  width_one : width 1 = 1
  width_pos (γ) : 0 < width γ
  width_dvd (γ) : width γ ∣ M
  /-- Period condition (as in slashed modular form q-expansions).
  No negative sign needed, by the lower bound on M. -/
  width_mem (γ) : γ * ModularGroup.T ^ width γ * γ⁻¹ ∈ Gamma1 M
  disk_q (γ : SL(2, ℤ)) (z : ℍ) :
    disk γ (Function.Periodic.qParam (width γ) z) = inc.pt (u (γ • z))
  chart_disk (γ) : ChartAt (disk γ) 0
  cusps : (Set.range (inc.pt : _ → X.pt Qc))ᶜ = Set.range (fun γ => disk γ 0)
  finite_cusps : (Set.range (fun γ => disk γ 0)).Finite

  /-- The rationality condition: regular functions have rational Taylor
  coefficients in the disk at ∞; in particular ∞ is rational. -/
  rational {r : X.X.Raw} :
    X.X.RegAt (disk 1 0).val.support r →
    ∀ n : ℕ, ∃ a : ℚ, (a : ℂ) = iteratedDeriv n (fun q => (disk 1 q).val.eval r) 0

  diamondX (γ : Gamma0 M) : X ⟶ X
  diamondY (γ : Gamma0 M) : Y ⟶ Y
  diamond_inc (γ) : diamondY γ ≫ inc = inc ≫ diamondX γ
  diamond_u (γ) (z) : (diamondY γ).pt (u z) = u (γ.val • z)

attribute [instance] CurveModel.smooth_X CurveModel.projective_X CurveModel.affine_Y
  CurveModel.open_inc

abbrev totalSpace (Y : SchFT ℚ) (E : AGp Y.X) : SchFT ℚ :=
  ⟨E.alg.X, E.alg.π ≫ Y.π⟩

def totalPt {Y : SchFT ℚ} {E : AGp Y.X} (y : Y.pt Qc) (x : E.pt y.val) :
    (totalSpace Y E).pt Qc :=
  ⟨x.val, by change (E.alg.π ≫ Y.π).pt _ = _; rw [Scheme.pt.pt_comp, x.property, y.property]⟩

/-- Adding the family, exponential and marked sections. -/
structure Model (M : ℕ) extends CurveModel M where
  E : AGp Y.X
  [smooth_E : Smooth E.alg.π]
  dim_E (x) : E.alg.π.rdim x = 1
  [projective_E : IsProjective E.alg.π]

  exp (z : ℍ) : ℂ →+ E.pt (u z).val
  surj_exp (z) : Function.Surjective (exp z)
  ker_exp {z t} :
    exp z t = 0 ↔ ∃ a b : ℤ, t = (a : ℂ) * (M * (z : ℂ)) + b
  chart_total (z : ℍ) (t : ℂ) :
    ChartAt (fun p : ℂ × ℂ => totalPt (u (ofComplex p.1)) (exp (ofComplex p.1) p.2))
      ((z : ℂ), t)
  exp_smul {γ : SL(2, ℤ)} (h : γ ∈ Gamma1 M) (z) (t) :
    (exp (γ • z) (t / denom γ z)).val = (exp z t).val
  exp_conj (z t) :
    (exp z t).val.map (conj : ℂ →+* ℂ) = (exp (J • z) (-conj t)).val

  P (b : ZMod M) : Y.X ⟶ E.alg.X
  P_π (b) : P b ≫ E.alg.π = 𝟙 _
  P_u (b) (z : ℍ) : (P b).pt (u z).val = (exp z (b.val * (z : ℂ))).val

  diamondE (γ : Gamma0 M) : E.alg.X ⟶ E.alg.X
  diamond_π (γ) : diamondE γ ≫ E.alg.π = E.alg.π ≫ (diamondY γ).hom
  diamond_exp (γ) (z t) :
    (diamondE γ).pt (exp z t).val = (exp (γ.val • z) (t / denom γ.val z)).val

attribute [instance] Model.smooth_E Model.projective_E

/-- Availability (without the dlog data). -/
class Models : Prop where
  exists_model (M : ℕ) (hM : 5 ≤ M) : Nonempty (Model M)

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
