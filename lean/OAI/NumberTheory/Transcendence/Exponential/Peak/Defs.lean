module

public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
public import OAI.NumberTheory.Transcendence.Shared.TatePeriod
public import OAI.NumberTheory.Transcendence.Torsion.Tate
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lambda
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Dual

/-!
# Peak letters

Definitions for EP, §R. We take frames over the number field of definition
K. The basis b is on Λ and d on Lie G. The Betti basis for the letter is
dual to b, tensored with the Tate generator; the de Rham basis is dual to d.
Everything here is at the distinguished complex embedding.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry Matrix Module Drive Groups

variable {K : IntermediateField ℚ ℂ} {ι : Type}

namespace Drive.Vertex
variable [DecidableEq ι] [Fintype ι]

/-- Tate twist of dual. -/
def dualTate (V : Vertex K ι) : Vertex K ι where
  P := tatePeriodUnit • glDual V.P
  gal := {
    toFun := fun σ => cycHat σ • glDual (V.gal σ)
    map_one' := by simp
    map_mul' := by intros; apply Units.ext; simp [smul_mul_smul_comm]
  }

variable (V : Vertex K ι)

@[simp] lemma dualTate_P : V.dualTate.P = tatePeriodUnit • glDual V.P := rfl

@[simp] lemma dualTate_gal (σ : GK K) :
    V.dualTate.gal σ = cycHat σ • glDual (V.gal σ) := rfl

@[simp] lemma dualTate_galMod (n : ℕ) [NeZero n] (σ : GK K) :
    V.dualTate.galMod n σ = modCyc n σ • glDual (V.galMod n σ) := by
  rw [galMod, galMod, MonoidHom.comp_apply, MonoidHom.comp_apply, dualTate_gal,
    ← map_glDual]
  ext i j
  change ZHat.mod n ((cycHat σ : ZHat) * _) = (modCyc n σ : ZMod n) * _
  rw [map_mul, mod_cycHat]
  rfl

end Drive.Vertex

namespace Exponential.Peak

abbrev fiber (K : IntermediateField ℚ ℂ) : (Sp K).pt ℂ :=
  Sp.pt (algebraMap K ℂ)

abbrev bar (K : IntermediateField ℚ ℂ) [NumberField K] : (Sp K).pt qbar :=
  Sp.pt (inclQbar K).toRingHom

variable [NumberField K]

lemma bar_complex : (bar K).map (algebraMap qbar ℂ) = fiber K := by
  simp [bar, fiber]
  rfl

lemma bar_gal (σ : GK K) : (bar K).map (σ : GQ).toAlgHom.toRingHom = bar K := by
  simp [bar]
  congr 1
  ext t
  simp

end Exponential.Peak

namespace AGp

open Exponential.Peak

variable [NumberField K] (G : AGp (Sp K))

def includeBar : G.pt (bar K) →+ G.pt (fiber K) := G.map _ bar_complex

@[simp] lemma includeBar_ratMap (x : G.ratPt) :
    G.includeBar (G.ratMap (bar K) x) = G.ratMap (fiber K) x :=
  map_ratMap ..

def galPt (σ : GK K) : G.pt (bar K) →+ G.pt (bar K) := G.map _ (bar_gal σ)

lemma val_galPt (σ : GK K) (x : G.pt (bar K)) :
    (G.galPt σ x).val = x.val.map (σ : GQ).toAlgHom.toRingHom := rfl

@[simp] lemma galPt_ratMap (σ : GK K) (x : G.ratPt) :
    G.galPt σ (G.ratMap (bar K) x) = G.ratMap (bar K) x :=
  map_ratMap ..

@[simp] lemma galPt_one (x : G.pt (bar K)) : G.galPt 1 x = x :=
  G.map_id _

lemma galPt_mul (σ τ : GK K) (x : G.pt (bar K)) :
    G.galPt (σ * τ) x = G.galPt σ (G.galPt τ x) := by
  rw [galPt, galPt, galPt, map_map]
  rfl

lemma includeBar_injective : Function.Injective G.includeBar := by
  intro x y h
  have e : x.val.map (algebraMap qbar ℂ) = y.val.map (algebraMap qbar ℂ) :=
    congrArg pt.val h
  apply pt.ext
  apply Scheme.pt.eq_of_eval
  · simpa only [Scheme.pt.support_map] using congrArg Scheme.pt.support e
  · intro f
    apply (algebraMap qbar ℂ).injective
    simpa only [Scheme.pt.eval_map] using congrArg (fun t => t.eval f) e

end AGp

namespace Exponential
open Peak

/-- Framed peak data. We only require G smooth geometrically connected (the
extension shape can be imposed separately) and only need comparison to be
an isomorphism at the distinguished embedding. -/
structure Peak (K : IntermediateField ℚ ℂ) (ι : Type) where
  G : AGp (Sp K)
  good : G.Good
  r : ℕ
  j : (Fin r → ℤ) →+ G.ratPt
  bijective : Function.Bijective (AGp.Lambda.comparison G j (fiber K))
  b : Basis ι ℤ (G.Lambda j (fiber K))
  d : Basis ι K G.ratLie

namespace Peak

variable (P : Peak K ι)

abbrev L := Fin P.r → ℤ

abbrev Lambda := P.G.Lambda P.j (fiber K)

/-- b is adapted to the L quotient. -/
def Adapted : Prop :=
  ∃ e : Fin P.r ↪ ι, ∀ x i, P.b.repr x (e i) = x.u i

def bC : Basis ι ℂ (P.G.Lie (fiber K)) :=
  AGp.Lambda.logBasis _ _ _ P.bijective P.b

@[simp] lemma bC_apply (i : ι) : P.bC i = (P.b i).log := AGp.Lambda.logBasis_apply ..

def dC : Basis ι ℂ (P.G.Lie (fiber K)) :=
  AGp.extendBasis (fiber K) P.d

@[simp] lemma dC_apply (i : ι) : P.dC i = P.G.extend (fiber K) (P.d i) :=
  AGp.extendBasis_apply ..

section
variable [DecidableEq ι] [Fintype ι]

/-- Period comparison for Λ in the chosen bases. -/
def Ω : GL ι ℂ where
  val := P.dC.toMatrix P.bC
  inv := P.bC.toMatrix P.dC
  val_inv := by simp
  inv_val := by simp

lemma Ω_val : P.Ω.val = P.dC.toMatrix P.bC := rfl

lemma Ω_mulVec (v : ι → ℂ) :
    P.Ω.val *ᵥ v = P.dC.equivFun (P.bC.equivFun.symm v) := by
  ext i
  rw [Ω_val, Basis.equivFun_symm_apply, map_sum]
  simp [mulVec, dotProduct, Basis.toMatrix_apply, mul_comm]

end

variable [NumberField K]

abbrev Points := P.G.pt (bar K)

def jBar : P.L →+ P.Points := (P.G.ratMap (bar K)).comp P.j

@[simp] lemma includeBar_jBar (u : P.L) :
    P.G.includeBar (P.jBar u) = P.G.ratMap (fiber K) (P.j u) :=
  P.G.includeBar_ratMap _

@[simp] lemma galPt_jBar (σ : GK K) (u : P.L) :
    P.G.galPt σ (P.jBar u) = P.jBar u :=
  P.G.galPt_ratMap ..

def residue (n : ℕ) : P.Lambda →+ (ι → ZMod n) where
  toFun v i := P.b.repr v i
  map_zero' := by ext; simp
  map_add' v w := by ext; simp

/-- EP eq:Rdivision, before quotient: a pair (a,u) represents x
iff there is a lift v of x to Λ giving the pair exactly. -/
def Rep {n : ℕ} (x : ι → ZMod n) (a : P.Points) (u : P.L) : Prop :=
  ∃ v : P.Lambda, P.residue n v = x ∧
    P.G.exp (fiber K) ((n : ℂ)⁻¹ • v.log) = P.G.includeBar a ∧ v.u = u

def smallTag (n : ℕ) (u : P.L) : Prop := ∀ i, 0 ≤ u i ∧ u i < n

def gridPair {n : ℕ} (x : ι → ZMod n) : P.Points × P.L :=
  Classical.epsilon (fun a => P.Rep x a.1 a.2 ∧ P.smallTag n a.2)

/-- EP grid point. -/
def grid {n : ℕ} (x : ι → ZMod n) : P.Points := (P.gridPair x).1

/-- Accordingly chosen representative in L. -/
def tag {n : ℕ} (x : ι → ZMod n) : P.L := (P.gridPair x).2

def coord (n : ℕ) (a : P.Points) (u : P.L) : ι → ZMod n :=
  Classical.epsilon (fun x => P.Rep x a u)

section
variable [DecidableEq ι] [Fintype ι]

/-- Data of Λ: the period matrix and adelic action recovered on
division representatives. -/
structure IsLambda (V : Vertex K ι) : Prop where
  period : V.P = P.Ω
  gal {n : ℕ} [NeZero n] (σ : GK K) {x : ι → ZMod n} {a : P.Points} {u : P.L} :
    P.Rep x a u → P.Rep ((V.galMod n σ).val *ᵥ x) (P.G.galPt σ a) u

/-- The letter, dual to Λ and Tate-twisted. In particular its periods
are in the dual framing, and its action uses the cyclotomic character
with the same Tate generator. -/
def IsLetter (W : Vertex K ι) : Prop :=
  ∃ V, P.IsLambda V ∧ W = V.dualTate

end

/-! ## Geometric fibre -/

abbrev geomBase (K : IntermediateField ℚ ℂ) [NumberField K] : Sp qbar ⟶ Sp K :=
  Sp.map (inclQbar K).toRingHom

lemma geom_rat : (geomBase K).pt (Sp.pt (.id qbar)) = bar K := by
  simp [geomBase, bar]

lemma geom_fiber : (geomBase K).pt (fiber qbar) = fiber K := by
  simp [geomBase, fiber]
  rfl

/-- Base-change to qbar. -/
def geom := P.G.baseChange (geomBase K)

def geomCart : AGp.Cart (geomBase K) P.geom P.G :=
  P.G.cart _

def geomPt : P.geom.ratPt ≃+ P.Points :=
  P.geomCart.pt geom_rat

def jGeom : P.L →+ P.geom.ratPt :=
  P.geomPt.symm.toAddMonoidHom.comp P.jBar

@[simp] lemma geomPt_jGeom (u : P.L) : P.geomPt (P.jGeom u) = P.jBar u := by simp [jGeom]

def gridGeom {n : ℕ} (x : ι → ZMod n) : P.geom.ratPt :=
  P.geomPt.symm (P.grid x)

@[simp] lemma geomPt_gridGeom {n : ℕ} (x : ι → ZMod n) :
    P.geomPt (P.gridGeom x) = P.grid x :=
  P.geomPt.apply_symm_apply _

def dGeom : Basis ι qbar P.geom.ratLie :=
  (AGp.extendBasis (bar K) P.d).map (P.geomCart.d geom_rat).symm

@[simp] lemma geomCart_dGeom (i : ι) :
    P.geomCart.d geom_rat (P.dGeom i) = P.G.extend (bar K) (P.d i) := by
  simp [dGeom]

/-- The extension condition of EP. We impose it after extending
to qbar (where vector groups and tori are split). -/
def ExtensionType : Prop :=
  ∃ (V T A : AGp (Sp qbar)), V.IsVector ∧ T.IsTorus ∧ A.AbVar ∧
    ∃ (i : V.prod T ⟶ P.geom) (p : P.geom ⟶ A), AGp.Extension i p

section
variable [DecidableEq ι] [Fintype ι]

/-- Cube map on the geometric fibre. -/
def cube : (ι → ℂ) →+ P.geom.pt (fiber qbar) :=
  AddMonoidHom.mk' (fun x =>
    P.geom.exp _ ((AGp.extendBasis _ P.dGeom).equivFun.symm (P.Ω.val *ᵥ x)))
    (by intros; simp only [mulVec_add, map_add])

lemma cube_apply (x : ι → ℂ) :
    P.cube x = P.geom.exp _ ((AGp.extendBasis _ P.dGeom).equivFun.symm (P.Ω.val *ᵥ x)) := rfl

end

end Peak
end Exponential
end OAI.NumberTheory.Transcendence
