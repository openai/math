module

public import OAI.NumberTheory.Transcendence.Deep.Leading.DlogD
public import OAI.NumberTheory.Transcendence.Geo.Cx.TermBC
import OAI.NumberTheory.Transcendence.Geo.Affine.LowForms
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim

/-!
# Classes of relative forms

Compatibility of `Cell.pairForm` with pullbacks, base-change pullbacks,
and δ (connecting map, sign as in `Cx.fiber`). Also a specialization
to closed 1-forms relative to a finite étale scheme (e.g., for marked
varieties: see also MixedTate.Nori.MarkMore for the étale instance).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell


open Geo Cx Opposite

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar dRforms

variable {K : Type} [Field K] {X Y : SchFT K} (f : Y ⟶ X)

local notation "Ω" => NΓ K
local notation "Ωx" => Functor.obj (NΓ K) (op X)
local notation "Ωy" => Functor.obj (NΓ K) (op Y)

/-- Class of a pair of global forms, zero unless a cocycle; see `PairFormCycle`. -/
def pairForm (i : ℤ) (a : (Ωx).E i) (b : (Ωy).E (i-1)) : (pair f).HD i :=
  (pair f).fromForms i ((cohPairIso Ω f).inv.H i
    ((fiber ((Ω).map f.op)).cl (fiber.mk a b)))

/-- Cocycle criterion. -/
def PairFormCycle {i : ℤ} (a : (Ωx).E i) (b : (Ωy).E (i-1)) : Prop :=
  (Ωx).Cycle a ∧ ((Ω).map f.op).f i a = (Ωy).d (sub_add_cancel _ _) b

variable {i : ℤ} {f} {a : ((NΓ K).obj (op X)).E i} {b : ((NΓ K).obj (op Y)).E (i-1)}

lemma PairFormCycle.cycle_mk (h : PairFormCycle f a b) :
    (fiber ((Ω).map f.op)).Cycle (fiber.mk a b) :=
  (fiber.cycle_mk ..).mpr h

@[simp] lemma pairForm_zero : pairForm f i 0 0 = 0 := by
  rw [pairForm, show (fiber.mk (f := (Ω).map f.op) (i := i) 0 0) = 0 from rfl,
    cl_zero, map_zero, map_zero]

lemma pairForm_add {a' : (Ωx).E i} {b' : (Ωy).E (i-1)}
    (h : PairFormCycle f a b) (h' : PairFormCycle f a' b') :
    pairForm f i (a + a') (b + b') = pairForm f i a b + pairForm f i a' b' := by
  rw [pairForm, pairForm, pairForm, ← map_add, ← map_add, ← cl_add h.cycle_mk h'.cycle_mk]
  rfl

lemma pairForm_smul (c : K) (h : PairFormCycle f a b) :
    pairForm f i (c • a) (c • b) = c • pairForm f i a b := by
  have : Fact (((Ω).map f.op).Linear K) := ⟨ScalarF.linear _⟩
  rw [pairForm, pairForm, ← map_smul,
    ← (linear_iso_inv _ (cohPairIso_linear Ω K f)).H_smul, ← cl_smul _ h.cycle_mk]
  rfl

lemma inCone_pairForm (h : PairFormCycle f a b) :
    pullD i (inCone (singleMap f)) (pairForm f i a b) =
      X.formsD i ((Ωx).cl a) := by
  rw [pairForm, pullD_fromForms, SFT.fromForms_eq_formsD,
    square_H_apply (cohPairIso_π Ω f).symm, iso_inv_hom_H_apply, Cx.Hom.H_cl _ h.cycle_mk]
  rfl

variable (f) in
lemma δD_formsD {j} (e : j+1=i) {x : (Ωy).E j} (hx : (Ωy).Cycle x) :
    δD (singleMap f) e (Y.formsD j ((Ωy).cl x)) =
      pairForm f i 0 (-(Ωy).reindex (by omega) x) := by
  rw [SFT.formsD_eq, δD_fromForms, pairForm]
  apply congrArg
  apply (iso_qiso (cohPairIso Ω f) i).1
  rw [cohPairIso_coneδ, iso_inv_hom_H_apply, iso_inv_hom_H_apply, fiber.δ_cl e hx]

lemma pullD_pairForm {X' Y' : SchFT K} (g : Y' ⟶ X') (u : Y' ⟶ Y) (v : X' ⟶ X)
    (w : u ≫ f = g ≫ v) (h : PairFormCycle f a b) :
    pullD i (pairMap g f u v w) (pairForm f i a b) =
      pairForm g i (((Ω).map v.op).f i a) (((Ω).map u.op).f _ b) := by
  rw [pairForm, pullD_fromForms, pairForm]
  apply congrArg
  apply (iso_qiso (cohPairIso Ω g) i).1
  rw [square_H_apply (cohPairIso_naturality Ω g f u v w),
    iso_inv_hom_H_apply, iso_inv_hom_H_apply, Cx.Hom.H_cl _ h.cycle_mk]
  rfl

lemma Along.pullD_pairForm {L : Type} [Field L] {σ : K →+* L}
    {X' Y' : SchFT L} (g : Y' ⟶ X')
    (u : Y'.X ⟶ Y.X) (v : X'.X ⟶ X.X)
    (hu : u ≫ Y.π = Y'.π ≫ Sp.map σ) (hv : v ≫ X.π = X'.π ≫ Sp.map σ)
    (w : g.hom ≫ v = u ≫ f.hom) (h : PairFormCycle f a b) :
    (Along.pair _ g f u v hu hv w).pullD i (pairForm f i a b) =
      pairForm g i ((Along.pullObj (NΓbase σ) v hv).f i a)
        ((Along.pullObj (NΓbase σ) u hu).f _ b) := by
  rw [pairForm, Along.pullD_fromForms, pairForm]
  apply congrArg
  apply (iso_qiso (cohPairIso (NΓ L) g) i).1
  rw [square_H_apply (Along.pull_pair (NΓbase σ) g f u v hu hv w),
    iso_inv_hom_H_apply, iso_inv_hom_H_apply, Cx.Hom.H_cl _ h.cycle_mk]
  rfl

variable (f) [Etale Y.π]

lemma pairFormCycle_etale (hi : 0 < i) {a : (Ωx).E i} (ha : (Ωx).Cycle a) :
    PairFormCycle f a 0 := by
  have := NΓ_subsingleton_high Y (i := i) (fun x => by simpa [Y.π.rdim_of_etale] using hi)
  exact ⟨ha, Subsingleton.elim ..⟩

lemma pairFormCycle_one {a : (Ωx).E 1} (ha : (Ωx).Cycle a) :
    PairFormCycle f a 0 :=
  pairFormCycle_etale f (by decide) ha

def pairFormMapOne : (Ωx).cycleSub K 1 →ₗ[K] (pair f).HD 1 where
  toFun x := pairForm f 1 x 0
  map_add' x y := by
    simpa only [add_zero] using!
      pairForm_add (pairFormCycle_one f x.property) (pairFormCycle_one f y.property)
  map_smul' c x := by
    simpa only [smul_zero] using! pairForm_smul c (pairFormCycle_one f x.property)

lemma pairFormMapOne_apply (x) :
    pairFormMapOne f x = pairForm f 1 x 0 := rfl

end OAI.NumberTheory.Transcendence.Cell
