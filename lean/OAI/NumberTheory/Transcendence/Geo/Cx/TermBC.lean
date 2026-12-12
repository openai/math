module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BCSum
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Termwise base change

Cycles as submodules; `TermBC` and flat compatibility of cycles and
cohomology.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

open Function

variable {i j : ℤ}

section Cycles

variable (X : Cx) (R : Type*) [Ring R] [X.Scalar R]

/-- Cycles as a submodule. -/
def cycleSub (i : ℤ) : Submodule R (X.E i) :=
  LinearMap.ker (X.dLinear R rfl)

@[simp] lemma mem_cycleSub (x : X.E i) : x ∈ X.cycleSub R i ↔ X.Cycle x := Iff.rfl

lemma exact_cycle_d (h : i + 1 = j) :
    Exact (X.cycleSub R i).subtype (X.dLinear R h) := by
  subst j
  exact LinearMap.exact_subtype_ker_map _

def dCycle (h : i + 1 = j) : X.E i →ₗ[R] X.cycleSub R j :=
  (X.dLinear R h).codRestrict _ (cycle_d h)

@[simp] lemma coe_dCycle (h : i + 1 = j) (x) :
    (X.dCycle R h x : X.E j) = X.d h x := rfl

def clLinear (i : ℤ) : X.cycleSub R i →ₗ[R] X.H i where
  toFun x := X.cl x.val
  map_add' x y := cl_add x.property y.property
  map_smul' r x := cl_smul r x.property

@[simp] lemma clLinear_apply (x : X.cycleSub R i) : X.clLinear R i x = X.cl x.val := rfl

lemma clLinear_surjective (i : ℤ) : Surjective (X.clLinear R i) := by
  intro a
  obtain ⟨x, hx, rfl⟩ := cl_surj a
  exact ⟨⟨x, hx⟩, rfl⟩

lemma exact_dCycle_cl (h : i + 1 = j) : Exact (X.dCycle R h) (X.clLinear R j) := by
  intro x
  rw [clLinear_apply, cl_eq_zero x.property, bdry_iff h]
  exact exists_congr fun _ => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩

namespace Hom

variable {X R} {Y : Cx} {S : Type*} [Ring S] [Y.Scalar S]
variable {σ : R →+* S} (f : X ⟶ₖ Y) (h : f.Semilinear σ)

/-- Semilinear map on cycles. -/
def cycleMap (h : f.Semilinear σ) (i : ℤ) : X.cycleSub R i →ₛₗ[σ] Y.cycleSub S i where
  toFun x := ⟨f.f i x.val, Cycle.map x.property f⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (h.map_smul _ _)

@[simp] lemma coe_cycleMap (x : X.cycleSub R i) :
    (f.cycleMap h i x : Y.E i) = f.f i x.val := rfl

lemma cycleMap_d (e : i + 1 = j) (x) :
    f.cycleMap h j (X.dCycle R e x) = Y.dCycle S e (f.f i x) :=
  Subtype.ext (f.comm e x).symm

lemma H_clLinear (x : X.cycleSub R i) :
    f.H i (X.clLinear R i x) = Y.clLinear S i (f.cycleMap h i x) :=
  f.H_cl x.property

end Hom
end Cycles

namespace Hom

variable {X : Cx} {Y : Cx} {R S : Type*} [CommRing R] [CommRing S]

def TermBC (f : X ⟶ₖ Y) (σ : R →+* S) [X.Scalar R] [Y.Scalar S] : Prop :=
  ∀ i, IsBC σ (f.f i)

variable [X.Scalar R] [Y.Scalar S] {σ : R →+* S} {f : X ⟶ₖ Y}

lemma TermBC.semi (hf : f.TermBC σ) : f.Semilinear σ :=
  fun i => (hf i).linearMap.map_smulₛₗ

lemma TermBC.comp {Z : Cx} {T : Type*} [CommRing T] [Z.Scalar T]
    {τ : S →+* T} {g : Y ⟶ₖ Z} (hg : g.TermBC τ) (hf : f.TermBC σ) :
    (g.comp f).TermBC (τ.comp σ) :=
  fun i => (hg i).comp (hf i)

lemma Semilinear.isBC_cycle (h : f.Semilinear σ) (hσ : σ.Flat) (e : i + 1 = j)
    (hi : IsBC σ (f.f i)) (hj : IsBC σ (f.f j)) :
    IsBC σ (f.cycleMap h i) :=
  IsBC.of_left_exact _ _ _ _ (f.cycleMap h i) (f.fSemilinear h i) (f.fSemilinear h j)
    hσ (fun _ => rfl) (f.comm e)
    (X.exact_cycle_d R e) Subtype.val_injective
    (Y.exact_cycle_d S e) Subtype.val_injective hi hj

lemma Semilinear.isBC_h (h : f.Semilinear σ) (e : i + 1 = j)
    (hi : IsBC σ (f.f i)) (hc : IsBC σ (f.cycleMap h j)) :
    IsBC σ (f.H j) :=
  IsBC.of_right_exact _ _ _ _ (f.fSemilinear h i) (f.cycleMap h j) (f.HSemilinear h j)
    (fun x => (f.cycleMap_d h e x).symm) (fun x => (f.H_clLinear h x).symm)
    (X.exact_dCycle_cl R e) (X.clLinear_surjective R j)
    (Y.exact_dCycle_cl S e) (Y.clLinear_surjective S j)
    hi hc

lemma TermBC.cycle (hf : f.TermBC σ) (hσ : σ.Flat) (i : ℤ) :
    IsBC σ (f.cycleMap hf.semi i) :=
  hf.semi.isBC_cycle hσ rfl (hf _) (hf _)

lemma TermBC.hbc (hf : f.TermBC σ) (hσ : σ.Flat) : f.HBC σ :=
  ⟨hf.semi, fun i => hf.semi.isBC_h (sub_add_cancel i 1) (hf _) (hf.cycle hσ i)⟩

end Hom
end OAI.NumberTheory.Transcendence.Cx
