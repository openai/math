module

public import OAI.NumberTheory.Transcendence.Deep.CDGA.Eps
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
import Mathlib.RingTheory.Nilpotent.Basic

/-!
# Localization of weak CDGAs

`Hom.IsLoc` at a submonoid of degree zero: total and pieces are localized
modules. A localization exists and has a universal mapping property,
both at the level of GA and of CDGA.

We use ordinary base change along localization for the GA construction
and the degree −1 dual numbers for extending d.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

universe u

namespace GA

variable {A B C : GA} {S : Submonoid A.deg0}

lemma smul_unit_mem {s : A.deg0} (hs : IsUnit s) {x : A} {i : ℤ} :
    s • x ∈ A.deg i ↔ x ∈ A.deg i := by
  refine ⟨fun hx => ?_, A.deg0_smul_mem s⟩
  simpa [← mul_smul] using A.deg0_smul_mem (↑hs.unit⁻¹) hx

lemma sign_smul_deg0 (s : A.deg0) (x : A) : A.sign (s • x) = s • A.sign x := by
  simp [deg0_smul]

namespace Hom

@[expose] section

/-- Sends the submonoid into degree-zero units. -/
def Inverts (f : A.Hom B) (S : Submonoid A.deg0) : Prop :=
  ∀ s : S, IsUnit (f.f0 s)

/-- Underlying module structure via the degree-zero map. -/
abbrev scalars (f : A.Hom B) : Module A.deg0 B :=
  Module.compHom _ f.f0

def lin (f : A.Hom B) : letI := f.scalars; A →ₗ[A.deg0] B :=
  letI := f.scalars
  { __ := f.f
    map_smul' := f.map_smul }

/-- Localization at a degree-zero submonoid. -/
structure IsLoc (f : A.Hom B) (S : Submonoid A.deg0) : Prop where
  inverts : f.Inverts S
  surj (y : B) : ∃ x, ∃ s : S, f.f0 s • y = f.f x
  exists_of_eq {x x' : A} : f.f x = f.f x' → ∃ s : S, (s : A.deg0) • x = (s : A.deg0) • x'
  surj_deg {i y} : y ∈ B.deg i → ∃ x ∈ A.deg i, ∃ s : S, f.f0 s • y = f.f x

end

variable {f : A.Hom B}

lemma Inverts.smul_unit (h : f.Inverts S) (s : S) :
    letI := f.scalars
    IsUnit (algebraMap A.deg0 (Module.End A.deg0 B) s) := by
  let := f.scalars
  exact (Module.End.isUnit_iff _).mpr (h s).smul_bijective

namespace IsLoc

variable (h : f.IsLoc S)
include h

lemma localized :
    letI := f.scalars
    IsLocalizedModule S f.lin := by
  let := f.scalars
  exact {
    map_units := h.inverts.smul_unit
    surj y := by obtain ⟨x, s, e⟩ := h.surj y; exact ⟨(x, s), e⟩
    exists_of_eq := h.exists_of_eq
  }

lemma surj₀ (y : B.deg0) : ∃ x, ∃ s : S, f.f0 s * y = f.f0 x := by
  obtain ⟨x, hx, s, e⟩ := h.surj_deg y.property
  exact ⟨⟨x, hx⟩, s, Piece.ext e⟩

lemma exists_of_eq₀ {x x'} (e : f.f0 x = f.f0 x') :
    ∃ s : S, (s : A.deg0) * x = s * x' := by
  obtain ⟨s, w⟩ := h.exists_of_eq (congrArg Piece.val e)
  exact ⟨s, Piece.ext w⟩

lemma localization :
    letI := f.f0.toAlgebra
    IsLocalization S B.deg0 := by
  let := f.f0.toAlgebra
  exact {
    map_units := h.inverts
    surj y := by
      obtain ⟨x, s, e⟩ := h.surj₀ y
      exact ⟨(x, s), (mul_comm ..).trans e⟩
    exists_of_eq := h.exists_of_eq₀
  }

lemma ext {a b : B.Hom C} (e : a.comp f = b.comp f) : a = b := by
  apply Hom.ext
  intro y
  obtain ⟨x, s, k⟩ := h.surj y
  refine ((h.inverts s).map a.f0).smul_left_cancel.mp ?_
  have ha : a.f0 (f.f0 s) = b.f0 (f.f0 s) := congrArg (·.f0 s) e
  rw [← a.map_smul, ha, ← b.map_smul, k]
  exact congr_f e x

lemma exists_lift (g : A.Hom C) (hg : g.Inverts S) :
    ∃ k : B.Hom C, k.comp f = g := by
  let := f.scalars
  let := g.scalars
  have := h.localized
  obtain ⟨l, u, -⟩ := IsLocalizedModule.is_universal S f.lin g.lin hg.smul_unit
  have e (x) : l (f.f x) = g.f x := DFunLike.congr_fun u x
  have r (s) (y) : l (f.f0 s • y) = g.f0 s • l y := l.map_smul s y
  exact ⟨{
    f := {
      toFun := l
      map_zero' := map_zero l
      map_add' := map_add l
      map_one' := by simpa using e 1
      map_mul' y z := by
        obtain ⟨x, s, ky⟩ := h.surj y
        obtain ⟨w, t, kz⟩ := h.surj z
        refine (hg (s * t)).smul_left_cancel.mp ?_
        rw [← r, Submonoid.coe_mul, map_mul, ← smul_mul_smul_comm,
          map_mul g.f0, ← smul_mul_smul_comm, ← r, ← r,
          ky, kz, ← map_mul, e, e, e, map_mul]
    }
    map_mem hy := by
      obtain ⟨x, hx, s, k⟩ := h.surj_deg hy
      exact (smul_unit_mem (hg s)).mp (by
        change g.f0 s • l _ ∈ _
        rw [← r, k, e]
        exact g.map_mem hx)
    map_sign y := by
      obtain ⟨x, s, k⟩ := h.surj y
      change l _ = C.sign (l _)
      refine (hg s).smul_left_cancel.mp ?_
      rw [← sign_smul_deg0, ← r, ← r, ← sign_smul_deg0, k, ← map_sign, e, e, map_sign]
  }, Hom.ext e⟩

end IsLoc
end Hom

/-! Existence via tensor product. -/

namespace LocAux

variable (S)

open TensorProduct Algebra.TensorProduct

local notation "R" => A.deg0
local notation "L" => Localization S
local notation "N" => (L ⊗[R] A)
local notation "inc" => TensorProduct.mk R L A 1

private def deg (i : ℤ) : Submodule L N :=
  (A.degSubmodule i).localized' L S inc

private lemma tmul_mem {i : ℤ} {x : A} (hx : x ∈ A.deg i) (r : L) :
    r ⊗ₜ[R] x ∈ deg S i := by
  have : inc x ∈ deg S i :=
    (Submodule.mem_localized' ..).mpr ⟨x, hx, 1, IsLocalizedModule.mk'_one ..⟩
  simpa [smul_tmul'] using (deg S i).smul_mem r this

private lemma mk'_eq (x : A) (s : S) :
    IsLocalizedModule.mk' inc x s = IsLocalization.mk' L 1 s ⊗ₜ[R] x := by
  simpa [smul_tmul'] using (IsLocalizedModule.mk'_smul_mk' L inc 1 x s 1).symm

private lemma of_mem {i : ℤ} {y : N} (hy : y ∈ deg S i) :
    ∃ x ∈ A.deg i, ∃ r : L, y = r ⊗ₜ[R] x := by
  obtain ⟨x, hx, s, rfl⟩ := (Submodule.mem_localized' ..).mp hy
  exact ⟨x, hx, _, mk'_eq S x s⟩

private lemma tmul_surj (y : N) : ∃ r x, y = r ⊗ₜ[R] x := by
  obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj S inc y
  exact ⟨_, _, (IsLocalizedModule.mk'_eq_iff.mpr h.symm).symm.trans (mk'_eq S x s)⟩

private def sg : N →+* N :=
  (Algebra.TensorProduct.map (AlgHom.id R L)
    ({ __ := A.sign, commutes' := A.sign_deg0 } : A →ₐ[R] A)).toRingHom

private lemma sg_tmul (r : L) (x : A) :
    sg S (r ⊗ₜ[R] x) = r ⊗ₜ[R] A.sign x := Algebra.TensorProduct.map_tmul ..

private def loc : GA where
  carrier := N
  deg i := (deg S i).toAddSubgroup
  sign := sg S
  sign_sign x := by
    obtain ⟨r, x, rfl⟩ := tmul_surj S x
    rw [sg_tmul, sg_tmul, sign_sign]
  one_mem := tmul_mem S A.one_mem 1
  mul_mem hx' hy' := by
    obtain ⟨x, hx, r, rfl⟩ := of_mem S hx'
    obtain ⟨y, hy, s, rfl⟩ := of_mem S hy'
    rw [tmul_mul_tmul]
    exact tmul_mem S (A.mul_mem hx hy) _
  sign_even hi hx' := by
    obtain ⟨x, hx, r, rfl⟩ := of_mem S hx'
    rw [sg_tmul, A.sign_even hi hx]
  sign_odd hi hx' := by
    obtain ⟨x, hx, r, rfl⟩ := of_mem S hx'
    rw [sg_tmul, A.sign_odd hi hx, tmul_neg]
  comm_even hi hx' y := by
    obtain ⟨x, hx, r, rfl⟩ := of_mem S hx'
    obtain ⟨s, y, rfl⟩ := tmul_surj S y
    rw [tmul_mul_tmul, tmul_mul_tmul, A.comm_even hi hx, mul_comm r]
  comm_odd hi hx' y := by
    obtain ⟨x, hx, r, rfl⟩ := of_mem S hx'
    obtain ⟨s, y, rfl⟩ := tmul_surj S y
    rw [sg_tmul, tmul_mul_tmul, tmul_mul_tmul, A.comm_odd hi hx, mul_comm r]
  mul_self_odd hi hx' := by
    obtain ⟨x, hx, r, rfl⟩ := of_mem S hx'
    rw [tmul_mul_tmul, A.mul_self_odd hi hx, tmul_zero]

private def ofLoc : A.Hom (loc S) where
  f := (includeRight : A →ₐ[R] N).toRingHom
  map_mem hx := tmul_mem S hx 1
  map_sign _ := (sg_tmul S _ _).symm

private lemma val_f0 (r : R) :
    @id N ((ofLoc S).f0 r).val = algebraMap R N r :=
  (includeRight : A →ₐ[R] N).commutes r

private def base : L →+* (loc S).deg0 :=
  (loc S).toDeg0 (algebraMap L N) (fun s => tmul_mem S A.one_mem s)

private lemma base_eq (r : R) :
    base S (algebraMap R L r) = (ofLoc S).f0 r :=
  Piece.ext <| (IsScalarTower.algebraMap_apply R L N r).symm.trans (val_f0 S r).symm

private lemma den_smul (s : S) (y : N) :
    (ofLoc S).f0 s • (@id (loc S) y) = (s : R) • y := by
  change (@id N ((ofLoc S).f0 s).val) * y = _
  rw [val_f0]
  exact (Algebra.smul_def (s : R) y).symm

private lemma isLoc : (ofLoc S).IsLoc S where
  inverts s := by
    rw [← base_eq]
    exact (IsLocalization.map_units L s).map _
  surj y := by
    obtain ⟨⟨x, s⟩, h⟩ := IsLocalizedModule.surj S inc y
    exact ⟨x, s, (den_smul S s y).trans h⟩
  exists_of_eq h := IsLocalizedModule.exists_of_eq (f := inc) h
  surj_deg {i y} hy := by
    obtain ⟨x, hx, s, e⟩ := (Submodule.mem_localized' ..).mp (show (@id N y) ∈ deg S i from hy)
    exact ⟨x, hx, s, (den_smul S s y).trans (IsLocalizedModule.mk'_eq_iff.mp e).symm⟩

end LocAux

lemma exists_isLoc (A : GA.{u}) (S : Submonoid A.deg0) :
    ∃ B : GA.{u}, ∃ f : A.Hom B, f.IsLoc S :=
  ⟨_, _, LocAux.isLoc S⟩

namespace Eps

lemma of_isUnit_proj {k : ℤ} {hk : Odd k} {x : (A.Eps hk).deg0}
    (h : IsUnit ((proj A hk).f0 x)) : IsUnit x := by
  let y := (inc A hk).f0 ((proj A hk).f0 x)
  have hy : IsUnit y := h.map _
  have hn : IsNilpotent (x - y) := by
    refine ⟨2, Piece.ext ?_⟩
    ext <;> simp [y, pow_two]
  simpa using hn.isUnit_add_left_of_commute hy (Commute.all _ _)

end Eps
end GA

namespace CDGA
open GA

/-- Localize the differential. -/
lemma exists_localized_d {A : CDGA} {B : GA}
    {S : Submonoid A.deg0} {f : GA.Hom A B} (h : f.IsLoc S) :
    ∃ d : B →+ B, B.IsD d ∧ (∀ y, d (d y) = 0) ∧ ∀ x, f.f (A.d x) = d (f.f x) := by
  let g := (Eps.map odd_neg_one f).comp A.isD.graph
  obtain ⟨σ, e⟩ := h.exists_lift g (fun s => Eps.of_isUnit_proj (h.inverts s))
  have proj : (Eps.proj B odd_neg_one).comp σ = .id _ := by
    apply h.ext
    rw [GA.Hom.comp_assoc, e]
    rfl
  let d := σ.jetD
  have hd : B.IsD d := σ.jetD_isD (GA.Hom.congr_f proj)
  have ed (x) : f.f (A.d x) = d (f.f x) := congrArg Eps.im (GA.Hom.congr_f e.symm x)
  refine ⟨d, hd, ?_, ed⟩
  have k (x) : d (d (f.f x)) = 0 := by rw [← ed, ← ed, A.d_d, map_zero]
  intro y
  obtain ⟨x, s, w⟩ := h.surj y
  change f.f (s : A.deg0) * y = f.f x at w
  have e2 := k x
  rw [← w, hd.d_d_mul, k, zero_mul, zero_add] at e2
  exact (h.inverts s).smul_eq_zero.mp e2

lemma exists_isLoc (A : CDGA.{u}) (S : Submonoid A.deg0) :
    ∃ B : CDGA.{u}, ∃ f : A.Hom B, f.IsLoc S := by
  obtain ⟨B, f, h⟩ := GA.exists_isLoc A S
  obtain ⟨d, hd, h2, e⟩ := exists_localized_d h
  exact ⟨hd.cdga h2, ⟨f, e⟩, h⟩

end CDGA

namespace GA.Hom.IsLoc

variable {A B C : CDGA} {S : Submonoid A.deg0} {f : A.Hom B}

/-- Localization universal property for CDGA. -/
lemma exists_lift_cdga (h : f.IsLoc S) (g : A.Hom C) (hg : g.Inverts S) :
    ∃ k : B.Hom C, k.comp f = g := by
  obtain ⟨k, e⟩ := h.exists_lift g.toGA hg
  refine ⟨⟨k, (natural_graph k B.isD C.isD).mp (h.ext ?_)⟩, CDGA.Hom.toGA_injective e⟩
  rw [comp_assoc, ← (natural_graph _ A.isD B.isD).mpr f.map_d,
    ← comp_assoc, ← Eps.map_comp, e, comp_assoc C.isD.graph, e]
  exact (natural_graph _ A.isD C.isD).mpr g.map_d

end GA.Hom.IsLoc
end OAI.NumberTheory.Transcendence
