module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models

/-! # Complex points of affine line and Gm

Main results: `A1.anHomeomorph`, `Gm.anHomeomorph`. The homeomorphisms are
regular for both kinds of plots.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter Topology

namespace OAI.NumberTheory.Transcendence.Analytic

instance : Plots ℂˣ := Plots.induced Units.val

variable {k : Reg}

lemma regAt_complexUnits_iff {T : Type*} [TopologicalSpace T] [Plots T]
    {f : T → ℂˣ} {t : T} :
    RegAt k f t ↔ RegAt k (fun t => (f t : ℂ)) t :=
  regAt_induced_iff _ Units.isEmbedding_val₀.isInducing

@[fun_prop]
lemma regAt_complexUnits_val (z : ℂˣ) : RegAt k Units.val z :=
  regAt_induced _ Units.isEmbedding_val₀.continuous

instance : RegMul k ℂˣ where
  regAt_mul := regAt_complexUnits_iff.mpr
    (((regAt_complexUnits_val _).comp regAt_fst).mul
      ((regAt_complexUnits_val _).comp regAt_snd))

@[fun_prop]
lemma regAt_complexUnits_inv (z : ℂˣ) : RegAt k Inv.inv z := by
  rw [regAt_complexUnits_iff]
  simp only [Units.val_inv_eq_inv_val]
  exact (regAt_complexUnits_val _).inv z.ne_zero

end OAI.NumberTheory.Transcendence.Analytic

open OAI.NumberTheory.Transcendence.Analytic

namespace AlgebraicGeometry

variable {X : Scheme.{0}} {R S : Type} [CommRing R] [CommRing S] {k : Reg}

lemma Scheme.pt.regAt_evalΓ (x : X.pt ℂ) (s : Γ(X, ⊤)) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.evalΓ s) x := by
  have hx := X.toSpecΓ.regAt_pt (k := k) x
  have h := (Sp.regAt_toRingHom_apply (R := Γ(X, ⊤)) _ s).fun_comp hx
  simpa only [Scheme.pt.toRingHom_pt_toSpecΓ] using h

lemma Scheme.pt.regAt_evalUnit (x : X.pt ℂ) (u : (Γ(X, ⊤))ˣ) :
    OAI.NumberTheory.Transcendence.Analytic.RegAt k (fun y => y.evalUnit u) x :=
  regAt_complexUnits_iff.mpr (x.regAt_evalΓ ↑u)

lemma Scheme.pt.continuous_evalΓ (s : Γ(X, ⊤)) :
    Continuous (fun x : X.pt ℂ => x.evalΓ s) :=
  continuous_iff_continuousAt.mpr fun x => (x.regAt_evalΓ (k := .hol) s).continuousAt

lemma Scheme.pt.continuous_evalUnit (u : (Γ(X, ⊤))ˣ) :
    Continuous (fun x : X.pt ℂ => x.evalUnit u) :=
  continuous_iff_continuousAt.mpr fun x => (x.regAt_evalUnit (k := .hol) u).continuousAt

variable {D : Type*} [TopologicalSpace D] [Plots D] {d : D}

namespace A1

lemma evalΓ_coord (x : (A1 R).X.pt S) :
    x.evalΓ (coord R) = x.toRingHom (R := Polynomial R) Polynomial.X :=
  Scheme.pt.evalΓ_global x _

lemma regAt_iff {f : D → (A1 R).X.pt ℂ} :
    RegAt k f d ↔
      RegAt k (fun t => (A1 R).π.pt (f t)) d ∧
      RegAt k (fun t => (f t).evalΓ (coord R)) d := by
  constructor
  · intro h
    exact ⟨((A1 R).π.regAt_pt _).comp h, ((f d).regAt_evalΓ _).comp h⟩
  · rintro ⟨h, hX⟩
    rw [π_eq] at h
    simp only [evalΓ_coord] at hX
    apply (Sp.regAt_point_iff (R := Polynomial R)).mpr
    rw [regAt_pi']
    filter_upwards [h.eventually, hX.eventually] with t ht htX
    intro r
    induction r using Polynomial.induction_on with
    | C a =>
      have ha := (Sp.regAt_toRingHom_apply _ a).fun_comp ht
      simp only [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply] at ha
      exact ha
    | add _ _ hp hq =>
      simp only [map_add]
      exact hp.add hq
    | monomial n a ha =>
      rw [pow_succ, ← mul_assoc]
      simpa only [← map_mul] using ha.mul htX

variable {s : (Sp R).pt ℂ}

lemma regAt_ptEquiv (x : (A1 R).pt s) :
    RegAt k (ptEquiv s) x :=
  (x.val.regAt_evalΓ _).comp regAt_subtype_val

lemma regAt_ptEquiv_symm (s : (Sp R).pt ℂ) (z : ℂ) :
    RegAt k (ptEquiv s).symm z := by
  apply regAt_subtype.mpr
  rw [regAt_iff]
  simp only [fun t => ((ptEquiv s).symm t).property, ← ptEquiv_apply, Equiv.apply_symm_apply]
  exact ⟨regAt_const, regAt_id⟩

/-- Complex points of A1. -/
def anHomeomorph (s : (Sp R).pt ℂ) : (A1 R).pt s ≃ₜ ℂ where
  toEquiv := ptEquiv s
  continuous_toFun := continuous_iff_continuousAt.mpr
    fun x => (regAt_ptEquiv (k := .hol) x).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr
    fun z => (regAt_ptEquiv_symm (k := .hol) s z).continuousAt

lemma anHomeomorph_apply (x : (A1 R).pt s) :
    anHomeomorph s x = ptEquiv s x := rfl

lemma anHomeomorph_symm_apply (s : (Sp R).pt ℂ) (z : ℂ) :
    (anHomeomorph s).symm z = (ptEquiv s).symm z := rfl

lemma regAt_anHomeomorph (x : (A1 R).pt s) :
    RegAt k (anHomeomorph s) x :=
  regAt_ptEquiv x

lemma regAt_anHomeomorph_symm (s : (Sp R).pt ℂ) (z : ℂ) :
    RegAt k (anHomeomorph s).symm z :=
  regAt_ptEquiv_symm s z

end A1

namespace Gm

open LaurentPolynomial

lemma evalUnit_coord (x : (Gm R).X.pt S) :
    (x.evalUnit (coord R) : S) = x.toRingHom (R := LaurentPolynomial R) (T 1) :=
  Scheme.pt.evalΓ_global x _

lemma evalUnit_coord_inv (x : (Gm R).X.pt S) :
    (↑((x.evalUnit (coord R))⁻¹) : S) =
      x.toRingHom (R := LaurentPolynomial R) (T (-1)) := by
  apply (x.evalUnit (coord R)).isUnit.mul_left_cancel
  rw [Units.mul_inv, evalUnit_coord, ← map_mul, ← T_add, add_neg_cancel, T_zero, map_one]

lemma regAt_iff {f : D → (Gm R).X.pt ℂ} :
    RegAt k f d ↔
      RegAt k (fun t => (Gm R).π.pt (f t)) d ∧
      RegAt k (fun t => (f t).evalUnit (coord R)) d := by
  constructor
  · intro h
    exact ⟨((Gm R).π.regAt_pt _).comp h, ((f d).regAt_evalUnit _).comp h⟩
  · rintro ⟨h, hX⟩
    rw [π_eq] at h
    apply (Sp.regAt_point_iff (R := LaurentPolynomial R)).mpr
    rw [regAt_pi']
    filter_upwards [h.eventually, hX.eventually] with t ht htX
    intro r
    induction r using LaurentPolynomial.induction_on with
    | h_C a =>
      have ha := (Sp.regAt_toRingHom_apply _ a).fun_comp ht
      simp only [Sp.map_pt, Sp.toRingHom_pt, RingHom.comp_apply] at ha
      exact ha
    | h_add hp hq =>
      simp only [map_add]
      exact hp.add hq
    | h_C_mul_T n a ha =>
      rw [T_add, ← mul_assoc]
      have htX' := (regAt_complexUnits_val _).fun_comp htX
      simpa only [evalUnit_coord, ← map_mul] using ha.mul htX'
    | h_C_mul_T_Z n a ha =>
      rw [T_sub, ← mul_assoc]
      have htX' := (regAt_complexUnits_val _).fun_comp <| (regAt_complexUnits_inv _).fun_comp htX
      simpa only [evalUnit_coord_inv, ← map_mul] using ha.mul htX'

variable {s : (Sp R).pt ℂ}

lemma regAt_ptEquiv (x : (Gm R).pt s) :
    RegAt k (ptEquiv s) x :=
  (x.val.regAt_evalUnit _).comp regAt_subtype_val

lemma regAt_ptEquiv_symm (s : (Sp R).pt ℂ) (z : ℂˣ) :
    RegAt k (ptEquiv s).symm z := by
  apply regAt_subtype.mpr
  rw [regAt_iff]
  simp only [fun t => ((ptEquiv s).symm t).property, ← ptEquiv_apply, Equiv.apply_symm_apply]
  exact ⟨regAt_const, regAt_id⟩

/-- Complex points of Gm. -/
def anHomeomorph (s : (Sp R).pt ℂ) : (Gm R).pt s ≃ₜ ℂˣ where
  toEquiv := ptEquiv s
  continuous_toFun := continuous_iff_continuousAt.mpr
    fun x => (regAt_ptEquiv (k := .hol) x).continuousAt
  continuous_invFun := continuous_iff_continuousAt.mpr
    fun z => (regAt_ptEquiv_symm (k := .hol) s z).continuousAt

lemma anHomeomorph_apply (x : (Gm R).pt s) :
    anHomeomorph s x = ptEquiv s x := rfl

lemma anHomeomorph_symm_apply (s : (Sp R).pt ℂ) (z : ℂˣ) :
    (anHomeomorph s).symm z = (ptEquiv s).symm z := rfl

lemma regAt_anHomeomorph (x : (Gm R).pt s) :
    RegAt k (anHomeomorph s) x :=
  regAt_ptEquiv x

lemma regAt_anHomeomorph_symm (s : (Sp R).pt ℂ) (z : ℂˣ) :
    RegAt k (anHomeomorph s).symm z :=
  regAt_ptEquiv_symm s z

end Gm

end AlgebraicGeometry
