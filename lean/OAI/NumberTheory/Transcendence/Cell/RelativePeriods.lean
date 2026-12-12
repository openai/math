module

public import OAI.NumberTheory.Transcendence.Geo.Along.Naive
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix

/-!
# Periods on the naive relative de Rham cohomology

We package period evaluation on sections of `HN` for cells over any
ground ring. We take the point of view that the answers live
in Betti cohomology at the given complex point (native over the
ground scheme), as opposed to first forming an algebraic fiber
and staying in its realizations.

Purpose: S6/S2 geometry of raw periods.

Also a linear algebra criterion to recognize the period matrix at a
point (in dual frames), given a Betti coordinate identification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory AlgebraicGeometry Geo

variable {A B : Type} [CommRing A] [CommRing B]

local notation "idC" => RingHom.id ℂ

section

variable (X : Cell (SchFT A)) (s : A →+* ℂ)

def periodN (i : ℤ) : X.HN i →ₛₗ[s] X.HB (Sp.pt s) ℂ i :=
  let Xc := X.bch (Sp.map s)
  ((isCart_bc X _).pullBEquiv ℂ i (hol_pt_comp (RingHom.id_comp s))).symm.toLinearMap.comp
    ((Xc.period idC i).comp ((Xc.fromN i).comp ((X.bc _).pullN i)))

variable {i : ℤ}

lemma pullB_periodN_bc (x : X.HN i) :
    let Xc := X.bch (Sp.map s)
    (X.bc _).pullB ℂ i (hol_pt_comp (RingHom.id_comp s)) (X.periodN s i x) =
      Xc.period idC i (Xc.fromN i ((X.bc _).pullN i x)) :=
  ((isCart_bc X _).pullBEquiv ℂ i (hol_pt_comp (RingHom.id_comp s))).apply_symm_apply _

variable {X s} [Comparison]

lemma Along.pullB_periodN_complex {Y : Cell (SchFT ℂ)} (f : Along Y X (Sp.map s))
    (x : X.HN i) :
    f.pullB ℂ i (hol_pt_comp (RingHom.id_comp s)) (X.periodN s i x) =
      Y.period idC i (Y.fromN i (f.pullN i x)) := by
  have e : Sp.map idC ≫ Sp.map s = Sp.map s := by simp [Sp.map_id]
  let g := (isCart_bc X _).lift f (Sp.map idC) e
  have he : g.comp' (X.bc _) _ e = f := by simp [g]
  rw [← he, pullN_comp']

  rw [pullB_comp' ℂ i (hol_pt_comp (RingHom.id_comp idC)) (hol_pt_comp (RingHom.id_comp s)),
      pullB_periodN_bc,
      ← Along.period_pullD i (RingHom.id_comp idC),
      Along.pullD_fromN]
  rfl

lemma Along.periodN_pullN {Y : Cell (SchFT B)} {t : B →+* ℂ} {σ : A →+* B}
    (h : t.comp σ = s) (f : Along Y X (Sp.map σ)) (x : X.HN i) :
    Y.periodN t i (f.pullN i x) =
      f.pullB ℂ i (hol_pt_comp h) (X.periodN s i x) := by
  have e : Sp.map t ≫ Sp.map σ = Sp.map s := by rw [← Sp.map_comp, h]
  apply ((isCart_bc Y _).bijective_pullB ℂ i (hol_pt_comp (RingHom.id_comp t))).1
  rw [pullB_periodN_bc, ← pullN_comp' _ _ s e, ← pullB_comp' _ _ _ _ _ e,
    pullB_periodN_complex]

lemma periodN_field {K : Type} [Field K] {Y : Cell (SchFT K)}
    (t : K →+* ℂ) (x : Y.HN i) :
    Y.periodN t i x = Y.period t i (Y.fromN i x) := by
  apply ((isCart_bc Y _).bijective_pullB ℂ i (hol_pt_comp (RingHom.id_comp t))).1
  rw [pullB_periodN_bc, ← Along.period_pullD i (RingHom.id_comp t), Along.pullD_fromN]
  rfl

end

section

open Matrix Module Groups

variable {n : Type} [DecidableEq n] [Fintype n]

private lemma rows_basis (U : GL n ℂ) :
    ∃ r : Basis n ℂ (n → ℂ), ∀ j, r j = U.val j := by
  let e := U.val.transpose.toLinearEquiv' ((Matrix.isUnit_transpose _).mpr U.isUnit).invertible
  refine ⟨(Pi.basisFun ℂ n).map e, fun j => ?_⟩
  rw [Basis.map_apply, Pi.basisFun_apply]
  change U.val.transpose *ᵥ _ = _
  simp
  rfl

private lemma dual_of_inv (P Q : GL n ℂ) (w : ℂ)
    (h : ∀ j k, P⁻¹.val k j = w * Q.val j k) :
    (glDual Q).val = w • P.val := by
  have e : P⁻¹.val = w • (Q.val)ᵀ := Matrix.ext (fun _ _ => h _ _)
  calc
    _ = (glDual Q).val * (P⁻¹.val * P.val) := by simp
    _ = _ := by rw [e, ← mul_assoc, Matrix.mul_smul, glDual_val,
      ← transpose_mul, Units.mul_inv, transpose_one, Matrix.smul_mul, one_mul]

variable [Comparison] [Frames.PeriodBC]

private lemma frames_of_coords
    {X : Cell (SchFT ℂ)} {i : ℤ}
    (b : X.HB (Sp.pt idC) ℚ i ≃ₗ[ℚ] (n → ℚ))
    (c : X.HB (Sp.pt idC) ℂ i ≃ₗ[ℂ] (n → ℂ))
    (hc : ∀ x k, c (X.castB _ i ℚ ℂ x) k = b x k)
    (a : n → X.HD i)
    (Q : GL n ℂ) (w : ℂ) (hw : w ≠ 0)
    (ha : ∀ j k, c (X.period idC i (a j)) k = w * Q.val j k) :
    ∃ r : X.Frames idC i n, (∀ j, a j = r.d j) ∧
      (glDual Q).val = w • r.period.val := by
  have h : IsUnit (w • Q.val) := Q.isUnit.smul (Units.mk0 w hw)
  obtain ⟨u, hu⟩ := rows_basis h.unit
  let L := LinearEquiv.ofBijective (X.period idC i)
    ((isBC_period X idC i).bijective Function.bijective_id) ≪≫ₗ c
  let r : X.Frames idC i n :=
    { b := (Pi.basisFun ℚ n).map b.symm, d := u.map L.symm }
  have hd (j) : a j = r.d j := by
    change _ = (u.map _) j
    rw [Basis.map_apply, hu, ← L.injective.eq_iff, LinearEquiv.apply_symm_apply]
    exact funext (ha j)
  have hc' : c = r.bcBasis.equivFun := by
    apply LinearEquiv.toLinearMap_injective
    apply r.bcBasis.ext
    intro j

    change c _ = r.bcBasis.equivFun _
    funext k
    rw [Basis.equivFun_self, Frames.bcBasis_apply, Frames.bc]
    rw [hc]
    by_cases e : j = k
    · simp [r, e]
    · simp [r, e, Ne.symm e]
  refine ⟨r,hd, dual_of_inv _ _ _ (fun j k => ?_)⟩
  rw [Frames.period_inv_apply, ← hd, ← ha, hc']
  rfl

lemma frames_of_periodN {X : Cell (SchFT A)} {s : A →+* ℂ} {i : ℤ}
    (b : X.HB (Sp.pt s) ℚ i ≃ₗ[ℚ] (n → ℚ))
    (c : X.HB (Sp.pt s) ℂ i ≃ₗ[ℂ] (n → ℂ))
    (hc : ∀ x k, c (X.castB _ i ℚ ℂ x) k = b x k)
    (a : n → X.HN i)
    (Q : GL n ℂ) (w : ℂ) (hw : w ≠ 0)
    (ha : ∀ j k, c (X.periodN s i (a j)) k = w * Q.val j k) :
    let Xc := X.bch (Sp.map s)
    ∃ r : Xc.Frames idC i n,
      (∀ j, Xc.fromN i ((X.bc _).pullN i (a j)) = r.d j) ∧
      (glDual Q).val = w • r.period.val := by
  intro Xc
  let e (R : Type) [Ring R] :=
    (isCart_bc X _).pullBEquiv R i (hol_pt_comp (RingHom.id_comp s))
  refine frames_of_coords ((e ℚ).symm ≪≫ₗ b) ((e ℂ).symm ≪≫ₗ c) ?_
    (fun j => Xc.fromN i ((X.bc _).pullN i (a j))) Q w hw ?_
  · intro x k
    obtain ⟨x,rfl⟩ := (e ℚ).surjective x
    have hh : Xc.castB _ i ℚ ℂ (e ℚ x) = e ℂ (X.castB _ i ℚ ℂ x) :=
      Along.postS_pullB i _ _ (algebraMap ℚ ℂ).toAddMonoidHom x

    rw [hh]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hc]
  · exact ha

end

open Betti

/-- Evaluation of a relative de Rham class as a Betti cohomology
class of a fiber. -/
def rawN (Y : SchFT A) (s : A →+* ℂ) (i : ℤ) :
    (single Y).HN i →ₛₗ[s] cohom ℂ (Y.pt (Sp.pt s)) i :=
  (singleB ..).toLinearMap.comp ((single Y).periodN s i)

variable [Comparison] {Y : SchFT A} {s : A →+* ℂ} {i : ℤ}

lemma rawN_field {K : Type} [Field K] {Y : SchFT K}
    (s : K →+* ℂ) (x : (single Y).HN i) :
    rawN Y s i x = singleB _ _ _ _ ((single Y).period s i ((single Y).fromN i x)) :=
  congrArg _ (periodN_field s x)

lemma rawN_pullN {X : SchFT B} {σ : A →+* B} {t : B →+* ℂ}
    (h : t.comp σ = s) (f : X.X ⟶ Y.X) (hf : f ≫ Y.π = X.π ≫ Sp.map σ)
    (x : (single Y).HN i) :
    rawN X t i ((Along.single _ f hf).pullN i x) =
      pullH ℂ (SFT.anAlong _ (hol_pt_comp h) f hf) i (rawN Y s i x) := by
  change singleB _ ℂ i X ((single X).periodN t i _) = _
  rw [Along.periodN_pullN h, Along.singleB_pullB]
  rfl

lemma rawN_pullN_cart {X : SchFT B} {σ : A →+* B} {t : B →+* ℂ}
    (h : t.comp σ = s) (f : SFT.Cart (Sp.map σ) X Y) (x : (single Y).HN i) :
    rawN X t i ((Along.singleCart f).pullN i x) =
      pullH ℂ (f.an (hol_pt_comp h)) i (rawN Y s i x) := by
  change singleB _ ℂ i X ((single X).periodN t i _) = _
  rw [Along.periodN_pullN h, Along.singleB_pullB_cart]
  rfl

lemma rawN_bijective_complex (X : SchFT ℂ) [Smooth X.π] (i : ℤ) :
    Function.Bijective (rawN X idC i) := by
  rw [show ⇑(rawN X idC i) = _ from funext (rawN_field idC)]
  exact (singleB _ ℂ i X).bijective.comp
    (((isBC_period (single X) idC i).bijective Function.bijective_id).comp
      (fromN_bijective _ idC (fun _ => ‹Smooth X.π›) i))

lemma span_rawN {X : SchFT ℂ} [Smooth X.π] (f : SFT.Cart (Sp.map s) X Y)
    (h : Submodule.span ℂ (Set.range ((Along.singleCart f).pullN i)) = ⊤) :
    Submodule.span ℂ (Set.range (rawN Y s i)) = ⊤ := by
  apply eq_top_iff.mpr
  intro x _
  let e := RingHom.id_comp s
  let B := LinearEquiv.ofBijective _
    (pullH_bijective ℂ _ (f.isHomeomorph_an (hol_pt_comp e)) i)
  obtain ⟨y,hy⟩ := (rawN_bijective_complex X i).2 (B x)
  let L := B.symm.toLinearMap.comp (rawN X idC i)
  have eq : L y = x := by
    change B.symm (rawN X idC i y) = _
    rw [hy, LinearEquiv.symm_apply_apply]
  rw [← eq]
  rw [← Submodule.mem_comap]
  refine Submodule.span_le.mpr ?_ (by rw [h]; trivial)
  rintro _ ⟨w,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  apply Submodule.subset_span
  refine ⟨w, ?_⟩
  apply B.injective
  change B _ = B (B.symm _)
  rw [LinearEquiv.apply_symm_apply]
  exact (rawN_pullN_cart e f w).symm

end OAI.NumberTheory.Transcendence.Cell
