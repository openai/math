module

public import OAI.NumberTheory.ShaFiniteness.Jets.Packet

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Packet

open OAI.NumberTheory.RankCircuits.EC FF Jet Divisor Classical Module
open scoped Matrix

variable {E : Geo} {d j k : ℕ} [NeZero d] (H : Packet E d j)
  {P Q : Pt} {f : FF E} {R : Type*} [CommRing R] [Algebra ℂ R]

def transfer (A : Read E P R) : Block d j R :=
  Matrix.of fun x y => A.obs d j (H.column y) x

def center (P : Pt) : Block d j ℂ := H.transfer (Read.here E P)

lemma transfer_apply (A : Read E P R) (x y) :
    H.transfer A x y = A.obs d j (H.column y) x := rfl

lemma center_apply (P) (x y) :
    H.center P x y = cf x.2 ((taylorAt E j (P + x.1.val)).get (H.column y)) :=
  Read.obs_here _ _

lemma transfer_constantAt :
    H.transfer (Read.constantAt E P R) = (H.center P).map (algebraMap ℂ R) := by
  ext; rw [transfer_apply, Read.obs_constant]; rfl

/-- Transfer entries as functions in the displacement point. -/
def function (x y : Coord d j) := cf x.2 (moving j (shift x.1.val (H.column y)))

lemma function_reg (h : H.Clear P) (x y) : (H.function x y).Reg P :=
  moving_reg _ ((H.regular_grid h (H.column_fits y)).shift _)

lemma transfer_eq (h : H.Clear P) (A : Read E P R) (x y) :
    H.transfer A x y = A.get (H.function x y) :=
  A.cf_move ((H.regular_grid h (H.column_fits y)).shift _) _

lemma function_eval (h : H.Clear P) (x y) :
    (H.function x y).eval P = H.center P x y :=
  (H.transfer_eq h (Read.here E P) x y).symm

lemma transfer_post (h : H.Clear P) {S : Type*} [CommRing S] [Algebra ℂ S]
    (A : Read E P R) (l : R →ₐ[ℂ] S) :
    H.transfer (A.post l) = (H.transfer A).map l := by
  ext; simp [transfer_eq H h]

lemma transfer_zero_coeff [NeZero k] (A : Read E P (Jet k ℂ)) (x y) :
    cf 0 (H.transfer A x y) = H.center P x y := by
  rw [transfer_apply, Read.obs, Read.cf_eval_move, taylor_shift, center_apply]

lemma center_grid (t : Grid d) (x y : Coord d j) :
    H.center t.val x y = if (x.1+t, x.2) = y then 1 else 0 := by
  rw [center_apply, add_comm]
  exact (input_apply (H.column y) (x.1+t, x.2)).symm.trans (by
    rw [input_column, Pi.single_apply])

@[simp] lemma center_zero : H.center 0 = 1 := by
  ext x y
  simpa [Matrix.one_apply] using H.center_grid 0 x y

lemma action (h : H.Clear P) (A : Read E P R) (hf : f.Fits H.poles) :
    H.transfer A *ᵥ (algebraMap ℂ R ∘ input d j f) = A.obs d j f := by
  let L := (H.observe h A).comp H.encode.symm.toLinearMap
  have hcol (y) (x) : L (Pi.single y 1) x = H.transfer A x y := rfl
  have hv : L (input d j f) = A.obs d j f := by
    rw [← H.encode_apply ⟨f,hf⟩]
    change H.observe h A (H.encode.symm _) = _
    rw [LinearEquiv.symm_apply_apply]; rfl
  rw [← hv]
  generalize input d j f = v
  conv_rhs =>
    rw [show v = ∑ y, v y • Pi.single y (1:ℂ) by ext; simp [Pi.single_apply], map_sum]
  ext x
  rw [Matrix.mulVec, dotProduct, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, Pi.smul_apply, hcol, Algebra.smul_def, mul_comm]; rfl

lemma shift_column (y) (P) :
    input d j (shift P (H.column y)) = (H.center P).col y := by
  funext x; rw [input_apply, taylor_shift, add_comm]
  exact (H.center_apply P x y).symm

/-- Composition of transfers, shifting the pole. -/
lemma slide_transfer {T} (h : H.Safe P) (A : Read E Q R) (he : P + Q = T)
    (hc : H.Clear T) :
    (H.slide h).transfer A * ((H.center P).map (algebraMap ℂ R)) =
      H.transfer (A.atPoint T) := by
  have hc' : (H.slide h).Clear Q := by rwa [slide_clear, he]
  ext x y
  rw [Matrix.mul_apply, transfer_apply H, Read.obs_atPoint, show T-Q = P by simp [← he]]
  have hh := (H.slide h).action hc' A (H.slide_fits h (H.column_fits y))
  rw [shift_column] at hh
  simpa only [Matrix.mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, Matrix.col_apply] using
    congrFun hh x

lemma slide_back (h : H.Safe P) :
    (H.slide h).center (-P) * H.center P = 1 := by
  have hh := H.slide_transfer h (Read.here E (-P)) (add_neg_cancel _) H.clear0
  have he : (Read.here E (-P)).atPoint 0 = Read.here E 0 := by
    ext; simp [Read.atPoint_get]
  rw [he, ← center, ← center, center_zero] at hh
  exact hh

lemma center_unit (h : H.Safe P) : IsUnit (H.center P) :=
  IsUnit.of_mul_eq_one_right _ (H.slide_back h)


lemma transfer_unit (h : H.Safe P) (A : Read E P (Jet k ℂ)) :
    IsUnit (H.transfer A) := by
  rcases eq_zero_or_neZero k with rfl | hk
  · have he : H.transfer A = 1 := by ext _ _ i; exact Fin.elim0 i
    rw [he]; exact isUnit_one
  have he : (augmentation k).mapMatrix (H.transfer A) = H.center P := by
    ext x y
    change augmentation k (H.transfer A x y) = _
    rw [augmentation_eq, transfer_zero_coeff]
  rw [Matrix.isUnit_iff_isUnit_det, Jet.unit, ← augmentation_eq, RingHom.map_det,
    he, ← Matrix.isUnit_iff_isUnit_det]
  exact H.center_unit h

namespace Based

variable {K : Amb} {H}

lemma function (h : H.Based K) (x y) : (H.function x y).Based K :=
  ((h.column y).shift (h.grid x.1)).moving_cf _

lemma center (h : H.Based K) (hP : P ∈ Defined E K) (x y) :
    H.center P x y ∈ K := by
  rw [center_apply]
  exact ((Chart.based_std ((Defined E K).add_mem hP (h.grid x.1))).jet j).get (h.column y) _

lemma transfer (h : H.Based K) {A : Read E P (Jet k ℂ)} (ha : A.Based K) (x y) :
    (H.transfer A x y).Based K :=
  ha.move ((h.column y).shift (h.grid x.1)) x.2

end Based

/-- Change of poles. To change from one pole divisor to another,
use multiplication by a function `r` whose divisor witnesses
equivalence up to an auxiliary correction `D`. The cost is rank
at most the degree of that correction (indeed we get a factorization
over the coefficient ring of the displacement). -/
theorem move_poles (G : Packet E d j) (hc : H.Clear P) (hc' : G.Clear P)
    (A : Read E P R) {D : Divisor} (hd : 0 ≤ D) {r : FF E}
    (hr : r.Fits (G.poles - H.poles + D))
    (h0 : RegularGrid d 0 r) (hP : UnitGrid d P r) :
    Thin (degree D).toNat
      (H.transfer A - A.mult d j r⁻¹ * G.transfer A *
        (Read.constantAt E 0 R).mult d j r) := by
  let i := Submodule.inclusion (space_mono (E := E) (sub_le_self H.poles hd))
  refine thin_of_kernel _ (H.encode.toLinearMap.comp i)
    (H.encode.injective.comp (Submodule.inclusion_injective _)) ?_ ?_
  · have h := degree_le_finrank E (H.poles - D)
    rw [map_sub, poles_degree] at h
    have : (Fintype.card (Coord d j) : ℤ) = j * (d : ℤ)^2 := by
      rw [card_coord]; norm_cast
    omega
  intro x
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, encode_apply]
  let f := x.val
  have hf : f.Fits H.poles := (i x).property
  have hg : (r*f).Fits G.poles := (hr.mul (space_fits x)).mono (by apply le_of_eq; abel)
  change _ *ᵥ (algebraMap ℂ R ∘ input d j f) = _
  have he (g) :
      (Read.constantAt E 0 R).obs d j g = algebraMap ℂ R ∘ input d j g :=
    Read.obs_constant _
  rw [Matrix.sub_mulVec, sub_eq_zero, H.action hc A hf,
    ← Matrix.mulVec_mulVec, ← he,
    ← Read.obs_mul _ h0 (H.regular_grid H.clear0 hf), he,
    ← Matrix.mulVec_mulVec, G.action hc' A hg,
    ← A.obs_mul hP.inv.regular (G.regular_grid hc' hg), inv_mul_cancel_left₀ hP.ne]

end OAI.NumberTheory.ShaFiniteness.Jets.Packet
