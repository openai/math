module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North


open scoped Matrix

section mat

variable {A B : Type*} [CommRing A] [CommRing B]

def turn (u : (Mat A)ˣ) : Mat A ≃ₐ[A] Mat A :=
  MulSemiringAction.toAlgEquiv A _ (ConjAct.toConjAct u)

def turnMap (f : A →+* B) : (Mat A)ˣ →* (Mat B)ˣ :=
  Units.map f.mapMatrix.toMonoidHom

lemma turnMap_val (f : A →+* B) (u : (Mat A)ˣ) :
    (turnMap f u).val = f.mapMatrix u.val := rfl

variable (u : (Mat A)ˣ)

lemma turn_def (x : Mat A) : turn u x = u.val * x * (u⁻¹).val := rfl

lemma turn_mul (v : (Mat A)ˣ) (x : Mat A) :
    turn (u*v) x = turn u (turn v x) := by
  simp only [turn_def, mul_inv_rev, Units.val_mul, mul_assoc]

lemma turn_one (x : Mat A) : turn 1 x = x := by simp [turn_def]

lemma turn_inv (x : Mat A) : turn u⁻¹ (turn u x) = x := by
  rw [← turn_mul, inv_mul_cancel, turn_one]

lemma turn_det (x : Mat A) : (turn u x).det = x.det := Matrix.det_units_conj u x
lemma turn_trace (x : Mat A) : (turn u x).trace = x.trace := Matrix.trace_units_conj u x

lemma turn_continuous [TopologicalSpace A] [IsTopologicalRing A] : Continuous (turn u) :=
  (continuous_const.mul continuous_id).mul continuous_const

lemma map_turn (f : A →+* B) (x : Mat A) :
    f.mapMatrix (turn u x) = turn (turnMap f u) (f.mapMatrix x) := by
  rw [turn_def, turn_def, ← map_inv, map_mul, map_mul, turnMap_val, turnMap_val]

lemma turn_slide (x : Mat A) : turn u x * u.val = u.val * x := by
  rw [turn_def, mul_assoc, Units.inv_mul, mul_one]

lemma turn_eq (x y : Mat A) : turn u x = y ↔ u.val * x = y * u.val := by
  rw [← turn_slide, Units.mul_left_inj]

lemma turn_eq_one (x : Mat A) : turn u x = 1 ↔ x = 1 :=
  map_eq_one_iff _ (turn u).injective

lemma turn_eq_scalar (x : Mat A) (a : A) :
    turn u x = a • 1 ↔ x = a • 1 := by
  rw [← (turn u).injective.eq_iff (a := x), map_smul, map_one]

lemma turn_span (s : Set (Mat A)) :
    Submodule.span A (turn u '' s) = ⊤ ↔ Submodule.span A s = ⊤ := by
  change Submodule.span A ((turn u).toLinearEquiv.toLinearMap '' s) = ⊤ ↔ _
  rw [Submodule.span_image, Submodule.map_eq_top_iff]

end mat

variable {p q : Nat.Primes} {G : Type} [Group G] [TopologicalSpace G] {χ : G →* ℤ_[p]ˣ}

namespace Resid

variable (r : Resid χ) (u : (Mat (ZMod p))ˣ)

def tilt : Resid χ where
  rho := (turn u).toMonoidHom.comp r.rho
  continuous := (turn_continuous u).comp r.continuous
  det g := (turn_det u _).trans (r.det g)

lemma tilt_rho (g : G) : (r.tilt u).rho g = turn u (r.rho g) := rfl

lemma tilt_tr (g : G) : (r.tilt u).tr g = r.tr g := turn_trace u _

lemma tilt_one : r.tilt 1 = r := ext fun _ => turn_one _

lemma tilt_mul (v : (Mat (ZMod p))ˣ) : r.tilt (u*v) = (r.tilt v).tilt u :=
  ext fun _ => turn_mul u v _

lemma tilt_inv : (r.tilt u).tilt u⁻¹ = r := ext fun _ => turn_inv u _

lemma tilt_irred : (r.tilt u).Irred ↔ r.Irred := by
  change Submodule.span (ZMod p) (Set.range (turn u ∘ r.rho)) = ⊤ ↔ _
  rw [Set.range_comp, turn_span]
  rfl

end Resid

namespace LRes

variable (r : LRes p q) (u : (Mat (ZMod p))ˣ)

lemma tilt_ur : Ur (r.tilt u) ↔ r.Ur := by
  simp only [Ur, Resid.tilt_rho, turn_eq_one]

lemma tilt_tame : Tame (r.tilt u) ↔ r.Tame := by
  simp only [Tame, Resid.tilt_rho, turn_eq_one]

lemma tilt_scalarI : ScalarI (r.tilt u) ↔ r.ScalarI := by
  simp only [ScalarI, Resid.tilt_rho, turn_eq_scalar]

lemma tilt_scalarW : ScalarW (r.tilt u) ↔ r.ScalarW := by
  simp only [ScalarW, Resid.tilt_rho, turn_eq_scalar]

lemma tilt_mild : Mild (r.tilt u) ↔ r.Mild := by
  simp only [Mild, tilt_scalarW, tilt_tame, Resid.tilt_tr]

end LRes

namespace GRes

variable (r : GRes p) (u : (Mat (ZMod p))ˣ)

lemma tilt_here (q : Nat.Primes) : here (r.tilt u) q = (r.here q).tilt u :=
  Resid.ext fun _ => rfl

lemma tilt_adequate : Adequate (r.tilt u) ↔ r.Adequate := by
  change Submodule.span (ZMod p) ((turn u ∘ r.rho) '' _) = ⊤ ↔ _
  rw [Set.image_comp, turn_span]
  rfl

lemma tilt_mild : Mild (r.tilt u) ↔ r.Mild := by
  simp only [Mild, tilt_here, LRes.tilt_mild]

end GRes

/-- Reduction on bases. -/
def baseRed (p : Nat.Primes) : (Mat ℤ_[p])ˣ →* (Mat (ZMod p))ˣ :=
  turnMap PadicInt.toZMod

lemma baseRed_val (u : (Mat ℤ_[p])ˣ) :
    (baseRed p u).val = PadicInt.toZMod.mapMatrix u.val := rfl

lemma mat_unit (m : Mat ℤ_[p]) :
    IsUnit m ↔ IsUnit (PadicInt.toZMod.mapMatrix m) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    padic_unit_iff, RingHom.map_det, isUnit_iff_ne_zero]

def matLift (m : Mat (ZMod p)) : Mat ℤ_[p] :=
  m.map fun a => (a.val : ℤ_[p])

lemma matLift_red (m : Mat (ZMod p)) :
    PadicInt.toZMod.mapMatrix (matLift m) = m := by
  apply Matrix.ext
  intro i j
  change PadicInt.toZMod ((m i j).val : ℤ_[p]) = _
  rw [map_natCast, ZMod.natCast_zmod_val]

lemma baseRed_surjective (p : Nat.Primes) : Function.Surjective (baseRed p) := by
  intro u
  have h : IsUnit (matLift u.val) := by rw [mat_unit, matLift_red]; exact u.isUnit
  exact ⟨h.unit, Units.ext (matLift_red _)⟩

namespace GRep

variable (V : GRep p) (u : (Mat ℤ_[p])ˣ)

def tilt : GRep p where
  rho := (turn u).toMonoidHom.comp V.rho
  continuous := (turn_continuous u).comp V.continuous
  det g := (turn_det u _).trans (V.det g)

lemma tilt_rho (g : GQ) : (V.tilt u).rho g = turn u (V.rho g) := rfl

lemma tilt_tr (g : GQ) : (V.tilt u).tr g = V.tr g := turn_trace u _

lemma tilt_one : V.tilt 1 = V := ext fun _ => turn_one _

lemma tilt_mul (v : (Mat ℤ_[p])ˣ) : V.tilt (u*v) = (V.tilt v).tilt u :=
  ext fun _ => turn_mul u v _

lemma tilt_inv : (V.tilt u).tilt u⁻¹ = V := ext fun _ => turn_inv u _

lemma tilt_bar : (V.tilt u).bar = V.bar.tilt (baseRed p u) :=
  Resid.ext fun _ => map_turn u PadicInt.toZMod _

lemma tilt_ur (q : Nat.Primes) : (V.tilt u).Ur q ↔ V.Ur q := by
  simp only [Ur, tilt_rho, turn_eq_one]

lemma tilt_tame (q : Nat.Primes) : (V.tilt u).Tame q ↔ V.Tame q := by
  simp only [Tame, tilt_rho, turn_eq_one]

lemma tilt_finiteAt (q : Nat.Primes) : (V.tilt u).FiniteAt q ↔ V.FiniteAt q := by
  change (Set.range (turn u ∘ (fun g : inertia q => V.rho (loc q g)))).Finite ↔ _
  rw [Set.range_comp]
  exact Set.finite_image_iff (turn u).injective.injOn

lemma HasInv.tilt {V : GRep p} (h : V.HasInv q) : (V.tilt u).HasInv q := by
  rcases h with ⟨v, hv, e⟩
  refine ⟨u.val *ᵥ v, fun hz => hv ?_, fun g hg => ?_⟩
  · rw [← Matrix.one_mulVec v, ← Units.inv_mul u, ← Matrix.mulVec_mulVec, hz, Matrix.mulVec_zero]
  · rw [tilt_rho, Matrix.mulVec_mulVec, turn_slide, ← Matrix.mulVec_mulVec, e g hg]

lemma tilt_hasInv (q : Nat.Primes) : (V.tilt u).HasInv q ↔ V.HasInv q :=
  ⟨fun h => by simpa only [tilt_inv] using h.tilt u⁻¹, fun h => h.tilt u⟩

end GRep

end OAI.NumberTheory.RankCircuits.XL.Gal
