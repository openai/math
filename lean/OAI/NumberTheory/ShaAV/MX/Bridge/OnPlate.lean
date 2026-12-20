module

public import OAI.NumberTheory.ShaAV.MX.Bridge.Plate
public import OAI.NumberTheory.ShaAV.MX.ConeInf
public import OAI.NumberTheory.ShaAV.Metric.API
import OAI.NumberTheory.ShaAV.Metric.Aff

/-!
# Recording projective coordinates near a good finite place

Say a family of points or arcs is recorded if scaled coordinates
belong to our recording ring, with sup normalization at an anchor.
Equivalently, all affine ratios with denominator a peak at the anchor
are well-defined and recorded.

This gives a convenient way to check integrality under group
operations. By the metric laws ensuring correct normalization of
homogeneous evaluations, there is no loss even with arbitrary
translations and unbounded iteration.
-/

@[expose] public section
noncomputable section
namespace SAV.MX.Bridge

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.ShaFiniteness.Jets.Record OAI.NumberTheory.RankCircuits EC Cone

variable {I R : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
variable {p : Nat.Primes} {X : AV}

/-- Recorded on a plate, anchored at `o`. -/
def On (e : ℂ ≃+* Cp p) (P : Subring (I → R)) (o : I) (a : I → X.Inf R) : Prop :=
  ∃ r : I → R, (World.fin e).v (Aug.res (r o)) = X.weight (.fin e) (a o).base ∧
    ∀ j, (fun i => r i * (a i).coord j) ∈ P

lemma lift_aff (x : X) (j k : X.ι) :
    (X.lift x : X.Inf R).aff j k = algebraMap ℂ R (X.aff x j k) := by
  rw [PV.lift, PV.Inf.map_aff]
  exact congrArg (algebraMap ℂ R) ((X.liftComplex x).res_aff j k)

variable {e : ℂ ≃+* Cp p} {P : Subring (I → R)} {o : I} {a b : I → X.Inf R}

lemma On.map {S : Type*} [CommRing S] [Algebra ℂ S] [Aug S] {Q : Subring (I → S)}
    (ha : On e P o a) (f : R →ₐ[ℂ] S) (hf : ∀ x ∈ P, (fun i => f (x i)) ∈ Q) :
    On e Q o (fun i => (a i).map f) := by
  obtain ⟨r, hr, h⟩ := ha
  exact ⟨fun i => f (r i), by simpa, fun j => by simpa using hf _ (h j)⟩

local notation "w" => World.fin e

variable [MetricKit] [X.Standard] [X.Algebraic] (hs : X.slack (.fin e) = 1)
include hs

lemma On.of_aff {j : X.ι} (hj : X.Peak w (a o).base j)
    (h : ∀ k, (fun i => (a i).aff j k) ∈ P) :
    On e P o a := by
  refine ⟨fun i => Ring.inverse ((a i).coord j), ?_, fun k => ?_⟩
  · rw [Aug.res_inverse, PV.Inf.reduce, map_inv₀, hj.eq, X.weight_eq hs]
  · simpa only [PV.Inf.aff, mul_comm] using h k

variable {K : Amb} (hp : Plate K e P)
include hp

lemma On.aff (ha : On e P o a) {j : X.ι} (hj : X.Peak w (a o).base j) :
    (∀ i, X.coord (a i).base j ≠ 0) ∧ ∀ k, (fun i => (a i).aff j k) ∈ P := by
  obtain ⟨r, hr, h⟩ := ha
  have hu : 1 ≤ (w).v (Aug.res (r o * (a o).coord j)) := by
    rw [map_mul, map_mul, PV.Inf.reduce, hr, hj.eq, X.weight_eq hs,
      inv_mul_cancel₀ (X.size_pos ..).ne']
  have hd (i) : X.coord (a i).base j ≠ 0 := by
    simpa [Aug.isUnit_iff] using (IsUnit.mul_iff.mp (hp.unit_each (h j) o hu i)).2
  refine ⟨hd, fun k => hp.div (h j) ?_ o hu⟩
  simp only [mul_assoc, mul_comm ((a _).coord _) ((a _).aff _ _),
    fun i => (a i).aff_mul_coord (hd i)]
  exact h k

lemma On.const {x : X} (hx : X.Rat K x) : On e P o (fun _ => X.lift x) := by
  obtain ⟨j, hj⟩ := X.exists_peak w x
  refine .of_aff hs hj (fun k => ?_)
  rw [lift_aff]
  exact hp.const ⟨K.div_mem (hx k) (hx j), hj.aff_le k⟩

variable (hX : X.Defined K)
include hX

lemma On.add (ha : On e P o a) (hb : On e P o b) :
    On e P o (fun i => a i + b i) := by
  obtain ⟨r, hr, h⟩ := ha
  obtain ⟨s, hs', h'⟩ := hb
  obtain ⟨j, hj⟩ := X.exists_peak w ((a o).base - (b o).base)
  refine ⟨fun i => (a i).para (b i) * (r i * s i)^2 * (a i - b i).coord j, ?_, ?_⟩
  · simp only [map_mul, map_pow, PV.Inf.res_para, PV.Inf.reduce,
      PV.Inf.base_sub, PV.Inf.base_add, hr, hs', hj.eq]
    rw [mul_pow, ← mul_assoc ((w).v _), X.weight_para, mul_assoc,
      X.weight_eq hs (_ - _), inv_mul_cancel₀ (X.size_pos ..).ne', mul_one]
  · intro k
    have : (fun i => pair X (r i • (a i).coord) (s i • (b i).coord) k j) ∈ P :=
      pi_aeval_mem (fun d => hp.const ⟨hX.addPoly_coeff_mem ..,
        (X.addPoly_coeff_le w _ _ _).trans_eq hs⟩)
        (fun _ => mul_mem (h _) (h' _))
    simpa only [pair_smul, pair_coord, mul_comm, mul_left_comm, mul_assoc] using this

lemma Plate.iter_mem {u : I → X.ι → R} (hu : ∀ j, (fun i => u i j) ∈ P)
    (l : ℕ) : ∀ j, (fun i => iter X l (u i) j) ∈ P := by
  induction l with
  | zero => exact hu
  | succ l ih =>
    intro j
    simp only [iter_succ]
    exact pi_aeval_mem (fun d => hp.const ⟨hX.dup_coeff_mem ..,
      (X.dup_coeff_le w _ _).trans_eq hs⟩) ih

end SAV.MX.Bridge
