module

public import OAI.NumberTheory.Langlands.Witt.MFBasic
public import OAI.NumberTheory.Langlands.Witt.FrameFunctor
import Mathlib.Topology.Algebra.UniformRing

/-!
# Functoriality of the meromorphic frame ring
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Witt.MF

open ArithmeticGeometry.Langlands
open scoped Bounded.SupNorm
open Topology

variable {p : ℕ} [Fact p.Prime]
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormOneClass R]
  [NormPowClass R] [CharP R p] [PerfectRing R p]

local notation "L" => Laurent p (unitBall R)
local notation "J" => Laurent.bracket p R
local notation "A" => WittVector p (unitBall R)
local notation "F" => Frame p R
local notation "I" => Frame.ideal p R
local notation "B" => Bounded p R
variable {S : Type*} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [NormPowClass S] [CharP S p] [PerfectRing S p]
variable {T : Type*} [NormedCommRing T] [IsUltrametricDist T] [NormOneClass T]
  [NormPowClass T] [CharP T p] [PerfectRing T p]

section transport
variable {c : ℝ} (hc : 0 < c) (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖^c)

private lemma uc :
    UniformContinuous (ofBounded.comp (Bounded.transport p hc f hf).toRingHom) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  refine ⟨ε ^ c⁻¹, Real.rpow_pos_of_pos hε _, fun {x y} hxy => ?_⟩
  rw [dist_eq_norm] at hxy
  rw [dist_eq_norm, ← map_sub, RingHom.comp_apply, norm_ofBounded]
  refine (Bounded.norm_transport_le hc f hf (x - y)).trans_lt ?_
  simpa only [Real.rpow_inv_rpow hε.le hc.ne'] using
    Real.rpow_lt_rpow (norm_nonneg _) hxy hc

variable (p) in
/-- Functoriality in a map scaling depths. -/
public def transport : MF p R →+* MF p S :=
  IsDenseInducing.extendRingHom isometry_ofBounded.isUniformInducing denseRange_ofBounded
    (uc hc f hf)

public lemma transport_ofBounded (x : B) :
    transport p hc f hf (ofBounded x) = ofBounded (Bounded.transport p hc f hf x) :=
  (isometry_ofBounded.isUniformInducing.isDenseInducing denseRange_ofBounded).extend_eq
    (uc hc f hf).continuous _

public lemma continuous_transport : Continuous (transport p hc f hf) :=
  (uniformContinuous_uniformly_extend isometry_ofBounded.isUniformInducing denseRange_ofBounded
    (uc hc f hf)).continuous

public lemma norm_transport_le (x : MF p R) : ‖transport p hc f hf x‖ ≤ ‖x‖^c := by
  induction x using denseRange_ofBounded.induction_on with
  | hp =>
    exact isClosed_le (continuous_transport hc f hf).norm
      (continuous_norm.rpow_const fun _ => .inr hc.le)
  | ih x =>
    rw [transport_ofBounded, norm_ofBounded, norm_ofBounded]
    exact Bounded.norm_transport_le ..

end transport

@[expose] public section

section map
variable (f : R →+* S) (hf : ∀ x, ‖f x‖ ≤ ‖x‖)

variable (p) in
/-- Functoriality in a contraction. -/
def map : MF p R →+* MF p S :=
  transport p zero_lt_one f (Transport.one f hf)

lemma map_ofBounded (x : B) :
    map p f hf (ofBounded x) = ofBounded (Bounded.map p f hf x) :=
  transport_ofBounded ..

lemma map_ofWB (x : WB p R) :
    map p f hf (ofWB x) = ofWB (WB.map p f hf x) := by
  rw [ofWB_eq, map_ofBounded, ofWB_eq, WB.toBounded_map]

lemma map_teich (x : R) : map p f hf (teich p x) = teich p (f x) := by
  rw [← ofBounded_teich, map_ofBounded, Bounded.map_teich, ofBounded_teich]

lemma continuous_map : Continuous (map p f hf) :=
  continuous_transport ..

lemma norm_map_le (x : MF p R) : ‖map p f hf x‖ ≤ ‖x‖ := by
  simpa only [map, Real.rpow_one] using norm_transport_le zero_lt_one f (Transport.one f hf) x

lemma map_id (x : MF p R) : map p (RingHom.id R) (fun _ => le_rfl) x = x := by
  induction x using denseRange_ofBounded.induction_on with
  | hp => exact isClosed_eq (continuous_map _ _) continuous_id
  | ih x => rw [map_ofBounded, Bounded.map_id]

lemma map_comp (g : S →+* T) (hg : ∀ x, ‖g x‖ ≤ ‖x‖) (x : MF p R) :
    map p (g.comp f) (fun x => (hg _).trans (hf x)) x = map p g hg (map p f hf x) := by
  induction x using denseRange_ofBounded.induction_on with
  | hp => exact isClosed_eq (continuous_map _ _) ((continuous_map _ _).comp (continuous_map _ _))
  | ih x => rw [map_ofBounded, map_ofBounded, map_ofBounded, Bounded.map_comp f hf g hg]

lemma map_of (x : F) :
    map p f hf (of x) =
      of (Frame.map (unitBall.map f hf) (.of_le (fun _ => hf _)) x) := by
  let h : DepthBound p (unitBall.map f hf) 1 := .of_le (fun _ => hf _)
  apply sub_eq_zero.mp; apply eq_zero_of_forall_deep (p := p)
  intro s
  obtain ⟨a,ha⟩ := x.approx s
  have h₁ := (deep_of.mpr ha).of_norm_le (norm_map_le f hf _)
  have h₂ := deep_of.mpr (Frame.map_ideal h ha)
  rw [map_sub, map_sub, of_of, map_ofBounded, Bounded.map_of] at h₁
  rw [one_mul, map_sub, Frame.map_of, map_sub, of_of] at h₂
  exact h₁.trans h₂.symm

end map

lemma norm_le_of_map {ι : Type*} (f : ι → (R →+* S)) (hf : ∀ i x, ‖f i x‖ ≤ ‖x‖)
    (h : ∀ x b, (∀ i, ‖f i x‖ ≤ b) → ‖x‖ ≤ b)
    (x : MF p R) (b : ℝ) (hx : ∀ i, ‖map p (f i) (hf i) x‖ ≤ b) :
    ‖x‖ ≤ b := by
  have hb : 0 ≤ b := by
    have : Nonempty ι := by
      by_contra hi
      simpa [not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)] using
        h 1 0 (fun i => (hi ⟨i⟩).elim)
    exact (norm_nonneg _).trans (hx this.some)
  apply le_of_forall_gt_imp_ge_of_dense
  intro d hd
  obtain ⟨y,hy⟩ := denseRange_ofBounded.exists_dist_lt x (hb.trans_lt hd)
  rw [dist_eq_norm] at hy
  have hy' : ‖y‖ ≤ d := by
    apply Bounded.norm_le_of_map f hf h
    intro i
    rw [← norm_ofBounded, ← map_ofBounded]
    have hi := (norm_map_le (f i) (hf i) _).trans hy.le
    rw [map_sub, norm_sub_rev] at hi
    simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le hi ((hx i).trans hd.le))
  rw [← norm_ofBounded] at hy'
  simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max _ _).trans
    (max_le hy.le hy')

section frob

local notation "f" => transport p (Transport.pos p) _ (Transport.fwd p R)
local notation "g" => transport p (inv_pos.mpr (Transport.pos p)) _ (Transport.bwd p R)

/-- Witt Frobenius. -/
def frob : MF p R ≃+* MF p R :=
  RingEquiv.ofRingHom f g
    (RingHom.ext fun x => by
      change f (g x) = x
      induction x using denseRange_ofBounded.induction_on with
      | hp =>
        exact isClosed_eq ((continuous_transport ..).comp (continuous_transport ..)) continuous_id
      | ih x =>
        rw [transport_ofBounded, transport_ofBounded]
        exact congrArg _ (Bounded.frob.apply_symm_apply x))
    (RingHom.ext fun x => by
      change g (f x) = x
      induction x using denseRange_ofBounded.induction_on with
      | hp =>
        exact isClosed_eq ((continuous_transport ..).comp (continuous_transport ..)) continuous_id
      | ih x =>
        rw [transport_ofBounded, transport_ofBounded]
        exact congrArg _ (Bounded.frob.symm_apply_apply x))

end frob

lemma frob_ofBounded (x : B) : frob (ofBounded x) = ofBounded (Bounded.frob x) :=
  transport_ofBounded (Transport.pos p) _ (Transport.fwd p R) x

lemma frob_ofWB (x : WB p R) : frob (ofWB x) = ofWB (WB.frob x) := by
  rw [ofWB_eq, frob_ofBounded, ofWB_eq, WB.toBounded_frob]

@[simp] lemma frob_teich (x : R) : frob (teich p x) = teich p (x^p) := by
  rw [← ofBounded_teich, frob_ofBounded, Bounded.frob_teich, ofBounded_teich]

lemma continuous_frob : Continuous (frob : MF p R ≃+* MF p R) :=
  continuous_transport (Transport.pos p) _ (Transport.fwd p R)

@[simp] lemma norm_frob (x : MF p R) : ‖frob x‖ = ‖x‖^p := by
  induction x using denseRange_ofBounded.induction_on with
  | hp => exact isClosed_eq continuous_frob.norm (continuous_norm.pow p)
  | ih x => rw [frob_ofBounded, norm_ofBounded, norm_ofBounded, Bounded.norm_frob]

lemma deep_frob {x : MF p R} {s : ℝ} (h : Deep p x s) : Deep p (frob x) (p * s) := by
  rw [Deep, norm_frob, pRad, mul_comm, ← neg_mul,
    Real.rpow_mul_natCast (Nat.cast_nonneg p)]
  exact pow_le_pow_left₀ (norm_nonneg _) h _

lemma frob_of (x : F) : frob (of x) = of (Frame.frob x) := by
  apply sub_eq_zero.mp; apply eq_zero_of_forall_deep (p := p)
  intro s
  obtain ⟨a,ha⟩ := x.approx (s / p)
  have h₁ := deep_frob (deep_of.mpr ha)
  have h₂ := deep_of.mpr (Frame.frob_mem_ideal.mpr ha)
  rw [map_sub, map_sub, of_of, frob_ofBounded, Bounded.frob_of] at h₁
  rw [map_sub, Frame.frob_of, map_sub, of_of] at h₂
  simpa only [mul_div_cancel₀ s (Transport.pos p).ne'] using h₁.trans h₂.symm

lemma map_frob (f : R →+* S) (hf) (x : MF p R) :
    map p f hf (frob x) = frob (map p f hf x) := by
  induction x using denseRange_ofBounded.induction_on with
  | hp =>
    exact isClosed_eq ((continuous_map _ _).comp continuous_frob)
      (continuous_frob.comp (continuous_map _ _))
  | ih x => rw [frob_ofBounded, map_ofBounded, map_ofBounded, frob_ofBounded, Bounded.map_frob]

end
end OAI.NumberTheory.Langlands.Witt.MF
