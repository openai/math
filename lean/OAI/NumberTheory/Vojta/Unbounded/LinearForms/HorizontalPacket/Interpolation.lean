module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Frames
import OAI.NumberTheory.ABC.Decoder.PacketCartier
import all OAI.NumberTheory.ABC.Decoder.PacketLine
import OAI.NumberTheory.ABC.Decoder.Parameter

/-!
# Interpolation on horizontal curves

The orbit data supply a polynomial path anchored at a chosen Witt parameter on the
curve, with degree control in the Carnot grading and changes of increment
controlled for small weight. Extracting an increment coefficient thus gives
a polynomial section with Taylor coefficients landing in enlarged packets.
We finally lower its degree by a power of Frobenius.
-/

noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit

open OAI.NumberTheory.ABC MvPolynomial Witt

open OAI.LinearAlgebra
open OAI.NumberTheory.ABC.Decoder (G weight_option option_degree_coarse)

variable {p d s : ℕ} {B : Shape d s} [Fact p.Prime] [NeZero d] [NeZero s] (o : Orbit p B)

/-- A change of increment preserving small-weight lower bounds. -/
private theorem change_mem (q : ℕ) (a : ℝ) (g : Reduct d s p)
    (change : Slot B → MvPolynomial (Option (Slot B)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot B) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p B q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine Decoder.Orbit.combine_mem (fun v : Ambient p B q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)

variable (q : ℕ) (a σ : ℝ) (g : G d (Polynomial (OAI.NumberTheory.ABC.Witt.W p s (ZMod p))))
  (D : ℕ) (t : OAI.NumberTheory.ABC.Witt.W p s (ZMod p))

private def Interpolates (z : Ambient p B q → ZMod p) : Prop :=
  ∃ w : Ambient p B q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
    (∀ v, (w v).eval (W.base t) = z v) ∧
    ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g)

private theorem gen_interpolates (hg : Horizontal B g D) (m : Aperture p B q a) :
    o.Interpolates q a σ g D t (o.gen q (Unitriangular.map (Polynomial.evalRingHom t) g) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.curve g D hg t
  let M (v : Ambient p B q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p B q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Decoder.Cartier.lower (p^(s-1)) (W.base t) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Decoder.Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*d^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    refine option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot p i)) ?_ _
    exact ((hMv.scaled (Nat.cast_nonneg D)).aeval hd).mono (by push_cast; exact le_of_eq (by ring))
  · intro v
    obtain ⟨t0, ht0⟩ := ZMod.intCast_surjective (W.base t)
    rw [← ht0, Decoder.Cartier.eval_lower, ht0]
    unfold f
    rw [Decoder.optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (W.base t)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    obtain ⟨x0, hx0⟩ := ZMod.intCast_surjective (W.base x)
    rw [← hx0]
    apply Decoder.Cartier.taylor_coeff_lower_mem
    intro e0 hd
    rw [hx0]
    -- Compare expansion along the path at x with expansion at the
    -- mask UT.map (Polynomial.evalRingHom x) g after a change of increment.
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, Decoder.optionEquivRight_taylor_coeff, Decoder.optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot B) (ZMod p)) :
        aeval (fun j => Option.elim j (C (W.base x) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (Unitriangular.map (Polynomial.evalRingHom x) g)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (e0 : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

public theorem packetSpan_interpolate (hg : Horizontal B g D) (z : Ambient p B q → ZMod p)
    (hz : z ∈ o.packetSpan q a (Unitriangular.map (Polynomial.evalRingHom t) g)) :
    ∃ w : Ambient p B q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ D * (4 * d^2 * q)) ∧
      (∀ v, (w v).eval (W.base t) = z v) ∧
      ∀ (x : OAI.NumberTheory.ABC.Witt.W p s (ZMod p)) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (W.base x) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (Unitriangular.map (Polynomial.evalRingHom x) g) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g D t hg m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Orbit
