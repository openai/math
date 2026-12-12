module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Chord
public import OAI.NumberTheory.Transcendence.Tensor.Dual.Packet

/-!
# Free parameters via torus sampling

Upgrade the chord tensor pricing to membership in an arithmetically
bounded packet, suitable for the dual transfer. Sample all parameters
at roots of unity, then pass to Zariski closure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Tensor Dual Real Format

lemma envelope {I R : Type*} [Fintype I] [SeminormedAddCommGroup R]
    {p q : ℝ} {z : I → R} (hI : (Fintype.card I : ℝ) ≤ (2:ℝ)^p)
    (hz : ∀ i, ‖z i‖ ≤ (2:ℝ)^q) : ‖∑ i, z i‖ ≤ (2:ℝ)^(p+q) := by
  refine (norm_sum_le_of_le _ (fun i _ => hz i)).trans ?_
  rw [rpow_add (by norm_num), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hI (by positivity)

lemma product_envelope {I R : Type*} [Fintype I] [NormedField R]
    {q : ℝ} {z : I → R}
    (hz : ∀ i, ‖z i‖ ≤ (2:ℝ)^q) : ‖∏ i, z i‖ ≤ (2:ℝ)^(q*Fintype.card I) := by
  rw [norm_prod, rpow_mul_natCast (by norm_num)]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (fun i _ => norm_nonneg (z i)) (fun i _ => hz i)

lemma loosen {x p q : ℝ} (h : x ≤ (2:ℝ)^p) (hpq : p ≤ q) : x ≤ (2:ℝ)^q :=
  h.trans (rpow_le_rpow_of_exponent_le (by norm_num) hpq)

namespace Chord.Data

variable {f : Format} {c : Chord f}

def params {R : Type} (d : c.Data ℂ) (m : ℂ → R) : c.Data R where
  L s x := m (d.L s x)
  R' x s := m (d.R' x s)
  B j z x y := m (d.B j z x y)
  V j k z x := m (d.V j k z x)
  W j k x := m (d.W j k x)

lemma params_map {R S : Type} [CommSemiring R] [CommSemiring S]
    (d : c.Data ℂ) (m : ℂ → R) (φ : R →+* S) :
    φ ∘ (d.params m).out = (d.params (φ ∘ m)).out := by
  funext
  simp [out, gate, main, params, apply_ite φ]

lemma params_bound (big : f.Big)
    (d : c.Data ℂ) {m : ℂ → ℂ} (hm : ∀ a, ‖m a‖ = 1) (w : f.Entry) :
    ‖(d.params m).out w‖ ≤ (2:ℝ)^(f.u ^ 3) := by
  have cj : (Fintype.card c.J : ℝ) ≤ (2:ℝ)^f.u := by
    rw [← Nat.card_eq_fintype_card]
    refine c.rank.trans ((div_le_self (by positivity) (one_le_pow₀ f.one)).trans ?_)
    rw [Nat.card_eq_fintype_card]
    exact (bits_le_iff ..).mp c.bits_S
  have gateBound (j z y x) :
      ‖(d.params m).gate j z y x‖ ≤ (2:ℝ)^(f.u+1) := by
    rw [gate, rpow_add_one (by norm_num), mul_two]
    apply (norm_add_le ..).trans
    refine add_le_add ?_ (loosen (envelope (q := 0) cj ?_) (by simp))
    · rw [main]
      split
      · simp only [params, hm]
        exact one_le_rpow (by norm_num) f.pos.le
      · rw [norm_zero]; positivity
    · intro k
      simp [params, hm]
  have hs : (Fintype.card (f.Times → c.S) : ℝ) ≤ (2:ℝ)^((f.n+1)*f.u) := by
    apply (bits_le_iff ..).mp
    rw [bits_fun, Nat.card_fin, Nat.cast_add_one]
    exact mul_le_mul_of_nonneg_left c.bits_S (by positivity)
  refine loosen (envelope (q := (f.u+1)*Fintype.card (Fin f.n)) hs ?_) ?_
  · intro s
    rw [norm_mul, norm_mul]
    simp only [params, hm, one_mul]
    exact product_envelope fun j => gateBound _ _ _ _
  · rw [Fintype.card_fin]
    nlinarith [f.stations_le, f.one, big.eat (c := 4) (by norm_num) (by decide : 2 < 3)]

lemma params_atom (big : f.Big) (d : c.Data ℂ)
    {m : ℂ → qbar} (hm : ∀ a, IsOfFinOrder (m a)) :
    Atom (TP f.layout) (f.u ^ 3) f.price (d.params m).out where
  cheap σ := by
    rw [params_map]
    exact c.tp big _
  house σ i := by
    rw [← Function.comp_apply (f := σ), params_map]
    exact d.params_bound big (fun a =>
      (σ.toMonoidHom.isOfFinOrder (hm a)).norm_eq_one) i
  integral i := by
    have h (a) : IsIntegral ℤ (m a) := isIntegral_root (hm a)
    simp only [out, gate, main, params]
    refine IsIntegral.sum _ fun _ _ =>
      ((h _).mul (h _)).mul (IsIntegral.prod _ fun _ _ => ?_)
    refine IsIntegral.add ?_ (IsIntegral.sum _ fun _ _ => (h _).mul (h _))
    split
    · exact h _
    · exact isIntegral_zero

open MvPolynomial in
theorem mem_packet (big : f.Big) (d : c.Data ℂ) :
    d.out ∈ packet f.layout (f.u ^ 3) f.price := by
  have samples (m : ℂ → qbar) (hm : ∀ a, IsOfFinOrder (m a)) :
      Atom (TP f.layout) (f.u ^ 3) f.price (eval m ∘ (d.params X).out) := by
    rw [params_map, show eval m ∘ X = m by funext; simp]
    exact d.params_atom big hm
  have h := mem_packet_of_grid _ samples id
  rw [params_map, show eval₂Hom qbar.val.toRingHom id ∘ X = id by funext; simp] at h
  exact h

end Chord.Data

/-! ### Scaling up packets -/

section

variable {I : Type} {L : Layout Plane I} {B p w : ℝ}

lemma zero_packet : 0 ∈ packet L B p := by
  have h : Atom (TP L) B p (fun _ => 0) :=
    ⟨fun _ => isIntegral_zero, fun _ _ => by rw [map_zero, norm_zero]; positivity,
      fun _ => (TP.zero _ _).congr (by simp)⟩
  simpa [Pi.zero_def] using h.mem_packet

variable [Finite I]

lemma sum_packet {J : Type*} {z : J → I → ℂ} {s : Finset J}
    (hz : ∀ j, z j ∈ packet L B p) (hw : Width L.supp w)
    {n : ℕ} (hn : s.card ≤ 2^n) :
    ∑ j ∈ s, z j ∈ packet L (B+n) (p+w*n) := by
  classical
  induction n generalizing s with
  | zero =>
    simp only [pow_zero] at hn
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [Finset.sum_empty]
      exact zero_packet
    obtain ⟨j,rfl⟩ := Finset.card_eq_one.mp (hn.antisymm hs.card_pos)
    rw [Finset.sum_singleton]
    exact hz _
  | succ n ih =>
    obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq (min_le_left s.card (2^n))
    have hd : (s \ t).card ≤ 2^n := by
      rw [Finset.card_sdiff_of_subset ht, hc]
      rw [pow_succ] at hn
      omega
    rw [← Finset.sum_sdiff ht, Nat.cast_succ, mul_add, mul_one,
      ← add_assoc, ← add_assoc]
    simpa using add_mem_packet (ih hd) (ih (hc.le.trans (min_le_right ..))) hw

lemma tpow_atom {a : I → qbar} (ha : Atom (TP L) B p a) (n : ℕ) :
    Atom (TP (L.pow n)) (B*n) (n*p) (tpow a n) where
  cheap σ := ((ha.cheap σ).tpow n).congr (by simp)
  integral _ := IsIntegral.prod _ fun _ _ => ha.integral _
  house σ x := by
    rw [tpow_apply, map_prod]
    simpa using product_envelope (fun i => ha.house σ (x i))

open MvPolynomial in
lemma tpow_packet {z : I → ℂ} (hz : z ∈ packet L B p) (n : ℕ) :
    tpow z n ∈ packet (L.pow n) (B*n) (n*p) := by
  have eq : eval z ∘ tpow X n = tpow z n := by funext; simp
  rw [← eq]
  apply eval_mem_packet hz
  intro a ha
  simpa [Function.comp_def] using (tpow_atom ha n).mem_packet

end

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
