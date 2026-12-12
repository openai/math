module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Dual.NoisySpec
import Mathlib.Algebra.MvPolynomial.Funext
import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Arithmetic
import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Trim
import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Network

/-!
# Proof of the two-gate sensor principle

Here we build the probe (Core), finishing the proof via the
arithmetic propagation developed in Arithmetic.

Map from raw coordinates to a tilted and trimmed output. It's a
small integral polynomial. By the network analysis, any input has
price not too high at this output, and the terminal description
gives a strictly cheap output. By interpolation, the vanishing
property of the noisy probe applies at these points (costs stay good
under substitutions in the appropriate descriptions). Lift back to
raw coordinates, retaining vanishing with a reduced multiplicity
parameter.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open OAI.NumberTheory.Transcendence.Tensor.Dual
namespace Shape

variable {p : Levels} {s : Shape p} {m : ℕ} {b : Robust.Book} {R S K : Type}

/-! ## Parameters for noisy probe -/

def size (p : Levels) (m : ℕ) := p.A*m*100
def gap (p : Levels) := p.η*p.G
def extra (p : Levels) := p.P*p.G
def theta (p : Levels) := gap p / extra p / 100

lemma Bounds.large (h : s.Bounds m) : 100 ≤ size p m := by
  unfold size; linarith [h.A_mul]

lemma Bounds.exp_size (h : s.Bounds m) {n : ℕ} (hn : n ≤ 100) :
    p.D m ^ n ≤ 2 ^ size p m :=
  calc
    _ ≤ p.D m ^ 100 := pow_le_pow_right₀ h.D_one hn
    _ = _ := by rw [p.D_pow]; rfl

lemma gap_large (hp : p.Valid) : 10^5 ≤ gap p := by
  unfold gap; linarith [hp.P_large,hp.G_gain]

lemma extra_ge (hp : p.Valid) : gap p ≤ extra p :=
  mul_le_mul_of_nonneg_right (by linarith [hp.P_large,hp.gap_le]) hp.G_pos.le

lemma ratio (hp : p.Valid) : 10^6 * p.A * extra p = p.R * gap p := by
  unfold extra gap
  rw [← mul_assoc p.R, hp.R_mul]
  ring

lemma target_theta (hp : p.Valid) : 1 / p.R^2 * 7 ≤ theta p := by
  have he : 0 < extra p := by linarith [gap_large hp, extra_ge hp]
  rw [theta, le_div_iff₀ (by norm_num), le_div_iff₀ he]
  have hr := hp.R_pos
  field_simp
  rw [sq, mul_assoc p.R, ← ratio hp, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ he.le
  exact (by linarith [hp.allowance] : _ ≤ 10^6 * p.A).trans
    (le_mul_of_one_le_left (by have := hp.A_pos; positivity) hp.R_one)

lemma height_bound (hp : p.Valid) (n m : ℕ) :
    (2:ℝ)^((10^8 * size p m * extra p / gap p) * n) ≤ Real.exp ((p.R^5*m) * n) := by
  have e : 10^8 * size p m * extra p / gap p = 10^4 * p.R * m := by
    have hg : 0 < gap p := by linarith [gap_large hp]
    rw [div_eq_iff hg.ne']
    unfold size
    linear_combination (10^4*(m:ℝ)) * ratio hp
  have hr := hp.R_pos
  rw [e]
  apply (two_rpow_le_exp (by positivity)).trans
  rw [Real.exp_le_exp]
  have : 10^4 * p.R ≤ p.R^5 :=
    le_trans (mul_le_mul_of_nonneg_right
      (le_trans (by show _ ≤ p.R; linarith [hp.R_large])
        (le_self_pow₀ hp.R_one (by decide : (4:ℕ) ≠ 0))) hr.le)
      (pow_succ p.R 4).symm.le
  gcongr

/-! ## Polynomial output map -/

lemma Trim.map [CommRing R] [CommRing S] (t : s.Trim b) (φ : R →+* S) (u) :
    φ ∘ t.act u = t.act (φ ∘ u) := by
  funext
  simp [act]

def Trim.P [CommRing R] (t : s.Trim b) (z : s.Raw → R) : b.Index → R :=
  t.act (produce z)

lemma Trim.map_P [CommRing R] [CommRing S] (t : s.Trim b) (φ : R →+* S) (z) :
    φ ∘ t.P z = t.P (φ ∘ z) := by rw [P, map, map_produce, P]

lemma Trim.form (t : s.Trim b) (h : s.Bounds m) (y : b.Index) :
    HasForm (fun z => t.P z y) 7 (size p m) := by
  let J := s.Entry × Bool × s.Route × s.Mid
  let e : Fin 7 ≃ Bool ⊕ Site := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sum, Fintype.card_bool, site_card])
  let pos (j : J) : Bool ⊕ Site → s.Raw :=
    let (x, k, r, l) := j
    fun
      | .inl i => (k, .inl ⟨i, (r.1.1 i, (r.1.2 i).1), l, (r.1.2 i).2⟩)
      | .inr a => (k, .inr ⟨a, s.atSite x a, s.plug r a⟩)
  refine ⟨J, inferInstance, fun j => t.coeff y j.1, fun j => pos j ∘ e,
    ?_, fun _ => t.small .., ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    apply le_trans _ (h.exp_size (by decide : 11 ≤ 100))
    set D := p.D m
    have nn : 0 ≤ D := h.D_nonneg
    rw [show D^11 = D*(D*(D^8*D)) by ring]
    gcongr
    · exact h.entry
    · exact (by norm_num : (2:ℝ) ≤ 10000).trans h.D_large
    · exact h.route
    · exact h.mid
  · intro z
    rw [Fintype.sum_prod_type]
    unfold P act
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.sum_prod_type, produce, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, output, close, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [seam, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine congrArg₂ (· * ·) rfl ?_
    exact ((e.prod_comp (fun i => z (pos (x,k,r,l) i))).trans
      (Fintype.prod_sum_type _)).symm

lemma Trim.unit_bound (t : s.Trim b) (h : s.Bounds m)
    (z : s.Raw → ℂ) (hz : ∀ i, ‖z i‖ = 1) (y : b.Index) :
    ‖t.P z y‖ ≤ 2 ^ size p m := by
  obtain ⟨J,_,c,idx,count,small,eq⟩ := t.form h y
  dsimp only at eq
  rw [eq]
  refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
  · intro j _
    simp only [norm_mul, norm_prod, hz, Finset.prod_const_one, mul_one, Complex.norm_intCast]
    exact_mod_cast small j
  · rwa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

lemma Trim.act_norm (t : s.Trim b) (h : s.Bounds m)
    (u : s.Entry → ℂ) (hu : ∀ x, ‖u x‖ ≤ p.D m ^ 14) (y : b.Index) :
    ‖t.act u y‖ ≤ 2 ^ size p m := by
  unfold act
  refine (norm_sum_le_of_le _ (n := fun _ => p.D m ^ 14) ?_).trans ?_
  · intro x _
    rw [norm_mul, Complex.norm_intCast]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast t.small y x)).trans (hu x)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h.entry (pow_nonneg h.D_nonneg _)).trans ?_
    rw [← pow_succ']
    exact h.exp_size (by decide)

/-! ## Extracting vanishing over arbitrary fields -/

open TorusInterpolation MvPolynomial

variable {t : s.Trim b} {z₀ : s.Raw → ℂ}

lemma Trim.Valid.paid (ht : t.Valid m z₀) (h : s.Bounds m) (z : s.Raw → ℂ) :
    TP b.layout (t.P z) (b.cost + extra p) :=
  (ht.mono (h.tp_produce z)).mono (add_le_add ht.score le_rfl)

variable {n : ℕ} {f : (Fin n → b.Index) → ℤ} {F : s.Probe (7*n)}

/-- If z admits the cheap lift of its production (as in the terminal case),
vanishing holds for output pair with any other input. -/
lemma Trim.Valid.pair (ht : t.Valid m z₀) (h : s.Bounds m)
    (hf : ∀ a c,
      Atom (TP b.layout) (size p m) (b.cost-gap p) a →
      Atom (TP b.layout) (size p m) (b.cost+extra p) c →
      PairVanishes f (theta p) a c)
    [Field K] {z : s.Raw → K}
    (hz : Lift (produce z) (p.D m ^ 14) (s.benchmark-gap p))
    (w : s.Raw → K) :
    PairVanishes f (theta p) (t.P z) (t.P w) := by
  obtain ⟨u,eu,hu⟩ := hz
  have ez : specialize K ∘ t.act u = t.P z := by rw [t.map, eu]; rfl
  have ew : specialize K ∘ t.P (X ∘ w) = t.P w := by
    rw [t.map_P]
    exact congrArg _ (funext fun _ => specialize_X _)
  rw [← ez, ← ew]
  apply TorusInterpolation.interpolate hf
  · intro φ hφ
    obtain ⟨bound,paid⟩ := hu φ hφ
    change (∀ y, ‖(φ ∘ t.act u) y‖ ≤ _) ∧ _
    rw [t.map]
    exact ⟨t.act_norm h _ bound, (ht.mono paid).mono (sub_le_sub ht.score le_rfl)⟩
  · intro φ hφ
    change (∀ y, ‖(φ ∘ t.P (X ∘ w)) y‖ ≤ _) ∧ _
    rw [t.map_P]
    exact ⟨t.unit_bound h _ (fun _ => hφ _), ht.paid h _⟩

lemma Trim.eval_pull [CommRing K] (t : s.Trim b)
    (e : ∀ z : s.Raw → ℂ, splitDot F 0 z z = splitDot f 0 (t.P z) (t.P z)) (z : s.Raw → K) :
    splitDot F 0 z 0 = splitDot f 0 (t.P z) 0 := by
  let u : s.Raw → Poly K := X ∘ z
  have h : splitDot F 0 u u = splitDot f 0 (t.P u) (t.P u) := by
    refine MvPolynomial.funext fun x => Int.cast_injective (α := ℂ) ?_
    change ((Int.castRingHom ℂ).comp (eval x)) _ = ((Int.castRingHom ℂ).comp (eval x)) _
    rw [map_splitDot, map_splitDot, t.map_P, e]
  have eq := congrArg (specialize K) h
  rw [map_splitDot, map_splitDot, t.map_P,
    show specialize K ∘ u = z from funext (fun _ => specialize_X _)] at eq
  classical
  simpa only [splitDot_zero] using eq

lemma Trim.line [Field K] (t : s.Trim b) (z w : s.Raw → K) :
    ∃ q : b.Index → Polynomial K,
      ∀ a, Polynomial.evalRingHom a ∘ q = t.P (z + a • w) := by
  refine ⟨t.P (fun i => Polynomial.C (z i) + Polynomial.X * Polynomial.C (w i)), fun a => ?_⟩
  rw [t.map_P]
  congr 1
  funext
  simp
  exact mul_comm _ _

/-! ## Core -/

lemma core [NoisyProbe] (h : s.Bounds m) : s.Core m := by
  intro z₀ hz
  have hp := h.pValid
  obtain ⟨b,t,ht⟩ := hz.trim h
  have raw : Nat.card s.Raw ≤ (2:ℝ)^size p m := by
    rw [Nat.card_eq_fintype_card]
    exact h.raw.trans (h.exp_size (by decide))
  obtain ⟨n,hn,f,F,height,e,ne,hf⟩ := NoisyProbe.get (b := b) t.P z₀
    (k := 7) (by decide) h.large raw
    (ht.card.trans (h.exp_size (by decide)))
    (gap_large hp) (extra_ge hp)
    (t.form h) (ht.paid h) ht.noisy
  refine ⟨_,F, ⟨by positivity, fun i => (height i).trans (height_bound hp _ _), ?_, ?_⟩, ?_⟩
  · intro K _ _ x y he
    rw [t.eval_pull e, t.eval_pull e, Trim.P, Trim.P, he]
  · intro K _ _ g hg c hc a
    exact Vanish.pull F t.P (t.eval_pull e)
      (ht.pair h hf (h.lift_produce g c a hg hc))
      (t.line _) (by
        push_cast
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (target_theta hp) (by positivity))
  · simpa only [splitDot_zero] using ne

end Shape

public theorem SensorPrinciple.assemblyStep [NoisyProbe] : SensorPrinciple :=
  finish Shape.core

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
