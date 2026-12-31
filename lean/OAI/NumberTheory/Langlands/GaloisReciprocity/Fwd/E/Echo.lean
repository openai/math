module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Auxiliary
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.PriceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cross
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.VolleyGeometry

/-!
# Echo of the middle pitch in a common forum

Alias relation from the arithmetic packet. Every coefficient has
limit 0 or 1, with scalar shear cheaply priced in the low case
(extra denominator then small enough).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

def side : Ori → Side
  | .low => .low
  | .high => .high

lemma signed_eq (b) (j) : signed (side b) j = b.shift j := by cases b <;> rfl

namespace Station

/-- Raw row on a forum pane. -/
def raw (e : Station P) (F : Forum e.g) (b : Ori) (n : ℕ) (w : F.Pane) :=
  e.row b (F.addr n w)

/-- Arithmetic alias conclusion. -/
structure Echo (e : Station P) (F : Forum e.g) (b : Ori)
    (t : P.J → ℕ) (c : F.Pane → P.J → P.E) : Prop where
  pitch (i) : 2 ≤ t i ∧ t i ≤ e.m
  eqn (w) : e.raw F b 0 w = ∑ i, P.red e.m (c w i) • e.raw F b (t i) w
  modest (w i) : ∃ d, Noise.Den e.k d ∧ Noise.Coeff P.setup e.k d (c w i)
  close (w i) : ‖P.σ (c w i) - if i = 0 then 1 else 0‖ ≤ 4 * |P.η e.m|
  fee : b = .low → ∀ w i,
    shearFee e.c (-P.red e.m (c w i)) (e.scalar 1 0) (e.scalar 2 0) ≤ e.M ^ 55

namespace Healthy

open ArithmeticGeometry.Langlands

variable {e : Station P} (h : e.Healthy) {d : Side} {B : Box} {p : Nat.Primes}
include h

lemma ok_mid (hB : e.Mid B) {x} (hx : x ∈ B.band.region) : Packet.ok e.m x :=
  show |x| ≤ e.M ^ 79 by
    rw [abs_le]
    have l := h.large
    constructor
    · linarith only [l.grows 70 79, l.big 70, hB.left, hx.1]
    · linarith only [l.big 65, l.big 79, hB.right, hx.2]

lemma ok_remote (hB : e.Remote d B) {x} (hx : x ∈ B.band.region) : Packet.ok e.m x := by
  cases d
  · exact h.ok_low hB hx
  · exact h.ok_high hB hx

lemma log_pow (hp : e.Range d p) : e.M * logPrime p ≤ e.M ^ 78 := by
  apply (hp.shift h.large le_rfl).trans
  have l := h.large
  cases d
  · change _ * e.M ≤ _
    linarith only [l.grows 2 78, l.big 2]
  · change _ * e.M ^ 75 ≤ _
    linarith only [l.grows 76 78, l.big 76]

lemma log_le (hp : e.Range d p) : logPrime p ≤ e.M ^ 78 :=
  (le_mul_of_one_le_left (zero_le_one.trans (hp.one h.large)) h.large.one).trans (h.log_pow hp)

omit h in
lemma pow_cast : ((p.val ^ e.m : ℕ) : ℝ) = Real.exp (e.M * logPrime p) := by
  rw [Nat.cast_pow, Scale.M, Real.exp_nat_mul, logPrime, Real.exp_log]
  exact_mod_cast p.prop.pos

lemma den_pow (hp : e.Range d p) : Noise.Den e.k (p.val ^ e.m * P.D e.m) := by
  refine ⟨Nat.mul_pos (pow_pos p.prop.pos _) h.ready.denom_pos, ?_⟩
  rw [Nat.cast_mul, pow_cast]
  have hv : (P.D e.m : ℝ) ≤ Real.exp (e.M ^ 82) := h.ready.denom_le
  refine (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Noise.bound, Real.exp_le_exp, e.k_87]
  linarith only [h.log_pow hp, h.large.grows 78 87, h.large.grows 82 87, h.large.big 87]

lemma extra_fee (hp : e.Range .low p) {c} (hc : P.Coeff e.m (p.val ^ e.m) c)
    (hz : ‖P.σ c‖ ≤ 3) :
    shearFee e.c (-P.red e.m c) (e.scalar 1 0) (e.scalar 2 0) ≤ e.M ^ 55 := by
  have w : P.Coeff e.m (p.val ^ e.m) (-c) :=
    ⟨by simpa using hc.local_int, by rw [mul_neg]; exact hc.integral.neg, fun σ => by simpa using hc.arch σ⟩
  have cap : ((p.val ^ e.m : ℕ) : ℝ) ≤ Real.exp ((e.k : ℝ) ^ (0.03 : ℝ)) := by
    rw [pow_cast, Real.exp_le_exp, e.k_rpow]
    apply (hp.shift h.large le_rfl).trans
    norm_num
    change _ * e.M ≤ _
    linarith only [h.large.grows 2 3, h.large.big 2]
  have g := h.fee.extra h.physical (h.level 1 (by decide)) (h.level 2 (by decide))
    (by decide) (pow_pos p.prop.pos _) cap (e.coeff h.large w) (by rw [map_neg, norm_neg]; exact hz)
  rw [show -P.red e.m c = P.red e.m (-c) by
    rw [Packet.red, Packet.red, map_neg]
    exact (Word.red_self hc.local_int).neg.eq.symm]
  apply (mul_le_mul_of_nonneg_left g (sq_nonneg (temp e.W))).trans
  rw [← mul_assoc, h.temp_sq_speed, one_mul, e.k_rpow]
  norm_num

lemma alias_close (b : Ori) {x y u v} (h₁ : Packet.mesh e.m x y)
    (h₂ : Packet.mesh e.m u v) {a z c : ℂ} (hz : ‖z‖ ≤ 1) (ha : ‖a - z‖ ≤ P.η e.m)
    (hc : c * P.fac e.m b u v = P.fac e.m b x y * a) :
    ‖c - z‖ ≤ 4 * |P.η e.m| := by
  have l := h.ready.fac_mesh b h₁
  have r := h.ready.fac_mesh b h₂
  let f := P.fac e.m b
  have s := le_abs_self (P.η e.m)
  have f₁ : ‖(f x y : ℂ)‖ ≤ 1.1 := (h.norm_fac b h₁).trans (by linarith only [h.eta])
  have f₂ : 0.9 ≤ ‖(f u v : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine le_trans ?_ (le_abs_self _)
    unfold f
    linarith only [s, h.eta, (abs_le.mp r).1]
  have diff : ‖(f x y : ℂ) - f u v‖ ≤ 2 * |P.η e.m| := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    apply (abs_sub_le _ 1 _).trans
    rw [abs_sub_comm 1]
    exact (add_le_add l r).trans (by linarith only [s])
  have := calc
    ‖c - z‖ * 0.9 ≤ ‖(c-z) * f u v‖ := by rw [norm_mul]; gcongr
    _ = ‖f x y * (a-z) + ((f x y : ℂ) - f u v) * z‖ := by rw [sub_mul, hc]; congr 1; ring
    _ ≤ 1.1 * |P.η e.m| + 2 * |P.η e.m| * 1 := by
      apply (norm_add_le ..).trans
      rw [norm_mul, norm_mul]
      gcongr
      exact ha.trans s
  linarith only [this, abs_nonneg (P.η e.m)]

theorem echo (hB : e.Mid B) {F : Forum e.g} {b : Ori}
    (g : F.Valid e.toScale (side b) B) (hp : F.p ∈ P.sig.good) :
    ∃ t c, e.Echo F b t c := by
  obtain ⟨t,a,ht,ha,shift⟩ := h.ready.alias_pitch b hp (h.log_le g.range)
  let tap := fun i : P.J => if i = 0 then (1 : ℂ) else 0
  have norm (i) : ‖tap i‖ ≤ 1 := by unfold tap; split <;> simp
  have one (w) : ∃ c : P.J → P.E,
      (∀ i, P.Coeff e.m (F.p.val ^ e.m) (c i)) ∧
      (∀ i, ‖P.σ (c i) - tap i‖ ≤ 4 * |P.η e.m|) ∧
      e.raw F b 0 w = ∑ i, P.red e.m (c i) • e.raw F b (t i) w := by
    obtain ⟨z,k,hz,tag,all⟩ := g.align w
    have hz₁ := h.ok_mid hB hz
    obtain ⟨φ,hφ,code⟩ := h.code hp z k hz₁
    have center := tag ▸ h.mesh hz₁
    have remote (i) :
        Packet.mesh e.m (Packet.shift z.1.toAdd F.p (b.shift (t i)))
          (e.stamp (F.addr (t i) w)) ∧
        e.code (F.addr (t i) w) = e.code (F.addr 0 w) * φ ^ b.shift (t i) := by
      have r := all _ (lt_of_lt_of_le (by decide) (ht i).1) (ht i).2
      rw [signed_eq] at r
      have ok := h.ok_remote (g.remote (ht i).1 (ht i).2) r.1
      have m := h.mesh ok
      rw [step_time] at m
      rw [← r.2, ← tag]
      exact ⟨m, code _ ok⟩
    obtain ⟨c,hc,eq⟩ := shift _ _ _ center (fun i => (remote i).1)
    refine ⟨c, fun i => (hc i).1,
      fun i => h.alias_close b center (remote i).1 (norm i) (ha i) (hc i).2, ?_⟩
    refine (eq _ _ hφ).trans (Finset.sum_congr rfl fun i _ => ?_)
    unfold raw row
    rw [(remote i).2]
  choose c coeff close eq using one
  refine ⟨t,c,ht,eq,fun w i => ⟨_, h.den_pow g.range, e.coeff h.large (coeff w i)⟩, close, ?_⟩
  rintro rfl w i
  apply h.extra_fee g.range (coeff w i)
  exact ((norm_le_norm_sub_add _ _).trans (add_le_add (close w i) (norm i))).trans
    (by linarith only [h.eta])

end Healthy
end Station

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
