module

public import OAI.NumberTheory.Transcendence.Geo.Log.Pole
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KSModel
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.KugaOps
import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import Mathlib.Tactic.Module
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.Cubic

open MixedTate.Elliptic
open WithZero

variable {n : ℕ}

section

variable {R : Type*} [CommRing R] {P : Prelog R} (D : Diff P)

def disc (p q : R) : R := p ^ 3 - 27 * q ^ 2

/-- Modular differential on the base (before constant factor). -/
def beta (p q : R) : D.Forms :=
  Ring.inverse (disc p q) • ((2 * p) • D.Dx q - (3 * q) • D.Dx p)

def fiber (x y : R) : D.Forms := Ring.inverse y • D.Dx x

def wed (l : List (R × R)) : D.Forms :=
  (l.map fun r => fiber D r.1 r.2).prod

/-- Kuga–Sato form. The constant factor will be 3/(2M). -/
def ks (c p q h : R) (x y : Fin n → R) : D.Forms :=
  (c * h) • (beta D p q * wed D (List.ofFn fun i => (x i, y i)))

private lemma smul_mem {r : D.Forms} {i} (h : r ∈ D.cdga.deg i) (c : R) :
    c • r ∈ D.cdga.deg i := by
  rw [D.smul_def]
  exact D.cdga.mul_mem_of_add_eq (zero_add i) (D.of_mem _) h

lemma beta_mem (p q : R) : beta D p q ∈ D.cdga.deg 1 :=
  smul_mem D ((D.cdga.deg 1).sub_mem (smul_mem D (D.Dx_mem _) _)
    (smul_mem D (D.Dx_mem _) _)) _

lemma wed_cons (x y : R) (l) :
    wed D ((x, y) :: l) = fiber D x y * wed D l := by simp [wed]

lemma wed_mem (l) : wed D l ∈ D.cdga.deg l.length := by
  induction l with
  | nil => simp [wed]
  | cons a l ih =>
    rcases a with ⟨x, y⟩
    rw [wed_cons]
    exact D.cdga.mul_mem_of_add_eq (by simp [add_comm])
      (smul_mem D (D.Dx_mem _) _) ih

lemma ks_mem (c p q h : R) (x y : Fin n → R) :
    ks D c p q h x y ∈ D.cdga.deg (n+1) :=
  smul_mem D (D.cdga.mul_mem_of_add_eq (i := 1) (by simp [add_comm])
    (beta_mem D p q) (wed_mem D _)) _

variable {S : Type*} [CommRing S] {Q : Prelog S} (E : Diff Q)

lemma map_disc (g : R →+* S) (p q) : g (disc p q) = disc (g p) (g q) := by
  simp [disc, map_ofNat]

lemma map_ks (g : R →+* S) (f : D.cdga.Hom E.cdga)
    (hf : ∀ a, f.f (D.of a) = E.of (g a))
    (c p q h : R) (x y : Fin n → R)
    (hd : IsUnit (disc p q)) (hy : ∀ i, IsUnit (y i)) :
    f.f (ks D c p q h x y) = ks E (g c) (g p) (g q) (g h) (g ∘ x) (g ∘ y) := by
  have hi (a) (ha : IsUnit a) : g (Ring.inverse a) = Ring.inverse (g a) := by
    apply (ha.map g).mul_left_cancel
    rw [Ring.mul_inverse_cancel _ (ha.map g), ← map_mul, Ring.mul_inverse_cancel _ ha, map_one]
  have hs (a : R) (w : D.Forms) : f.f (a • w) = g a • f.f w := by
    rw [D.smul_def, E.smul_def, map_mul, hf]
  have hd' (a) : f.f (D.Dx a) = E.Dx (g a) := by rw [← D.d_of, f.map_d, hf, E.d_of]
  unfold ks beta
  rw [hs, map_mul, map_mul, hs, hi _ hd, map_disc, map_sub, hs, hs, hd', hd',
    map_mul, map_mul, map_ofNat, map_ofNat]
  congr 2
  unfold wed
  rw [map_list_prod]
  simp only [List.map_ofFn]
  refine congrArg (fun u => (List.ofFn u).prod) (funext fun i => ?_)
  change f.f (Ring.inverse (y i) • D.Dx (x i)) = _
  rw [hs, hd', hi _ (hy i)]; rfl

end

section Val
variable {K : Type} [Field K] {P : Prelog K} (D : Diff P)

private lemma dx_mul (x y : K) :
    D.Dx (x * y) = x • D.Dx y + y • D.Dx x := by
  rw [D.Dx_mul, D.smul_def, D.smul_def]

private lemma dx_num (m : ℕ) [m.AtLeastTwo] :
    D.Dx ofNat(m) = 0 := by
  change D.Dx m = 0
  rw [← nsmul_one, map_nsmul, ← D.d_of, map_one, D.cdga.d_one, smul_zero]

lemma beta_log {p q : K} (hd : disc p q ≠ 0) :
    (27 * q) • beta D p q = p • ((3:K) • D.logDx p - D.logDx (disc p q)) := by
  apply smul_right_injective _ hd
  dsimp only
  rw [beta, Ring.inverse_eq_inv, smul_comm, smul_smul (disc p q),
    mul_inv_cancel₀ hd, one_smul]
  rw [smul_comm _ p, smul_sub (disc p q), D.smul_logDx]
  simp only [disc, pow_succ, pow_zero, one_mul, map_sub, dx_mul, dx_num, ← D.smul_logDx p]
  module

/-- Scaled partial derivative of the cubic. -/
def grad (p x : K) := 12 * x ^ 2 - p

structure Aff (p q x y : K) : Prop where
  ne : y ≠ 0
  cubic : y ^ 2 = 4 * x ^ 3 - p * x - q

structure Bar (p q : K) : Prop where
  p_zero : beta D p q * D.Dx p = 0
  q_zero : beta D p q * D.Dx q = 0

lemma y_fiber {p q x y : K} (h : Aff p q x y) :
    y • (beta D p q * fiber D x y) = beta D p q * D.Dx x := by
  rw [fiber, Ring.inverse_eq_inv, mul_smul_comm, smul_smul, mul_inv_cancel₀ h.ne, one_smul]

lemma grad_fiber {p q x y : K} (hb : Bar D p q) (h : Aff p q x y) :
    grad p x • (beta D p q * fiber D x y) =
      (2:K) • (beta D p q * D.Dx y) := by
  apply smul_right_injective _ h.ne
  dsimp only
  rw [smul_comm, y_fiber D h]
  trans beta D p q * D.Dx (y^2)
  · rw [h.cubic]
    simp only [grad, pow_succ, pow_zero, one_mul, map_sub, dx_mul, dx_num, smul_zero,
      mul_sub, mul_add, mul_smul_comm, hb.p_zero, hb.q_zero, add_zero]
    module
  · rw [sq, dx_mul, mul_add, mul_smul_comm]
    module

lemma xy_fiber {p q x y : K} (hb : Bar D p q) (h : Aff p q x y) :
    (24 * x * y) • (beta D p q * fiber D x y) =
      beta D p q * D.Dx (grad p x) := by
  rw [mul_smul, y_fiber D h]
  simp only [grad, sq, map_sub, dx_mul, dx_num, smul_zero, add_zero,
    mul_sub, mul_add, mul_smul_comm, hb.p_zero]
  module

variable (v : Valuation K ℤᵐ⁰)

/-- A representative with controlled weight for a relative differential
(that is, one to be wedged with `beta`). -/
private def Rep (L : Subring D.Forms) (p q : K) (w : ℤᵐ⁰) (a : D.Forms) : Prop :=
  ∃ t : K, w * v t ^ 4 ≤ 1 ∧
  ∃ r ∈ L, beta D p q * a = beta D p q * (t • r)

variable {D v} {L : Subring D.Forms} {p q x y : K}

private lemma Rep.mul {r s} {a b}
    (ha : Rep D v L p q r a) (hb : Rep D v L p q s b) :
    Rep D v L p q (r*s) (a*b) := by
  obtain ⟨t, ht, m, hm, e⟩ := ha
  obtain ⟨u, hu, n, hn, e'⟩ := hb
  refine ⟨t*u, ?_, m*n, L.mul_mem hm hn, ?_⟩
  · rw [map_mul, mul_pow, mul_mul_mul_comm]
    exact (mul_le_of_le_one_left zero_le ht).trans hu
  · rw [← mul_assoc, e,
      D.cdga.comm_deg_one (beta_mem D p q), mul_assoc, e', ← mul_assoc,
      ← D.cdga.comm_deg_one (beta_mem D p q), mul_assoc, smul_mul_assoc,
      mul_smul_comm u, smul_smul]

private lemma rep_wed (x y : Fin n → K) (w)
    (h : ∀ i, Rep D v L p q w (fiber D (x i) (y i))) :
    Rep D v L p q (w^n) (wed D (List.ofFn fun i => (x i, y i))) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, wed, List.map_nil, List.prod_nil, pow_zero]
    exact ⟨1, by simp, 1, L.one_mem, by rw [one_smul]⟩
  | succ n ih =>
    rw [List.ofFn_succ, wed_cons, pow_succ']
    exact (h 0).mul (ih (x ∘ Fin.succ) (y ∘ Fin.succ) (fun i => h _))

private lemma beta_mul_cancel {a b} {n d : K}
    (he : d • (beta D p q * a) = n • (beta D p q * b)) (hd : d ≠ 0) :
    beta D p q * a = beta D p q * ((n/d) • b) := by
  apply smul_right_injective _ hd
  dsimp only
  rw [he, mul_smul_comm, smul_smul, mul_div_cancel₀ _ hd]

private lemma rep_ratio {a b} {n d : K} {w : ℤᵐ⁰}
    (he : d • (beta D p q * a) = n • (beta D p q * b))
    (hd : d ≠ 0) (hb : b ∈ L) (hw : w * v n ^ 4 ≤ v d ^ 4) :
    Rep D v L p q w a := by
  refine ⟨n / d, ?_, b, hb, beta_mul_cancel he hd⟩
  rw [map_div₀, div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos (v.pos_iff.mpr hd) _), one_mul]
  exact hw

variable [CharZero K] [v.IsTrivialOn ℚ]

variable (v) in
private lemma val_num (m : ℕ) [m.AtLeastTwo] :
    v (ofNat(m) : K) = 1 := by
  have e : algebraMap ℚ K m = (ofNat(m) : K) := map_natCast _ _
  rw [← e]
  exact Valuation.IsTrivialOn.eq_one _ (by exact_mod_cast NeZero.ne m)

/-- At multiplicative reduction one of dlog x, dlog y,
dlog gradient gives the requisite bound. -/
private lemma rep_log (hL : ∀ a, D.logDx a ∈ L)
    (hb : Bar D p q) (h : Aff p q x y) (hp : 0 < v p) :
    Rep D v L p q (v p) (fiber D x y) := by
  rcases le_or_gt (v p * v x ^ 4) (v y ^ 4) with hxy | hxy
  · refine rep_ratio ?_ h.ne (hL x) hxy
    rw [y_fiber _ h, ← mul_smul_comm, D.smul_logDx]
  have hyn := v.pos_iff.mpr h.ne
  rcases le_or_gt (v p * v y ^ 4) (v (grad p x) ^ 4) with hyg | hyg
  · have hg : grad p x ≠ 0 := by
      intro e
      rw [e, map_zero, zero_pow (by decide)] at hyg
      exact (mul_pos hp (pow_pos hyn 4)).not_ge hyg
    refine rep_ratio (n := 2*y) ?_ hg (hL y) ?_
    · rw [grad_fiber D hb h, mul_smul, ← mul_smul_comm y, D.smul_logDx]
    · rwa [map_mul, val_num, one_mul]
  have hpx : v p ^ 2 ≤ v x ^ 4 := by
    by_contra! hh
    have hx : v (12 * x ^ 2) < v p := by
      rw [map_mul, val_num, one_mul, map_pow]
      apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
      rwa [← pow_mul]
    rw [grad, v.map_sub_eq_of_lt_right hx] at hyg
    have : v p ^ 4 < v p ^ 4 :=
      calc
        _ < v p * (v p * v x ^ 4) := lt_trans hyg (by gcongr)
        _ ≤ v p * (v p * v p ^ 2) := by gcongr
        _ = _ := by rw [← pow_succ', ← pow_succ']
    exact lt_irrefl _ this
  have hx : x ≠ 0 := by
    intro e
    rw [e, map_zero, zero_pow (by decide)] at hpx
    exact (pow_pos hp 2).not_ge hpx
  have hne : 24 * x * y ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hx) h.ne
  refine rep_ratio (n := grad p x) ?_ hne (hL (grad p x)) ?_
  · rw [xy_fiber D hb h, ← mul_smul_comm, D.smul_logDx]
  · rw [map_mul, map_mul, val_num, one_mul, mul_pow]
    calc
      _ ≤ v p * (v p * v y ^ 4) := by gcongr
      _ = v p ^ 2 * v y ^ 4 := by rw [sq, mul_assoc]
      _ ≤ _ := by gcongr

private lemma good_grad (h : Aff p q x y) (hx : v x ≤ 1) (hq : v q ≤ 1)
    (hy : v y < 1) (hd : v (disc p q) = 1) : 1 ≤ v (grad p x) := by
  by_contra! hg
  have e : disc p q = grad p x ^ 2 * (9 * x ^ 2 - grad p x) +
      y ^ 2 * (27 * ((q + y ^ 2) + q)) := by
    rw [h.cubic]
    unfold disc grad
    ring
  have hy' : v (y ^ 2) < 1 := by
    rw [map_pow]
    exact pow_lt_one₀ zero_le hy (by decide)
  apply hd.not_lt
  rw [e]
  apply v.map_add_lt
  · rw [map_mul, map_pow]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt (pow_lt_one₀ zero_le hg (by decide))
    refine (v.map_sub ..).trans (max_le ?_ hg.le)
    rw [map_mul, val_num, one_mul, map_pow]
    exact pow_le_one₀ zero_le hx
  · rw [map_mul, map_mul, val_num, one_mul]
    refine (mul_le_of_le_one_right zero_le ?_).trans_lt hy'
    exact (v.map_add ..).trans (max_le
      ((v.map_add ..).trans (max_le hq hy'.le)) hq)

private lemma large_y (h : Aff p q x y) (hp : v p ≤ 1) (hq : v q ≤ 1)
    (hx : 1 < v x) : v x < v y := by
  have h₄ : v (4 * x ^ 3) = v x ^ 3 := by rw [map_mul, map_pow, val_num, one_mul]
  have hsmall : v (p * x + q) < v (4 * x ^ 3) := by
    rw [h₄]
    refine lt_of_le_of_lt (v.map_add ..) (max_lt ?_ (hq.trans_lt (one_lt_pow₀ hx (by decide))))
    rw [map_mul, pow_succ]
    exact mul_lt_mul_of_pos_right (hp.trans_lt (one_lt_pow₀ hx (by decide))) (zero_lt_one.trans hx)
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
  rw [← map_pow v y, h.cubic, sub_sub, v.map_sub_eq_of_lt_left hsmall, h₄]
  exact pow_lt_pow_right₀ hx (by decide)

structure Regular (D : Diff P) (v : Valuation K ℤᵐ⁰) (S : Subring D.Forms) : Prop where
  sign : ∀ a ∈ S, D.cdga.sign a ∈ S
  integral : ∀ a, v a ≤ 1 → D.of a ∈ S ∧ D.Dx a ∈ S

variable {S : Subring D.Forms}

private lemma rep_good (hv : Function.Surjective v)
    (hs : Regular D v S)
    (hb : Bar D p q) (hp : v p ≤ 1) (hq : v q ≤ 1) (hd : v (disc p q) = 1)
    (h : Aff p q x y) :
    Rep D v S p q 1 (fiber D x y) := by
  rcases le_or_gt (v x) 1 with hx | hx
  · rcases le_or_gt 1 (v y) with hy | hy
    · refine rep_ratio (n := 1) ?_ h.ne (hs.integral x hx).2 ?_
      · rw [one_smul, y_fiber _ h]
      · rw [map_one, one_pow, one_mul]
        exact one_le_pow₀ hy
    · have hg := good_grad h hx hq hy hd
      have hgn := v.pos_iff.mp (zero_lt_one.trans_le hg)
      refine rep_ratio (grad_fiber D hb h) hgn (hs.integral y hy.le).2 ?_
      rw [val_num, one_pow, one_mul]
      exact one_le_pow₀ hg
  have he : fiber D x y = (x / y) • D.logDx x := by
    rw [fiber, Ring.inverse_eq_inv, div_eq_inv_mul, mul_smul, D.smul_logDx]
  obtain ⟨_, _, hl, hclear⟩ := D.exists_log_subring v hv S hs.sign hs.integral
  have hu : v (x / y) < 1 := by
    rw [map_div₀, div_lt_one₀ (v.pos_iff.mpr h.ne)]
    exact large_y h hp hq hx
  rw [he]
  exact ⟨1, by simp, _, hclear _ hu _ (hl x), by rw [one_smul]⟩

omit [CharZero K] [v.IsTrivialOn ℚ] in
lemma Regular.smul (hs : Regular D v S) {r} (hr : v r ≤ 1) {a} (ha : a ∈ S) :
    r • a ∈ S := by
  rw [D.smul_def]
  exact S.mul_mem (hs.integral r hr).1 ha

private lemma beta_good (hs : Regular D v S)
    (hp : v p ≤ 1) (hq : v q ≤ 1) (hd : v (disc p q) = 1) :
    beta D p q ∈ S := by
  rw [beta, Ring.inverse_eq_inv]
  refine hs.smul (by rw [map_inv₀, hd, inv_one]) (S.sub_mem ?_ ?_)
  · exact hs.smul (by rwa [map_mul, val_num, one_mul]) (hs.integral q hq).2
  · exact hs.smul (by rwa [map_mul, val_num, one_mul]) (hs.integral p hp).2

private lemma beta_bad (hl : ∀ a, D.logDx a ∈ L)
    (hd : disc p q ≠ 0) (hq : q ≠ 0) (hpq : v p ^ 3 = v q ^ 2) :
    ∃ s : K, v p ^ 2 * v s ^ 4 ≤ 1 ∧ ∃ a ∈ L, beta D p q = s • a := by
  have hne : 27 * q ≠ 0 := mul_ne_zero (by norm_num) hq
  refine ⟨p / (27 * q), ?_, (3:K) • D.logDx p - D.logDx (disc p q), ?_, ?_⟩
  · rw [map_div₀, map_mul, val_num, one_mul, div_pow, ← mul_div_assoc, div_le_iff₀
      (pow_pos (v.pos_iff.mpr hq) _), one_mul, ← pow_add]
    rw [show 2 + 4 = 3*2 by rfl, pow_mul, hpq, ← pow_mul]
  · rw [D.smul_def, map_ofNat]
    exact L.sub_mem (L.mul_mem (ofNat_mem _ _) (hl p)) (hl _)
  · apply smul_right_injective _ hne
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hne, beta_log D hd]

lemma ks_regular (hv : Function.Surjective v) (hs : Regular D v S)
    {c h : K} {x y : Fin n → K}
    (hc : v c ≤ 1) (hd : disc p q ≠ 0)
    (ha : ∀ i, Aff p q (x i) (y i)) (hb : Bar D p q)
    (hbound : CuspBound v p q h (n+2)) :
    ks D c p q h x y ∈ S := by
  rw [ks, mul_smul]
  refine hs.smul hc ?_
  rcases hbound with ⟨hp, hq, hh, hg⟩ | ⟨hpq, hδ, hh⟩
  · obtain ⟨t, ht, r, hr, e⟩ := rep_wed x y 1 fun i =>
      rep_good hv hs hb hp hq hg (ha i)
    rw [e]
    rw [one_pow, one_mul] at ht
    have ht' : v t ≤ 1 := le_of_not_gt fun g => (one_lt_pow₀ g (by decide : 4 ≠ 0)).not_ge ht
    exact hs.smul hh (S.mul_mem (beta_good hs hp hq hg) (hs.smul ht' hr))
  have hp3 := lt_of_le_of_lt zero_le hδ
  have hp : 0 < v p := zero_le.lt_of_ne' (fun e => by simp [e] at hp3)
  have hq : q ≠ 0 := fun e => by rw [hpq, e, map_zero] at hp3; simp at hp3
  obtain ⟨L, _, hl, hclear⟩ := D.exists_log_subring v hv S hs.sign hs.integral
  obtain ⟨t, ht, r, hr, e⟩ := rep_wed x y (v p) fun i =>
    rep_log hl hb (ha i) hp
  obtain ⟨s, hs', a, ha', e'⟩ := beta_bad hl hd hq hpq
  rw [e, e', mul_smul_comm, smul_mul_assoc, smul_smul t, smul_smul]
  refine hclear _ ?_ _ (L.mul_mem ha' hr)
  apply lt_of_not_ge
  intro hz
  have hg : v p ^ (n+2) * v (t * s) ^ 4 ≤ 1 := by
    rw [pow_add, map_mul, mul_pow, mul_mul_mul_comm]
    exact (mul_le_of_le_one_left zero_le ht).trans hs'
  apply hh.not_ge
  calc
    _ ≤ v p ^ (n+2) * v (h * (t*s)) ^ 4 := le_mul_of_one_le_right zero_le (one_le_pow₀ hz)
    _ = v h ^ 4 * (v p ^ (n+2) * v (t * s) ^ 4) := by rw [map_mul, mul_pow, mul_left_comm]
    _ ≤ _ := mul_le_of_le_one_right zero_le hg

end Val

/-! ## Extension criterion on a compactification (properness not needed) -/

open AlgebraicGeometry

attribute [local instance] Scheme.fieldGeneric

variable {S : LogSch} (X : LogFam S) [IsIntegral X.X]

local notation "η" => genericPoint X.X
local notation "K" => X.X.Os η

lemma exists_global_ks
    (noeth : ∀ z, IsNoetherianRing (X.X.Os z))
    (normal : ∀ z, IsIntegrallyClosed (X.X.Os z))
    (vb : ∀ i, (X.diff.piece i).VB)
    (rat : ∀ z, ℚ →+* (X.X.Os z)) [CharZero K]
    (c : ℚ) {p q h : K} (x y : Fin n → K)
    (hd : disc p q ≠ 0)
    (ha : ∀ i, Aff p q (x i) (y i)) (hb : Bar (X.diff.stalk η) p q)
    (bound : ∀ v : Valuation K ℤᵐ⁰, v.IsTrivialOn ℚ → CuspBound v p q h (n+2)) :
    ∃ s, X.rawVal (n+1) s η = ks (X.diff.stalk η) (rat η c) p q h x y := by
  apply X.exists_rawVal_of_dvr vb noeth normal _ (ks_mem _ _ _ _ _ _ _)
  intro z hz
  let g := genericGen z
  let j := X.X.generizationOs g.specializes
  let := j.toAlgebra
  have := X.X.genericFraction z
  let m := IsDiscreteValuationRing.maximalIdeal (X.X.Os z)
  let v := m.valuation K
  have hrat (r : ℚ →+* K) (a) : v (r a) ≤ 1 := by
    rw [Subsingleton.elim r (j.comp (rat z))]
    exact m.valuation_le_one _
  have ht := Valuation.IsTrivialOn.of_le_one v (hrat (algebraMap ℚ K))
  let f := X.generization g
  refine ks_regular (v := v) (S := f.f.range)
    (m.valuation_surjective K) ⟨?_, ?_⟩ (hrat _ c) hd ha hb (bound v ht)
  · rintro _ ⟨r, rfl⟩
    exact ⟨_, f.map_sign r⟩
  · intro a hva
    obtain ⟨b, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one hva
    refine ⟨⟨_, X.generization_of g b⟩, ⟨_, (f.map_d ((X.diff.stalk z).of b)).trans ?_⟩⟩
    rw [show f.f ((X.diff.stalk z).of b) = _ from X.generization_of g b, Diff.d_of]
    rfl

private lemma bar_eval {A : Type} [CommRing A] {F : Type} [Field F]
    (j : ℚ →+* A) {z : Fin 1 → A} (hz : j.FormalChart z)
    (g : A →+* F) {P : Prelog F} (D : Diff P) (a b : A) :
    Bar D (g a) (g b) := by
  let := j.toAlgebra
  let := Module.compHom D.Forms g
  let := Module.compHom D.Forms j
  let d : Derivation ℚ A D.Forms := {
    toLinearMap := (D.Dx.comp g.toAddMonoidHom).toRatLinearMap
    map_one_eq_zero' := by
      change D.Dx (g 1) = 0
      rw [map_one, ← D.d_of, map_one, D.cdga.d_one]
    leibniz' := by
      intro r s
      change D.Dx (g (r*s)) = _
      rw [map_mul]
      exact dx_mul D _ _ }
  have hz' : (algebraMap ℚ A).FormalChart z := hz
  have h (u) : ∃ c : F, D.Dx (g u) = c • D.Dx (g (z 0)) := by
    have e := hz'.basis.sum_repr (KaehlerDifferential.D ℚ A u)
    rw [Fin.sum_univ_one, hz'.basis_apply] at e
    have e' := congrArg d.liftKaehlerDifferential e
    rw [map_smul, d.liftKaehlerDifferential_comp_D, d.liftKaehlerDifferential_comp_D] at e'
    exact ⟨g _, e'.symm⟩
  obtain ⟨e, he⟩ := h a
  obtain ⟨f, hf⟩ := h b
  have h0 := D.cdga.mul_self_odd odd_one (D.Dx_mem (g (z 0)))
  constructor <;> rw [beta, he, hf] <;>
    simp only [smul_mul_assoc, sub_mul, mul_smul_comm, h0, smul_zero, sub_self]

/-! ## The differential for a rational cusp form -/

open CategoryTheory UpperHalfPlane CongruenceSubgroup ModularForm

/-- Rational function representing a cusp form divided by the scaling unit,
including bounds at all valuations as in `KSBase`. -/
structure Input {M : ℕ} (T : KSModel M) (n : ℕ) where
  f : CuspForm (Gamma1 M) ((n : ℤ)+2)
  h : T.Y.X.Raw
  reg : T.Y.X.RegOn Set.univ h
  eqn (z) : (T.u z).val.eval h = f z / T.s z ^ (n+2)
  bound {F : Type} [Field F] [CharZero F]
      (v : Valuation F ℤᵐ⁰) (_hv : v.IsTrivialOn ℚ) (w : T.Y.X.pt F) :
      CuspBound v (w.eval T.p) (w.eval T.q) (w.eval h) (n+2)

variable {M : ℕ}

lemma exists_input (T : KSModel M) (f : CuspForm (Gamma1 M) ((n : ℤ)+2))
    (hf : ∀ i, ∃ r : ℚ, (r : ℂ) = (qExpansion 1 f).coeff i) :
    ∃ A : Input T n, A.f = f := by
  obtain ⟨h, hr, he, hb⟩ := T.cusp (n+2) f hf
  exact ⟨⟨f, h, hr, he, hb⟩, rfl⟩

section

variable (T : KSModel M)
variable {R : Type} [CommRing R]

abbrev base (w : (T.kuga n).X.pt R) : T.Y.X.pt R :=
  (T.kBase n).hom.pt w

abbrev proj (w : (T.kuga n).X.pt R) (i : Fin n) : T.E.alg.X.pt R :=
  (T.kProj i).hom.pt w

/-- Test in the affine coordinate chart away from `y=0`. -/
structure Good (w : (T.kuga n).X.pt R) : Prop where
  aff (i) : Set.range (proj T w i).hom ⊆ T.aff
  unit (i) : IsUnit ((proj T w i).ev T.y)

lemma unit_disc (w : T.Y.X.pt R) :
    IsUnit (disc (w.ev T.p) (w.ev T.q)) := by
  by_contra hn
  obtain ⟨I, hI, h⟩ := exists_max_ideal_of_mem_nonunits hn
  let j := algebraMap R (Localization.AtPrime I)
  suffices IsUnit (j (disc (w.ev T.p) (w.ev T.q))) from
    (IsLocalization.AtPrime.isUnit_to_map_iff _ I _).mp this h
  rw [map_disc, ← w.ev_map j (T.reg_p.mono (Set.subset_univ _)),
    ← w.ev_map j (T.reg_q.mono (Set.subset_univ _)),
    (w.map j).ev_eq_eval (T.reg_p _ trivial), (w.map j).ev_eq_eval (T.reg_q _ trivial),
    Scheme.pt.eval_def, Scheme.pt.eval_def, ← map_disc]
  exact (T.disc _).map _

variable {T} {R' : Type} [CommRing R']

lemma Good.map {w : (T.kuga n).X.pt R} (hw : Good T w) (g : R →+* R') :
    Good T (w.map g) where
  aff i := by
    rintro _ ⟨a, rfl⟩
    exact hw.aff i ⟨Sp.map g a, rfl⟩
  unit i := by
    rw [proj, Scheme.pt.pt_map, Scheme.pt.ev_map _ _ (T.reg_y.mono (hw.aff i))]
    exact (hw.unit i).map _

lemma Good.mem [IsLocalRing R] {w : (T.kuga n).X.pt R} (hw : Good T w) (i : Fin n) :
    (proj T w i).support ∈ T.aff :=
  hw.aff i ⟨_, rfl⟩

/-- Evaluation of the cubic expression. -/
def atKS (A : Input T n) {P : Prelog R} (D : Diff P)
    (w : (T.kuga n).X.pt R) : D.Forms :=
  ks D ((T.Y.π.pt (base T w)).toRingHom (3/(2*M)))
    ((base T w).ev T.p) ((base T w).ev T.q) ((base T w).ev A.h)
    (fun i => (proj T w i).ev T.x) (fun i => (proj T w i).ev T.y)

lemma map_atKS (A : Input T n) {P : Prelog R} (D : Diff P) {Q : Prelog R'} (E : Diff Q)
    (g : R →+* R') (f : D.cdga.Hom E.cdga)
    (hf : ∀ a, f.f (D.of a) = E.of (g a))
    {w : (T.kuga n).X.pt R} (hw : Good T w) :
    f.f (atKS A D w) = atKS A E (w.map g) := by
  unfold atKS
  rw [map_ks D E g f hf _ _ _ _ _ _ (unit_disc T _) hw.unit]
  rw [show base T (w.map g) = (base T w).map g from Scheme.pt.pt_map ..]
  rw [Scheme.pt.ev_map _ _ (T.reg_p.mono (Set.subset_univ _)),
    Scheme.pt.ev_map _ _ (T.reg_q.mono (Set.subset_univ _)),
    Scheme.pt.ev_map _ _ (A.reg.mono (Set.subset_univ _))]
  congr 1
  · exact DFunLike.congr_fun
      (Subsingleton.elim (g.comp (T.Y.π.pt (base T w)).toRingHom) _) _
  · funext i
    rw [proj, Scheme.pt.pt_map, Scheme.pt.ev_map _ _ (T.reg_x.mono (hw.aff i))]
    rfl
  · funext i
    rw [proj, Scheme.pt.pt_map, Scheme.pt.ev_map _ _ (T.reg_y.mono (hw.aff i))]
    rfl

lemma Good.affine {F : Type} [Field F] {w : (T.kuga n).X.pt F} (hw : Good T w)
    (i : Fin n) :
    Aff ((base T w).ev T.p) ((base T w).ev T.q) ((proj T w i).ev T.x) ((proj T w i).ev T.y) := by
  refine ⟨(hw.unit i).ne_zero, ?_⟩
  have e : T.E.alg.π.pt (proj T w i) = base T w := by
    rw [proj, ← Scheme.pt.pt_comp, T.kProj_over]
  rw [(proj T w i).ev_eq_eval (T.reg_y _ (hw.mem i)),
    (proj T w i).ev_eq_eval (T.reg_x _ (hw.mem i)),
    (base T w).ev_eq_eval (T.reg_p _ trivial),
    (base T w).ev_eq_eval (T.reg_q _ trivial), ← e,
    Scheme.pt.eval_pt T.E.alg.π, Scheme.pt.eval_pt T.E.alg.π]
  have hc := congrArg (proj T w i).evalOs (T.cubic (hw.mem i))
  rw [map_pow, map_sub, map_sub, map_mul, map_mul, map_pow, map_ofNat] at hc
  exact hc

lemma bar_ks {F : Type} [Field F] {P : Prelog F} (D : Diff P) (w : T.Y.X.pt F) :
    Bar D (w.ev T.p) (w.ev T.q) := by
  have hex := (T.Y.π.smoothAt w.support).exists_chart
  rw [T.dim_Y] at hex
  obtain ⟨z, hz⟩ := hex
  rw [w.ev_eq_eval (T.reg_p _ trivial), w.ev_eq_eval (T.reg_q _ trivial)]
  exact bar_eval _ (Sp.chart_iff.mp hz).2 w.evalOs D _ _

end

variable {T : KSModel M}
variable (A : Input T n) (j : (T.kuga n).X ⟶ X.X)

/-- A form matching the cubic expression, checked on stalks. -/
def IsKS (s : X.secCx.E (n+1)) : Prop :=
  ∀ z (w : (T.kuga n).X.pt (X.X.Os z)),
    j.pt w = X.X.ptOs z → Good T w →
    X.rawVal (n+1) s z = atKS A (X.diff.stalk z) w

/-- Extension to a compactification. -/
lemma exists_isKS [Mono j]
    (noeth : ∀ z, IsNoetherianRing (X.X.Os z))
    (normal : ∀ z, IsIntegrallyClosed (X.X.Os z))
    (vb : ∀ i, (X.diff.piece i).VB)
    (rat : ∀ z, ℚ →+* (X.X.Os z)) :
    ∃ s, IsKS X A j s := by
  have : CharZero K := charZero_of_injective_ringHom (rat η).injective
  suffices ∃ s, ∀ w : (T.kuga n).X.pt K,
      j.pt w = X.X.ptOs η → Good T w →
      X.rawVal (n+1) s η = atKS A (X.diff.stalk η) w by
    obtain ⟨s, hs⟩ := this
    refine ⟨s, fun z w hj hw => ?_⟩
    let g := genericGen z
    let i := X.X.generizationOs g.specializes
    have ej : j.pt (w.map i) = X.X.ptOs η := by
      rw [Scheme.pt.pt_map, hj]
      exact X.X.ptOs_map_generizationOs _
    apply (X.generization_embeds g (fun l => vb l z)).injective
    rw [X.generization_raw g (X.rawVal_reg s trivial),
      map_atKS A _ _ i _ (X.generization_of g) hw]
    exact hs _ ej (hw.map _)
  by_cases hy : ∃ w : (T.kuga n).X.pt K, j.pt w = X.X.ptOs η ∧ Good T w
  swap
  · exact ⟨0, fun w hj hw => False.elim (hy ⟨w, hj, hw⟩)⟩
  obtain ⟨w, hj, hw⟩ := hy
  let b := base T w
  obtain ⟨s, hs⟩ : ∃ s, X.rawVal (n+1) s η = atKS A (X.diff.stalk η) w := by
    rw [atKS, Subsingleton.elim (T.Y.π.pt b).toRingHom (rat η)]
    refine exists_global_ks X noeth normal vb rat _ _ _
      (unit_disc T b).ne_zero hw.affine (bar_ks _ b) ?_
    intro v hv
    rw [b.ev_eq_eval (T.reg_p _ trivial), b.ev_eq_eval (T.reg_q _ trivial),
      b.ev_eq_eval (A.reg _ trivial)]
    exact A.bound v hv b
  refine ⟨s, fun w' hj' _ => ?_⟩
  rwa [j.pt_injective (hj'.trans hj.symm)]

variable {X A j}
variable {R : Type} [CommRing R] [IsLocalRing R]

lemma Good.of_map {R' : Type} [CommRing R'] [IsLocalRing R']
    (w : (T.kuga n).X.pt R) (g : R →+* R') [IsLocalHom g]
    (h : Good T (w.map g)) : Good T w := by
  have ha (i) : Set.range (proj T w i).hom ⊆ T.aff := by
    rintro _ ⟨z, rfl⟩
    apply ((proj T w i).specializes_support z).mem_open T.aff.isOpen
    rw [← (proj T w i).support_map g, proj, ← Scheme.pt.pt_map]
    exact h.mem i
  refine ⟨ha, fun i => ?_⟩
  rw [← isUnit_map_iff g, ← (proj T w i).ev_map g (T.reg_y.mono (ha i)),
    proj, ← Scheme.pt.pt_map]
  exact h.unit i

omit [IsIntegral X.X] in
/-- Formula in local rings. -/
lemma IsKS.map [IsOpenImmersion j]
    {s} (hs : IsKS X A j s)
    {P : Prelog R} (D : Diff P)
    (z : X.X) (g : X.X.Os z →+* R) [IsLocalHom g]
    (f : (X.diff.stalk z).cdga.Hom D.cdga)
    (hf : ∀ a, f.f ((X.diff.stalk z).of a) = D.of (g a))
    {w : (T.kuga n).X.pt R} (hw : Good T w)
    (ej : j.pt w = (X.X.ptOs z).map g) :
    f.f (X.rawVal (n+1) s z) = atKS A D w := by
  have hz : (X.X.ptOs z).support ∈ Set.range j := by
    rw [← (X.X.ptOs z).support_map g, ← ej, Scheme.pt.support_pt]
    exact Set.mem_range_self _
  let w' := (X.X.ptOs z).lift j hz
  have ej' : j.pt w' = X.X.ptOs z := Scheme.pt.pt_lift _ _ hz
  have e : w'.map g = w := j.pt_injective (by rw [Scheme.pt.pt_map, ej', ej])
  have hw' := Good.of_map w' g (e.symm ▸ hw)
  rw [hs z w' ej' hw', map_atKS A _ D g f hf hw', e]

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga.Cubic
