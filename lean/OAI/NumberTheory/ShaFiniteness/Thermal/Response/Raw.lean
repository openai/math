module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Grid.Law
public import OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Gate

/-!
## Response of a thermal leg to a fresh flag
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}


section Exp
omit [FlagTheory.{u}]

/-- Continuous thermal slope at the origin. -/
def pulse (a s x : ℝ) := x * dslope exp 0 (a * (s * x))

lemma pulse_limit {B : Type*} {u : Filter B} {s x : B → ℝ} {v}
    (a : ℝ) (hs : Tendsto s u (𝓝 0)) (hx : Tendsto x u (𝓝 v)) :
    Tendsto (fun b => pulse a (s b) (x b)) u (𝓝 v) := by
  have h := (hs.mul hx).const_mul a
  rw [zero_mul, mul_zero] at h
  simpa [pulse] using! hx.mul ((continuousAt_dslope_same.mpr differentiableAt_exp).tendsto.comp h)

lemma pulse_eq (a s x) : a * s * pulse a s x = exp (a * (s * x)) - 1 := by
  simpa [pulse, mul_assoc] using sub_smul_dslope exp 0 (a * (s * x))

lemma pulse_div {a s} (ha : a ≠ 0) (hs : s ≠ 0) (x) :
    pulse a s x = (exp (a * (s * x)) - 1) / (a*s) :=
  (eq_div_iff (mul_ne_zero ha hs)).mpr ((mul_comm ..).trans (pulse_eq ..))

end Exp

namespace Bin
variable (b : Bin D) (n : ℕ) (l : Option ι) (s : ℝ)

def after (T : F L) := cadd (b.X.x l) (dil s (D.send (b.j n) T))

def post (T : F L) := mass (α p l) (b.after n l s T)

def postM (T : F L) (x : L) :=
  b.post n l s T x - b.post n l s T b.I.fst

def reply (T : F L) (x : L) :=
  (b.postM n l s T x - b.m l x) / (α p l * s)

@[simp] lemma reply_zero (x) : b.reply n l s 0 x = 0 := by
  simp [reply, postM, post, after, Input.send_zero, m, Lab.μ]

@[simp] lemma reply_left (T) : b.reply n l s T b.I.fst = 0 := by simp [reply, postM]

variable {s} {T T' : F L}

lemma after_cap (h : Capped T) : Capped (b.after n l s T) :=
  (b.X.cap _).cadd ((D.send_cap _ h).dil _)

lemma post_shift (hs : 0 < s) (c : Capped T) (z : ℝ) (x) :
    b.postM n l s (shift T z) x =
      exp (α p l * (s * z)) * b.postM n l s T x := by
  have e (y) :
      b.post n l s (shift T z) y = exp (α p l * (s*z)) * b.post n l s T y := by
    rw [post, show b.after n l s (shift T z) = shift (b.after n l s T) (s*z) by
        simp [after, Input.send_shift, dil_shift hs.le, cadd_shift_right],
      post, mass, mass, pot_shift _ (b.after_cap n l c), mul_left_comm]
  rw [postM, e, e, ← mul_sub, postM]

lemma reply_shift (hs : 0 < s) (c : Capped T) (z : ℝ) (x) :
    b.reply n l s (shift T z) x =
      exp (α p l * (s * z)) * b.reply n l s T x + pulse (α p l) s z * b.m l x := by
  rw [reply, b.post_shift n l hs c, reply, pulse_div (α_ne p l) hs.ne']
  ring

lemma reply_anchor (hs : 0 < s) (z : ℝ) (x) :
    b.reply n l s (anchor z) x = pulse (α p l) s z * b.m l x := by
  rw [anchor, b.reply_shift n l hs capped_zero, reply_zero, mul_zero, zero_add]

lemma d_reply (s T) (I : Seg L) :
    I.d (b.reply n l s T) =
      (I.d (pot (α p l) (b.after n l s T)) - I.d (pot (α p l) (b.X.x l))) / s := by
  simp only [Seg.d, reply, ← sub_div, postM, m, sub_sub_sub_comm _ (_ - _),
    sub_sub_sub_cancel_right, post, Lab.μ, mass, ← mul_sub]
  rw [mul_div_mul_left _ _ (α_ne p l)]

lemma d_reply_mono (hs : 0 < s) (c : Capped T) (c' : Capped T') (h : T ≤ T') (I : Seg L) :
    I.d (b.reply n l s T) ≤ I.d (b.reply n l s T') := by
  rw [d_reply, d_reply]
  exact div_le_div_of_nonneg_right (sub_le_sub_right
    (pot_mono _ (b.after_cap n l c) (b.after_cap n l c') (cadd_mono le_rfl
      (dil_mono _ (D.send_mono _ h))) I) _) hs.le

lemma reply_mono (hs : 0 < s) (c : Capped T) (c' : Capped T') (h : T ≤ T') {x} (hx : x ∈ b.I) :
    b.reply n l s T x ≤ b.reply n l s T' x := by
  simpa [Seg.d] using b.d_reply_mono n l hs c c' h (b.I.left hx)

lemma reply_dil (hs : 0 < s) {d : ℝ} (hd : 0 < d) (T x) :
    b.reply n l s (dil d T) x = d * b.reply n l (s*d) T x := by
  have e : b.post n l s (dil d T) = b.post n l (s*d) T := by
    simp [post, after, Input.send_dil, dil_mul hs.le hd.le]
  rw [reply, postM, e, reply, postM, ← mul_assoc, ← div_div _ _ d, mul_div_cancel₀ _ hd.ne']

variable {U : L}

lemma post_gate (s) (c : Capped T) (ht : Lives D.base T) (hu : U ∈ D.base) :
    b.postM n l s T (b.gate n U) = b.m l b.I.snd * mass (α p l) (dil s T) U := by
  rw [postM, post, after, ← D.send_dil, ← D.mass_send (b.j n) (α p l) (c.dil s)]
  exact mass_factor D.S (b.disjoint n) (b.supp n l) (D.send_on _ (ht.dil s))
    (b.left n) (b.right n) (D.copy_on_base hu _) (b.X.cap _) (D.send_cap _ (c.dil s))
    (α_ne p l)

lemma reply_gate (hs : 0 < s) (c : Capped T) (ht : Lives D.base T) (hu : U ∈ D.base)
    {f g} (rf : D.Reads l T f) (rg : D.Reads l (indic U) g) :
    b.reply n l s T (b.gate n U) =
      b.m l b.I.snd * D.law l (fun x => g x * pulse (α p l) s (f x)) := by
  have e : D.law l g = len U := rg.law.trans (len_ind _)
  rw [reply, b.post_gate n l s c ht hu, rf.mass rg (α_ne p l) hs.le c,
    b.m_gate n hu, ← mul_sub, mul_div_assoc, ← e, ← Read.sub, ← Read.div]
  congr 1
  refine Read.congr _ fun x => ?_
  rw [pulse_div (α_ne p l) hs.ne']
  ring


lemma postM_eq (hs : 0 < s) (T x) :
    b.postM n l s T x = b.m l x + (α p l * s) * b.reply n l s T x := by
  rw [reply, mul_div_cancel₀ _ (mul_ne_zero (α_ne p l) hs.ne'), add_sub_cancel]

def shock (c : ℝ) (R : F L) (X : ι → F L) (x : L) :=
  (b.postM n none (b.t*c) R x - 𝔼 i, b.postM n (some i) (b.t*c) (X i) x) / (K p * (b.t*c))

lemma shock_eq {c : ℝ} (hc : 0 < c) (R X x) :
    b.shock n c R X x = b.charge x / c - θ p * b.reply n none (b.t*c) R x -
      ρ p * (𝔼 i, b.reply n (some i) (b.t*c) (X i) x) := by
  have hs := mul_pos b.pos hc
  simp only [shock, b.postM_eq n _ hs, α, Finset.expect_add_distrib, ← Finset.mul_expect,
    ← K_ρ, ← K_θ, charge, g_eq]
  field_simp [(K_pos p).ne', b.pos.ne']
  ring

lemma shock_sub {c : ℝ} (hc : 0 < c) (R X) :
    Submod (b.shock n c R X) := by
  have h (l) (T) (x y) :
      b.postM n l (b.t*c) T x + b.postM n l (b.t*c) T y =
      α p l * (pot (α p l) (b.after n l (b.t*c) T) x + pot (α p l) (b.after n l (b.t*c) T) y) -
        2 * b.post n l (b.t*c) T b.I.fst := by
    rw [postM, postM, sub_add_sub_comm, ← two_mul, post, mass, mass, ← mul_add]
  intro x y
  unfold shock
  rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm _ _ _ (𝔼 i, _)]
  refine div_le_div_of_nonneg_right (sub_le_sub ?_ ?_)
    (mul_pos (K_pos p) (mul_pos b.pos hc)).le
  · rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonpos_left (pot_supermod ..) (α_neg p).le) _
  · rw [← Finset.expect_add_distrib, ← Finset.expect_add_distrib]
    refine avg_le fun i => ?_
    rw [h,h]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left (pot_supermod ..) (α_pos p i).le) _

end Bin
end OAI.NumberTheory.ShaFiniteness.Thermal
