module
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal

structure Fog where
  v : AbsoluteValue ℂ ℝ
  nonarch : IsNonarchimedean v
  s : ℂ
  pos : 0 < v s
  lt : v s < 1

namespace Fog
variable (p : Fog)

/-- Basic radius power. -/
def r (i : ℤ) : ℝ := p.v p.s ^ i

/-- The closed disk around 0 at depth i. -/
def B (i : ℤ) (a : ℂ) : Prop := p.v a ≤ p.r i

def Same (i : ℤ) (a b : ℂ) : Prop := p.B i (a - b)

def Tight (i : ℤ) (a : ℂ) : Prop := p.v a = p.r i

theorem rpos (i) : 0 < p.r i := zpow_pos p.pos i

theorem anti : StrictAnti p.r := zpow_right_strictAnti₀ p.pos p.lt

theorem r_zero : p.r 0 = 1 := zpow_zero _
theorem r_add (i j) : p.r (i + j) = p.r i * p.r j := zpow_add₀ p.pos.ne' i j
theorem r_neg (i) : p.r (-i) = (p.r i)⁻¹ := zpow_neg _ _
theorem r_mul (i : ℤ) (n : ℕ) : p.r (i * n) = p.r i ^ n := by rw [r,zpow_mul,zpow_natCast]; rfl
theorem ts : p.Tight 1 p.s := (zpow_one _).symm
theorem t1 : p.Tight 0 1 := by unfold Tight; rw [map_one,r_zero]
theorem b0 (i) : p.B i 0 := by unfold B; rw [map_zero]; exact (p.rpos i).le
theorem b1 : p.B 0 1 := le_of_eq p.t1
theorem bnat (n : ℕ) : p.B 0 n := by
  unfold B; rw [r_zero]
  exact p.nonarch.apply_natCast_le_one (by simp) (map_one _)
theorem ble {a} : p.B 0 a ↔ p.v a ≤ 1 := by rw [B,r_zero]
theorem teq {a} : p.Tight 0 a ↔ p.v a = 1 := by rw [Tight,r_zero]

variable {p} {i j : ℤ} {a b c : ℂ}

theorem Tight.down (ha : p.Tight i a) : p.B i a := le_of_eq ha
theorem Tight.ne (ha : p.Tight i a) : a ≠ 0 := by
  intro e
  unfold Tight at ha; rw [e,map_zero] at ha
  exact (p.rpos i).ne ha
theorem Tight.neg (ha : p.Tight i a) : p.Tight i (-a) := by rw [Tight,p.v.map_neg]; exact ha

theorem Tight.mul (ha : p.Tight i a) (hb : p.Tight j b) : p.Tight (i+j) (a*b) := by
  rw [Tight,map_mul,ha,hb,p.r_add]
theorem Tight.mul₀ (ha : p.Tight 0 a) (hb : p.Tight i b) : p.Tight i (a*b) :=
  zero_add i ▸ ha.mul hb
theorem Tight.inv (ha : p.Tight i a) : p.Tight (-i) a⁻¹ := by rw [Tight,map_inv₀,ha,p.r_neg]
theorem Tight.div (ha : p.Tight i a) (hb : p.Tight j b) : p.Tight (i-j) (a/b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]; exact ha.mul hb.inv
theorem Tight.pow (ha : p.Tight i a) (n : ℕ) : p.Tight (i*n) (a^n) := by
  rw [Tight,map_pow,ha,p.r_mul]
theorem Tight.pow₀ (ha : p.Tight 0 a) (n : ℕ) : p.Tight 0 (a^n) := zero_mul (n : ℤ) ▸ ha.pow n
theorem Tight.zpow (ha : p.Tight i a) (n : ℤ) : p.Tight (i*n) (a^n) := by
  rw [Tight,map_zpow₀,ha]; exact (zpow_mul _ i n).symm

theorem B.mono (ha : p.B i a) (h : j ≤ i) : p.B j a := le_trans ha (p.anti.antitone h)
theorem B.add (ha : p.B i a) (hb : p.B i b) : p.B i (a+b) :=
  (p.nonarch a b).trans <| max_le ha hb
theorem B.neg (ha : p.B i a) : p.B i (-a) := by rw [B,p.v.map_neg]; exact ha

theorem B.sub (ha : p.B i a) (hb : p.B i b) : p.B i (a-b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

theorem B.mul (ha : p.B i a) (hb : p.B j b) : p.B (i+j) (a*b) := by
  rw [B,map_mul,p.r_add]
  exact mul_le_mul ha hb (p.v.nonneg _) (p.rpos _).le

theorem B.lmul (ha : p.B 0 a) (hb : p.B i b) : p.B i (a*b) := zero_add i ▸ ha.mul hb
theorem B.rmul (ha : p.B i a) (hb : p.B 0 b) : p.B i (a*b) := add_zero i ▸ ha.mul hb
theorem B.pow (ha : p.B i a) (n : ℕ) : p.B (i*n) (a^n) := by
  rw [B,map_pow,p.r_mul]
  exact pow_le_pow_left₀ (p.v.nonneg _) ha n
theorem B.pow₀ (ha : p.B 0 a) (n : ℕ) : p.B 0 (a^n) := zero_mul (n : ℤ) ▸ ha.pow n

theorem B.div (ha : p.B i a) (hb : p.Tight j b) : p.B (i-j) (a/b) := by
  rw [div_eq_mul_inv,sub_eq_add_neg]
  exact ha.mul hb.inv.down

theorem B.div₀ (ha : p.B i a) (hb : p.Tight 0 b) : p.B i (a/b) := sub_zero i ▸ ha.div hb
theorem bsum {ι : Type*} {s : Finset ι} {f : ι → ℂ} (h : ∀ x ∈ s, p.B i (f x)) :
    p.B i (∑ x ∈ s, f x) := by
  exact Finset.sum_induction _ _ (fun _ _ => B.add) (p.b0 i) h

theorem Tight.add (ha : p.Tight i a) (hb : p.B j b) (h : i < j) : p.Tight i (a+b) := by
  have hl : p.v b < p.v a := ha ▸ lt_of_le_of_lt hb (p.anti h)
  exact (p.nonarch.add_eq_left_of_lt p.v.map_neg hl).trans ha

@[refl] theorem Same.refl (a : ℂ) : p.Same i a a := by rw [Same,sub_self]; exact p.b0 i
@[symm] theorem Same.symm (h : p.Same i a b) : p.Same i b a := by
  rw [Same, ← neg_sub]; exact B.neg h
theorem Same.mono (h : p.Same i a b) (h' : j ≤ i) : p.Same j a b := B.mono h h'
theorem Same.trans (h : p.Same i a b) (k : p.Same i b c) : p.Same i a c := by
  rw [Same, ← sub_add_sub_cancel a b c]
  exact B.add h k

instance : Trans (p.Same i) (p.Same i) (p.Same i) := ⟨Same.trans⟩

theorem Same.tight (h : p.Same j a b) (hb : p.Tight i b) (hij : i < j) : p.Tight i a := by
  simpa using hb.add h hij
theorem Same.bound (h : p.Same j a b) (hb : p.B i b) (hij : i ≤ j) : p.B i a := by
  simpa using B.add hb (B.mono h hij)
theorem Same.from (ha : p.B i a) (hb : p.B i b) : p.Same i a b := ha.sub hb
theorem Same.neg (h : p.Same i a b) : p.Same i (-a) (-b) := by
  rw [Same,neg_sub_neg]
  exact h.symm

variable {d : ℂ}
theorem Same.add (h : p.Same i a b) (k : p.Same i c d) :
    p.Same i (a+c) (b+d) := by
  rw [Same,add_sub_add_comm]; exact B.add h k

theorem Same.sub (h : p.Same i a b) (k : p.Same i c d) :
    p.Same i (a-c) (b-d) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

theorem Same.mulB (h : p.Same i a b) (hc : p.B j c) :
    p.Same (i+j) (a*c) (b*c) := by rw [Same, ← sub_mul]; exact B.mul h hc
theorem Same.mul (h : p.Same i a b) (hc : p.B 0 c) :
    p.Same i (a*c) (b*c) := add_zero i ▸ h.mulB hc
theorem B.same (ha : p.B 0 a) (k : p.Same i c d) :
    p.Same i (a*c) (a*d) := by rw [mul_comm a _,mul_comm a _]; exact k.mul ha
theorem Same.prod (h : p.Same i a b) (k : p.Same i c d)
    (hb : p.B 0 b) (hc : p.B 0 c) :
    p.Same i (a*c) (b*d) :=
  (h.mul hc).trans (hb.same k)

theorem sameSum {ι : Type*} {s : Finset ι} {f g : ι → ℂ} (h : ∀ x ∈ s, p.Same i (f x) (g x)) :
    p.Same i (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  rw [Same, ← Finset.sum_sub_distrib]; exact bsum h

theorem Same.pow (h : p.Same i a b) (ha : p.B 0 a) (hb : p.B 0 b) (n : ℕ) :
    p.Same i (a^n) (b^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.prod h (hb.pow₀ _) ha

end Fog
end OAI.NumberTheory.RankCircuits.Crystal
