module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Program
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Sharp
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Admit

/-!
# Cheap boxes and sharp readings on a tape

Quantifies all the o(n)'s of the geometric estimates at a fixed allowance sqrt n.
Constants are allowed to depend on the fixed spindle, not on the boards or lengths.

-/

open OAI.LinearAlgebra.Langlands

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open NumberField

variable {S : Spindle} {d : Dial} {I : Tags}

lemma slack_one (n : ℕ) : 1 ≤ Calls.slack n :=
  Real.one_le_exp (Real.sqrt_nonneg ..)

/-- Logs of slack multiples are cheap. -/
lemma cheap_log (d : Dial) (A B : ℝ) (hA : 0 ≤ A) (hB : 1 ≤ B) :
    Cheap d.unit (fun j (_ : I j) => Real.log (A * Calls.slack (d.n j) + B)) := by
  refine ((Cheap.const (I := I) (Real.log (A+B))).add (Cheap.self d.unit)).of_le ?_
  intro j _
  let w := Calls.slack (d.n j)
  have hw : 1 ≤ w := slack_one _
  have hB' := zero_lt_one.trans_le hB
  have hp : 0 < w := zero_lt_one.trans_le hw
  have bound : A*w+B ≤ (A+B)*w := by
    rw [add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hB'.le hw)
  refine (Real.log_le_log (show 0 < A*w+B by positivity) bound).trans ?_
  rw [Real.log_mul (by positivity) hp.ne', show Real.log w = _ from Real.log_exp _]
  exact le_rfl

namespace Tape
variable (t : Tape S d)

/-- Any nonnegative box family is soft. -/
lemma soft_box {r : ∀ j, I j → ℝ} (hr : ∀ j i, 0 ≤ r j i)
    (f : ∀ j, I j → (t j).W →+ (t j).R) :
    Soft (P := t.pad) (fun j i => box (t j).red (r j i) (f j i)) := by
  intro k hk
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 := zero_lt_one.trans_le hk'
  let r' j i := r j i / k
  have hr' (j i) : 0 ≤ r' j i := div_nonneg (hr ..) hk0.le
  have e (j i) : k * r' j i = r j i := mul_div_cancel₀ _ hk0.ne'
  refine ⟨(fun j i => box (t j).red (r' j i) (f j i)), ?_, ?_⟩
  · exact Cheap.of_bdd _ fun j i =>
      by simpa only [e j i] using gap_box (hr' j i) (t j).red (f j i) hk'
  · intro j i
    dsimp only
    exact (e j i) ▸ nsmul_box (hr' j i) k


/-- Reduction of hiding to the finite sharp cost estimate. The parameters are B for a
radius multiplier B*slack, m for integer correction, and D for a codec constant. -/
lemma hides_of_sharp {B : ℝ} (hB : 0 ≤ B) (m : ℕ) (D : ℝ)
    {A : Pack t.pad I} {q : Read t.paper I}
    (h : ∀ j i, (q j i).hideCost (copies A j i) ≤
      2 * (t.pad.count j *
        (Module.finrank ℚ S.E * Real.log (6 * (B * Calls.slack (d.n j)) + 1)
          + Module.finrank ℚ S.E * Real.log (2 * (m*D) + 1)))) :
    Hides q A := by
  let deg : ℝ := Module.finrank ℚ S.E
  have hc := cheap_log (I := I) d (6*B) 1 (by positivity) le_rfl
  obtain ⟨C,hC,hc'⟩ := (hc.mul deg).add (Cheap.const (deg * Real.log (2 * (m*D) + 1)))
  refine ⟨2*C, by positivity, fun j i => (h j i).trans ?_⟩
  have hc1 := mul_le_mul_of_nonneg_left (hc' j i) (t.pad.count_pos j).le
  dsimp [Pad.total]
  rw [mul_assoc, mul_left_comm C, ← mul_assoc 6]
  exact mul_le_mul_of_nonneg_left hc1 (by norm_num)

end Tape

/-- Canonical radius for sharp boxes. -/
def Reel.wide (e : Reel S) (n : ℕ) : ℝ :=
  (2*S.c.C + 1) * Calls.slack n * S.c.base ^ e.p

lemma Reel.wide_min (e : Reel S) (n : ℕ) :
    2 * (S.c.C * S.c.base ^ e.p) ≤ e.wide n := by
  rw [← mul_assoc, wide]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg S.c.base_pos.le _)
  have := S.c.C_pos
  exact (le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (slack_one _))

lemma Reel.wide_le (e : Reel S) (n : ℕ) :
    S.c.base ^ e.p * Calls.slack n ≤ e.wide n := by
  rw [mul_comm, wide]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (zero_le_one.trans (slack_one _)) (by linarith only [S.c.C_pos]))
    (pow_nonneg S.c.base_pos.le _)

lemma Reel.wide_nonneg (e : Reel S) (n) : 0 ≤ e.wide n :=
  le_trans (mul_nonneg (pow_nonneg S.c.base_pos.le _) (zero_le_one.trans (slack_one _)))
    (e.wide_le n)

/-- The reading uses a suffix, and the body the corresponding sharp box, within a
subgroup fibre. -/
def Reel.Seen (e : Reel S) (n : ℕ) {κ : Type}
    (q : Reading (κ → e.W)) (A : Body e.W) : Prop :=
  ∃ (H : AddSubgroup e.W) (f : e.W → e.R), Along H f ∧
    (∀ x, x ∈ A ↔ x ∈ H ∧ InBox e.red (e.wide n) (f x)) ∧
    ∀ x y, q.part.same x y ↔
      ∀ k, x k - y k ∈ H ∧ e.hi.suf (f (x k)) = e.hi.suf (f (y k))

lemma Tape.hides_of_seen (t : Tape S d) {A : Pack t.pad I} {q : Read t.paper I}
    (h : ∀ j i, (t j).Seen (d.n j) (q j i) (A j i)) :
    Hides q A := by
  have := S.c.C_pos
  refine t.hides_of_sharp (B := 2*S.c.C+1) (by positivity) 1 S.d.C (fun j i => ?_)
  obtain ⟨_,_,hf,hA,hq⟩ := h j i
  exact (t j).hi_ok.hide_suffix (r := (t j).wide (d.n j)) S.d Nat.one_pos
    (by simpa using (t j).wide_min (d.n j)) le_rfl hf (by simpa using hA) _ hq

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-!
# Passive suffix coordinates

In the kernel of the passive prefix reading, passive data are exactly suffix coordinates
on the designated index set. A row and its active part differ on such inputs by
a suffix dot product.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

section

variable {ι R : Type} [Fintype ι] [CommRing R]

lemma mul_dot_swap (x y z : ι → R) : (x * y) ⬝ᵥ z = y ⬝ᵥ (x * z) :=
  Finset.sum_congr rfl fun i _ => by simp only [Pi.mul_apply]; ring

end

namespace Reel
variable {S : Spindle} (e : Reel S)

def Active (a : e.W) : Prop := e.pass * a = 0

def cut (r : e.W) : e.W := (1 - e.pass) * r

lemma cut_active (r) : e.Active (e.cut r) := by
  rw [Active, cut, ← mul_assoc, mul_sub, mul_one, e.idem, sub_self, zero_mul]

lemma active_iff (a) : e.Active a ↔ e.cut a = a := by
  rw [Active, cut, sub_mul, one_mul, sub_eq_self]

lemma cut_dot (r x) : e.cut r ⬝ᵥ x = r ⬝ᵥ e.cut x :=
  mul_dot_swap ..

lemma cut_mem (x) : e.cut x ∈ e.inner := e.cut_active x

lemma dot_eq (r) {x} (hx : x ∈ e.inner) : r ⬝ᵥ x = e.cut r ⬝ᵥ x := by
  rw [cut_dot, (e.active_iff _).mp hx]

lemma passive_dot {a} (ha : e.Active a) (x) : a ⬝ᵥ e.passive x = 0 := by
  show a ⬝ᵥ (e.pass * x) = 0
  rw [← mul_dot_swap, show e.pass * a = 0 from ha, zero_dotProduct]

lemma onto {r} (hr : PrimitiveVec (e.cut r)) (y : e.R) :
    ∃ x ∈ e.inner, r ⬝ᵥ x = y := by
  obtain ⟨x, hx⟩ := hr.surjective y
  exact ⟨_, e.cut_mem x, (e.cut_dot r x).symm.trans hx⟩

lemma primitive {r} (hr : PrimitiveVec (e.cut r)) : PrimitiveVec r := by
  obtain ⟨x, _, hx⟩ := e.onto hr 1
  exact ⟨x,hx⟩

lemma full {r} (hr : PrimitiveVec (e.cut r)) (t : ℝ) :
    box e.red t (rowDot r) + Body.subgroup e.base = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨y, hy, hy'⟩ := e.onto hr (r ⬝ᵥ x)
  refine ⟨x-y, ?_, y, e.inner_base hy, sub_add_cancel ..⟩
  show InBox _ _ (r ⬝ᵥ _)
  rw [dotProduct_sub, hy', sub_self]
  exact .zero _ (le_max_right ..)

/-- Suffix coordinates on passive positions. -/
def wheels (x : e.W) : S.v → e.tail :=
  fun i => e.hi.suf (e.passive x i)

lemma inj_suf_passive {x} (hx : x ∈ e.base) (i) :
    e.hi.inj (e.hi.suf (e.passive x i)) = e.passive x i := by
  have h : e.hi.top (e.passive x i) = 0 :=
    congrFun (show e.pref (e.passive x) = 0 from hx) i
  rw [e.hi.inj_suf, h, e.hi.sec_zero, sub_zero]

lemma wheels_along : Along e.base e.wheels := by
  intro x y hy
  funext i
  simp only [wheels, map_add, Pi.add_apply]
  exact (congrArg (fun z => e.hi.suf (e.passive x i + z))
    (e.inj_suf_passive hy i).symm).trans (e.hi.suf_add_inj ..)

lemma inj_wheels {x} (hx : x ∈ e.base) (i : S.v) :
    e.hi.inj (e.wheels x i) = e.passive x i :=
  e.inj_suf_passive hx i

lemma passive_zero {x} (hx : x ∈ e.base) {i} (hi : i ∉ S.v) :
    e.passive x i = 0 := by
  have h : e.pass i * e.passive x i = e.passive x i :=
    congrFun (e.passive_passive x) i
  rw [← h, ← e.inj_suf_passive hx i, ← e.hi.inj_tail_mul, e.pass_tail]
  simp [mask, hi]

lemma wheels_inner {x} (hx : x ∈ e.inner) : e.wheels x = 0 := by
  have h : e.passive x = 0 := hx
  funext
  simp [wheels,h]

lemma inner_iff (x) : x ∈ e.inner ↔ x ∈ e.base ∧ e.wheels x = 0 := by
  refine ⟨fun h => ⟨e.inner_base h, e.wheels_inner h⟩, ?_⟩
  rintro ⟨hx, hw⟩
  show e.passive x = 0
  funext i
  by_cases hi : i ∈ S.v
  · simpa only [hw, Pi.zero_apply, map_zero] using (e.inj_wheels hx ⟨i, hi⟩).symm
  · exact e.passive_zero hx hi

lemma wheels_onto (w : S.v → e.tail) :
    ∃ x ∈ e.base, e.wheels x = w := by
  classical
  let g (i) := if h : i ∈ S.v then w ⟨i,h⟩ else 0
  let x : e.W := fun i => e.hi.inj (g i)
  have hx : x ∈ e.prefKer := show e.pref x = 0 from funext fun i => e.hi.top_inj (g i)
  refine ⟨x, e.pref_base hx, ?_⟩
  funext i
  show e.hi.suf (e.pass i * e.hi.inj (g i)) = _
  rw [← e.hi.inj_tail_mul, e.hi.suf_inj, e.pass_tail]
  simp [mask, g, i.property]

lemma wheels_dot {x} (hx : x ∈ e.base) (r : e.W) :
    e.hi.inj ((fun i : S.v => e.hi.tail (r i)) ⬝ᵥ e.wheels x) =
      r ⬝ᵥ e.passive x := by
  let f (i) := r i * e.passive x i
  have hf : ∑ i ∈ S.v, f i = ∑ i, f i :=
    Finset.sum_subset (Finset.subset_univ _) (fun i _ hi =>
      show r i * e.passive x i = 0 by rw [e.passive_zero hx hi, mul_zero])
  change _ = ∑ i, f i
  rw [← hf, ← Finset.sum_attach, dotProduct, map_sum]
  refine Finset.sum_congr (by simp) fun i _ => ?_
  rw [e.hi.inj_tail_mul, e.inj_wheels hx]

lemma row_dot {x} (hx : x ∈ e.base) (r) :
    e.cut r ⬝ᵥ x + e.hi.inj ((fun i : S.v => e.hi.tail (r i)) ⬝ᵥ e.wheels x) = r ⬝ᵥ x := by
  rw [e.wheels_dot hx, cut_dot, ← dotProduct_add]
  congr 1
  show (1-e.pass) * x + e.pass * x = x
  rw [sub_mul, one_mul, sub_add_cancel]

lemma onto₂ {r} (hr : PrimitiveVec (e.cut r)) (y : e.R) (w : S.v → e.tail) :
    ∃ x ∈ e.base, r ⬝ᵥ x = y ∧ e.wheels x = w := by
  obtain ⟨x,hx,hw⟩ := e.wheels_onto w
  obtain ⟨z,hz,hz'⟩ := e.onto hr (y - r ⬝ᵥ x)
  refine ⟨z+x,e.base.add_mem (e.inner_base hz) hx, ?_,?_⟩
  · rw [dotProduct_add, hz', sub_add_cancel]
  · rw [e.wheels_along _ _ hx, e.wheels_inner hz, zero_add, hw]

end Reel

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

end
end

/-! Box and passive-vault lemmas. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

variable {S : Spindle} {d : Dial} {t : Tape S d} {b : Run} {I : Tags}

namespace Tape

variable (t)

/-- Primitive on active projection. -/
def Strong (u : t.Rows I) : Prop :=
  ∀ n i, PrimitiveVec ((t n).cut (u n i))

lemma mem_crate (u : t.Rows I) {r} (hr : 0 ≤ r) (n i x) :
    x ∈ t.crate u r n i ↔ InBox (t n).red (r n) (u n i ⬝ᵥ x) :=
  mem_box (hr n) x

lemma soft_crate (u : t.Rows I) {r : ℕ → ℝ} (hr : 0 ≤ r) : Soft (t.crate u r) :=
  t.soft_box (r := fun n _ => r n) (fun n _ => hr n) _

lemma crate_mono (u : t.Rows I) : Monotone (t.crate u) :=
  fun _ _ h n _ => box_mono (h n)

/-- Canonical wide radius. -/
abbrev wide : ℕ → ℝ := fun n => (t n).wide (d.n n)

lemma wide_nonneg : 0 ≤ t.wide := fun _ => Reel.wide_nonneg ..

variable {t}

lemma Strong.full {u : t.Rows I} (h : t.Strong u) (r : ℕ → ℝ) :
    t.crate u r + blanket t.base = ⊤ :=
  funext fun n => funext fun i => (t n).full (h n i) _

lemma Strong.primitive {u : t.Rows I} (h : t.Strong u) (n i) :
    PrimitiveVec (u n i) := (t n).primitive (h n i)

lemma Strong.along {u : t.Rows I} (h : t.Strong u) {J} (f : Route J I) :
    t.Strong (along f u) := fun _ _ => h ..

variable (t)

lemma vault_inner (A : Pack t.pad I) : t.vault A ≤ blanket t.inner := inf_le_right
lemma vault_le (A : Pack t.pad I) : t.vault A ≤ A := inf_le_left

lemma vault_base (A : Pack t.pad I) : t.vault A ≤ blanket t.base :=
  (t.vault_inner A).trans (blanket_mono t.inner_base)

lemma soft_vault {A : Pack t.pad I} (ha : Soft A) : Soft (t.vault A) :=
  ha.inf (soft_blanket _)

lemma vault_base_eq (A : Pack t.pad I) :
    (A ⊓ blanket t.base) ⊓ blanket t.inner = t.vault A := by
  rw [inf_assoc, inf_of_le_right (blanket_mono t.inner_base)]
  rfl

end Tape

namespace Program

variable (p : Program t b) (h : b.High)

lemma projected (n x) :
    (t n).cut (p.row h n x) = p.proj h n (b.orb h n x) :=
  (p.ok n).basic.projected _ _

lemma strong : t.Strong (p.row h) := by
  intro n x
  rw [p.projected]
  exact (p.ok n).basic.primitive ..

include p
lemma orb_onto (n) : Function.Surjective (b.orb h n) :=
  (p.ok n).basic.orb_surjective _

lemma proj_active (n o) : (t n).Active (p.proj h n o) := by
  obtain ⟨x, rfl⟩ := p.orb_onto h n o
  rw [← p.projected]
  exact (t n).cut_active _

lemma soft_shadow : Soft (p.shadow h) := t.soft_crate _ (p.radius_nonneg _)

/-- At high vertices, original crate becomes projected crate in the vault. -/
lemma project :
    t.vault (t.crate (p.row h) (p.radius h)) =
      along (b.orb h) (t.vault (p.shadow h)) := by
  ext n x w
  change (_ ∧ w ∈ (t n).inner) ↔ (_ ∧ w ∈ (t n).inner)
  refine and_congr_left (fun hw => ?_)
  change (w ∈ t.crate _ _ n x ↔ w ∈ t.crate (p.proj h) _ n (b.orb h n x))
  rw [t.mem_crate _ (p.radius_nonneg _), t.mem_crate _ (p.radius_nonneg _),
    (t n).dot_eq _ hw, p.projected]

/-- Pulling back further by orbit representatives. -/
lemma project_reps (f : Route (b.O h) (b.H h))
    (hf : ∀ n x, b.orb h n (f n x) = x) :
    t.vault (t.crate (along f (p.row h)) (p.radius h)) =
      t.vault (p.shadow h) := by
  funext n x
  change t.vault (t.crate (p.row h) (p.radius h)) n (f n x) = _
  rw [p.project, along, hf]

lemma coreCost_pos : 0 < p.coreCost := Nat.zero_lt_succ 0 |>.trans_le (le_max_left ..)
lemma recLines_pos : 0 < p.recLines := Fintype.card_pos

lemma exists_high : Nonempty b.High := by
  choose g _ using fun n => (p.ok n).high
  exact ⟨fun n => g n (Classical.arbitrary _)⟩

end Program
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
