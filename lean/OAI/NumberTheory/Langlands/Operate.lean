module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Format
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Vec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod.House
public import OAI.NumberTheory.Langlands.ScaleReplica
import OAI.NumberTheory.Langlands.UltraBasic

/-!
# Exponential growth envelope

Simple calculus at the factorial scale. An upper bound is allowed
its own subexponential multiplicative slack, common across the
coordinates at each `n`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LabScale
open Filter

variable {I : Type}

variable {s : LabScale I}

/-- Tiny range. -/
def Small {X Y : I → Type} (s : LabScale I) (f : ∀ i, X i → Y i) : Prop :=
  s.Tiny fun i => Set.range (f i)

variable {X Y Z : I → Type} {f : ∀ i, X i → Y i}

lemma Small.congr (hf : s.Small f) {g : ∀ i, X i → Y i}
    (h : ∀ᶠ i in s.U.f, ∀ x, f i x = g i x) : s.Small g :=
  Tiny.mono hf (h.mono fun _ hi => by rw [funext hi])

lemma small_of_detected [∀ i, Finite (Z i)] (g : ∀ i, X i → Z i) (ht : s.Tiny Z)
    (h : ∀ᶠ i in s.U.f, ∀ x y, g i x = g i y → f i x = f i y) : s.Small f := by
  refine ht.mono (h.mono fun i hi => ?_)
  refine logCard_le_of_injective
    (f := fun x : Set.range (f i) => g i x.prop.choose) ?_
  intro x y hxy
  exact Subtype.ext
    (x.prop.choose_spec.symm.trans ((hi _ _ hxy).trans y.prop.choose_spec))

lemma Small.post [∀ i, Finite (X i)] (hf : s.Small f) (g : ∀ i, Y i → Z i) :
    s.Small (fun i x => g i (f i x)) :=
  small_of_detected (fun i => Set.rangeFactorization (f i)) hf
    (Eventually.of_forall fun i _ _ e => congrArg (g i) (congrArg Subtype.val e))

/-- A tiny-range sequence represents a small map. -/
lemma small_reps {A B : Lab s.kit} (F : A → B) (f : ∀ i, A.seq i → B.seq i)
    (hreps : A.Reps B F f) (hf : s.Small f) :
    ALab.Small s.nulls A B F :=
  hreps.small_iff.mpr hf

end OAI.NumberTheory.Langlands.LabScale

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame
open Filter Topology

structure Gauge (o : OrdFrame) (u : ℝ) where
  val : ℕ → ℝ
  pos : ∀ n, 0 < val n
  tends : Tendsto (fun n => Real.log (val n) / n.factorial) o.U.f (𝓝 u)

variable {o : OrdFrame} {u v w : ℝ}

instance : CoeFun (Gauge o u) (fun _ => ℕ → ℝ) := ⟨Gauge.val⟩

namespace Gauge

def ofWidth (W : o.Width) : Gauge o W.w :=
  ⟨fun n => W.L n, fun _ => by positivity, W.tends⟩

def mult (o : OrdFrame) : Gauge o 0 :=
  ⟨fun n => o.M n, fun _ => by positivity, o.small⟩

def change (g : Gauge o u) (h : u = v) : Gauge o v :=
  ⟨g.val, g.pos, h ▸ g.tends⟩

def mul (g : Gauge o u) (h : Gauge o v) : Gauge o (u + v) where
  val n := g n * h n
  pos n := mul_pos (g.pos n) (h.pos n)
  tends := (g.tends.add h.tends).congr (fun n => by
    rw [Real.log_mul (g.pos n).ne' (h.pos n).ne', add_div])

def div (g : Gauge o u) (h : Gauge o v) : Gauge o (u - v) where
  val n := g n / h n
  pos n := div_pos (g.pos n) (h.pos n)
  tends := (g.tends.sub h.tends).congr (fun n => by
    rw [Real.log_div (g.pos n).ne' (h.pos n).ne', sub_div])

def const (a : ℝ) (ha : 0 < a) : Gauge o 0 :=
  ⟨fun _ => a, fun _ => ha, tendsto_const_nhds.div_atTop o.tends⟩

def cMul (g : Gauge o u) (a : ℝ) (ha : 0 < a) : Gauge o u :=
  ((const a ha).mul g).change (zero_add u)

def larger (g : Gauge o u) (h : Gauge o v) : Gauge o (max u v) where
  val n := max (g n) (h n)
  pos n := lt_max_of_lt_left (g.pos n)
  tends := by
    apply (g.tends.max h.tends).congr
    intro n
    rcases le_total (g n) (h n) with a|a
    · rw [max_eq_right a]
      exact max_eq_right (div_le_div_of_nonneg_right (Real.log_le_log (g.pos n) a) (by positivity))
    · rw [max_eq_left a]
      exact max_eq_left (div_le_div_of_nonneg_right (Real.log_le_log (h.pos n) a) (by positivity))

def exp (o : OrdFrame) (u : ℝ) : Gauge o u where
  val n := Real.exp (u * n.factorial)
  pos _ := Real.exp_pos _
  tends := tendsto_const_nhds.congr (fun n => by
    rw [Real.log_exp, mul_div_cancel_right₀]
    exact_mod_cast n.factorial_pos.ne')

lemma ascend (g : Gauge o u) (h : u ≤ v) : ∃ q : Gauge o v, ∀ n, g n ≤ q n :=
  ⟨(g.larger (exp o v)).change (max_eq_right h), fun _ => le_max_left ..⟩

lemma joint (g h : Gauge o u) : ∃ q : Gauge o u, ∀ n, g n + h n ≤ q n :=
  ⟨((g.larger h).change (max_self _)).cMul 2 (by norm_num), fun n => by
    change _ ≤ 2 * max (g n) (h n)
    linarith [le_max_left (g n) (h n), le_max_right (g n) (h n)]⟩

lemma width_zero (g : Gauge o 0) : ∃ W : o.Width, W.w = 0 ∧ ∀ n, 2 * g n < W.L n := by
  let L (n) : ℕ+ := ⟨⌈2 * g n⌉₊ + 1, Nat.succ_pos _⟩
  have lt (n) : 2 * g n < L n := lt_of_le_of_lt (Nat.le_ceil _) (by
    exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨q, hq⟩ := joint (g.cMul 2 (by norm_num)) (const 2 (by norm_num))
  have le (n) : (L n : ℝ) ≤ q n := by
    refine le_trans ?_ (hq n)
    change (((⌈2 * g n⌉₊ + 1 : ℕ) : ℝ)) ≤ 2 * g n + 2
    push_cast
    linarith [Nat.ceil_lt_add_one (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (g.pos n).le)]
  refine ⟨⟨L, 0, ?_⟩, rfl, lt⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q.tends
    (fun n => div_nonneg (Real.log_nonneg (by exact_mod_cast (L n).pos)) (by positivity))
    (fun n => div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (le n)) (by positivity))

lemma axes (m : o.Axes) : ∃ g : Gauge o 0, ∀ᶠ n in o.U.f, Nat.card (m.ι n) ≤ g n := by
  refine ⟨(mult o).cMul (m.ρ + 1) (by linarith [m.nonneg]), ?_⟩
  filter_upwards [m.tends.eventually (ge_mem_nhds (lt_add_one m.ρ))] with n hn
  exact (div_le_iff₀ (show 0 < (o.M n : ℝ) by positivity)).mp hn

end Gauge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-!
## Literal maps on ordinary tapes

Using the integral sheets before reduction. Families of bounded growth;
the representative uncertainty has tiny rate.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame NumberField Filter

variable {o : OrdFrame}

abbrev sheet (K : Type) [Field K] (m : o.Axes) (n : ℕ) := m.ι n → 𝓞 K

variable {K : Type} [Field K] [NumberField K] {m : o.Axes} {W : o.Width}

/-- Reduce a sheet. -/
def printSheet (W : o.Width) (n : ℕ) : sheet K m n →+ vec K m W n where
  toFun x i := OKMod.mk _ _ (x i)
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add ..

def writeSheet (n : ℕ) (x : vec K m W n) : sheet K m n := fun i => (x i).rep

@[simp] lemma print_write (n : ℕ) (x : vec K m W n) :
    printSheet W n (writeSheet n x) = x :=
  funext fun _ => OKMod.mk_rep _

variable {A B : ℕ → Type}

/-- Family of integral sheets of bounded growth. -/
def Controlled (u : ℝ) (x : ∀ n, A n → sheet K m n) : Prop :=
  ∃ g : Gauge o u, ∀ᶠ n in o.U.f, ∀ a i, house ((x n a i : 𝓞 K) : K) ≤ g n

variable {x y : ∀ n, A n → sheet K m n} {u v : ℝ}

namespace Controlled

lemma zero : Controlled u (fun n (_ : A n) => (0 : sheet K m n)) := by
  refine ⟨Gauge.exp o u, Eventually.of_forall fun n _ _ => ?_⟩
  simpa [house] using (Gauge.exp o u).pos n |>.le

lemma pre (hx : Controlled u x) (f : ∀ n, B n → A n) :
    Controlled u (fun n b => x n (f n b)) := by
  obtain ⟨g, hg⟩ := hx
  exact ⟨g, hg.mono fun _ h _ => h _⟩

lemma mono (hx : Controlled u x) (h : u ≤ v) : Controlled v x := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨q, hq⟩ := g.ascend h
  exact ⟨q, hg.mono fun _ h a i => (h a i).trans (hq _)⟩

lemma add (hx : Controlled u x) (hy : Controlled u y) :
    Controlled u (fun n a => x n a + y n a) := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨h, hh⟩ := hy
  obtain ⟨q, hq⟩ := g.joint h
  refine ⟨q, ?_⟩
  filter_upwards [hg, hh] with n hx hy
  intro a i
  exact (house_add_le _ _).trans ((add_le_add (hx a i) (hy a i)).trans (hq n))

lemma neg (hx : Controlled u x) : Controlled u (fun n a => -x n a) := by
  obtain ⟨g, hg⟩ := hx
  refine ⟨g, hg.mono fun n h a i => ?_⟩
  simpa [house] using h a i

lemma sub (hx : Controlled u x) (hy : Controlled u y) :
    Controlled u (fun n a => x n a - y n a) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

lemma write (x : ∀ n, A n → vec K m W n) :
    Controlled W.w (fun n a => writeSheet n (x n a)) := by
  refine ⟨(Gauge.ofWidth W).cMul (OKMod.repBound K + 1) (by
    linarith [OKMod.repBound_nonneg K]), Eventually.of_forall fun n a i => ?_⟩
  refine (OKMod.house_rep _).trans ?_
  change _ ≤ (OKMod.repBound K + 1) * (W.L n : ℝ)
  linarith [show 0 ≤ (W.L n : ℝ) by positivity]

lemma tiny (hx : Controlled 0 x) : o.labScale.Small x := by
  obtain ⟨g, hg⟩ := hx
  obtain ⟨V, hv, h⟩ := g.width_zero
  have ht : o.labScale.Tiny (vec K m V) := by
    simpa only [LabScale.Tiny, hv, mul_zero] using vec_tends K m V
  refine LabScale.small_of_detected (fun n a => printSheet V n (x n a)) ht ?_
  filter_upwards [hg] with n hn
  intro a b hab
  funext i
  have hi (c) : house (x n c i : K) < (V.L n : ℝ) / 2 :=
    (hn c i).trans_lt (by linarith [h n])
  exact OKMod.injOn_house (V.L n) (hi a) (hi b) (congrFun hab i)

/-- A bounded-growth sheet family vanishing in the print has tiny range.
The quotient by the modulus has subexponential size. -/
lemma error [∀ n, Finite (A n)] (W : o.Width) (hx : Controlled W.w x)
    (h : ∀ n a, printSheet W n (x n a) = 0) :
    o.labScale.Small x := by
  have hd (n) (a) (i) : ((W.L n : ℕ) : 𝓞 K) ∣ x n a i :=
    OKMod.mk_eq_zero.mp (congrFun (h n a) i)
  choose z hz using hd
  have hc : Controlled (K := K) (m := m) 0 z := by
    obtain ⟨g, hg⟩ := hx
    refine ⟨(g.div (Gauge.ofWidth W)).change (sub_self _), ?_⟩
    filter_upwards [hg] with n hn
    intro a i
    change _ ≤ g n / (W.L n : ℝ)
    specialize hn a i
    change house (algebraMap (𝓞 K) K (x n a i)) ≤ _ at hn
    rw [hz, map_mul, map_natCast, house_nat_mul] at hn
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hn
  exact (hc.tiny.post (fun n y i => ((W.L n : ℕ) : 𝓞 K) * y i)).congr
    (Eventually.of_forall fun n a => funext fun i => (hz n a i).symm)

end Controlled

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
  {l k : o.Axes}

/-- A literal operation, before assigning widths. -/
abbrev Op (K : Type) [Field K] (m : o.Axes) (L : Type) [Field L] (l : o.Axes) :=
  ∀ n, sheet K m n →+ sheet L l n

/-- Feasible on width-`u` input with width-`v` output. -/
def Fits (f : Op K m L l) (u v : ℝ) : Prop :=
  ∀ ⦃A : ℕ → Type⦄ ⦃x : ∀ n, A n → sheet K m n⦄, Controlled u x →
    Controlled v (fun n a => f n (x n a))

namespace Fits

variable {f f' : Op K m L l} {g : Op L l M k} {w : ℝ}

lemma id (h : u ≤ v) :
    Fits (fun n => AddMonoidHom.id (sheet K m n)) u v :=
  fun _ _ hx => hx.mono h

lemma comp (hg : Fits g v w) (hf : Fits f u v) :
    Fits (fun n => (g n).comp (f n)) u w :=
  fun _ _ hx => hg (hf hx)

lemma add (hf : Fits f u v) (hf' : Fits f' u v) :
    Fits (f + f') u v :=
  fun _ _ hx => (hf hx).add (hf' hx)

lemma neg (hf : Fits f u v) : Fits (-f) u v :=
  fun _ _ hx => (hf hx).neg

lemma zero : Fits (0 : Op K m L l) u v :=
  fun _ _ _ => .zero

end Fits
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

/-!
## Operation on the tape

Each literal additive operation gives a small-error tape map, strictly
additive in the operation. Composition through an intermediate width
only needs the *first* operation's output growth bounded by that width.
This applies to e.g. the reduction from a tape to a very wide digit tape
after a feasible operation.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame NumberField Filter ALab

variable {o : OrdFrame}
  {K L M : Type} [Field K] [NumberField K]
  [Field L] [NumberField L] [Field M] [NumberField M]
  {m l k : o.Axes}

variable (U V W : o.Width)

/-- Realize the operation. -/
def operate (f : Op K m L l) (n : ℕ) (x : vec K m U n) : vec L l V n :=
  printSheet V n (f n (writeSheet n x))

lemma realize_id (n : ℕ) (x : vec K m U n) :
    operate U U (fun _ => .id _) n x = x := print_write n x

omit [NumberField L] in
lemma operate_add (f g : Op K m L l) (n) (x) :
    operate U V (f + g) n x = operate U V f n x + operate U V g n x :=
  map_add (printSheet V n) _ _

omit [NumberField L] in
/-- One may use any controlled lifts of inputs. -/
lemma realize_lift (f : Op K m L l) {A : ℕ → Type} [∀ n, Finite (A n)]
    (x : ∀ n, A n → sheet K m n) (hx : Controlled U.w x) :
    o.labScale.Small (fun n a =>
      operate U V f n (printSheet U n (x n a)) - printSheet V n (f n (x n a))) := by
  have h := ((Controlled.write (fun n a => printSheet U n (x n a))).sub hx).error U (by
    intro n a
    rw [map_sub, print_write, sub_self])
  exact (h.post (fun n x => printSheet V n (f n x))).congr
    (Eventually.of_forall fun n a => by rw [map_sub, map_sub]; rfl)

omit [NumberField M] in
lemma realize_comp (f : Op K m L l) (g : Op L l M k) (h : Fits f U.w V.w) :
    o.labScale.Small (fun n x => operate V W g n (operate U V f n x) -
      operate U W (fun n => (g n).comp (f n)) n x) :=
  realize_lift V W g _ (h (Controlled.write (fun _ x => x)))

omit [NumberField L] in
lemma realize_error (f : Op K m L l) :
    o.labScale.Small (fun n (x : vec K m U n × vec K m U n) =>
      operate U V f n (x.1 + x.2) - (operate U V f n x.1 + operate U V f n x.2)) := by
  let x := fun n (a : vec K m U n × vec K m U n) => writeSheet n a.1 + writeSheet n a.2
  have hx : Controlled U.w x := (Controlled.write _).add (.write _)
  refine (realize_lift U V f x hx).congr (Eventually.of_forall fun n a => ?_)
  dsimp only [x]
  rw [map_add, print_write, print_write, map_add, map_add]
  rfl

/-- Approximate map on the tape labels. -/
def step (f : Op K m L l) :
    Approx o.labScale.nulls (vecLab K m U) (vecLab L l V) where
  toFun := o.U.map (operate U V f)
  isMap' := ⟨fun n => ⟨operate U V f n, trivial⟩, fun _ => rfl⟩
  err' := by
    simp only [← sub_add_eq_sub_sub]
    exact LabScale.small_reps _ _ (fun _ => rfl) (realize_error U V f)

lemma step_cls (f : Op K m L l) (x : ∀ n, vec K m U n) :
    step U V f (o.U.cls x) = o.U.cls (fun n => operate U V f n (x n)) := rfl

lemma step_eq {f g : Op K m L l}
    (h : ∀ᶠ n in o.U.f, ∀ x, operate U V f n x = operate U V g n x) :
    step U V f = step U V g := by
  apply Approx.ext
  intro x
  obtain ⟨x, rfl⟩ := o.U.cls_surjective x
  rw [step_cls, step_cls]
  exact o.U.cls_eq.mpr (h.mono fun _ h => h _)

lemma step_add (f g : Op K m L l) : step U V (f + g) = step U V f + step U V g := by
  apply Approx.ext
  intro x
  obtain ⟨x, rfl⟩ := o.U.cls_surjective x
  rw [Approx.add_apply, step_cls, step_cls, step_cls]
  simp only [operate_add]
  rfl

lemma step_id : step U U (K := K) (m := m) (fun _ => .id _) = Approx.id _ _ := by
  apply Approx.ext
  intro x
  obtain ⟨x, rfl⟩ := o.U.cls_surjective x
  rw [Approx.id_apply, step_cls]
  simp only [realize_id]

lemma step_comp (f : Op K m L l) (g : Op L l M k) (h : Fits f U.w V.w) :
    ALab.Small o.labScale.nulls (vecLab K m U).lab (vecLab M k W).lab
      (fun x => step V W g (step U V f x) - step U W (fun n => (g n).comp (f n)) x) :=
  LabScale.small_reps _ _ (fun _ => rfl) (realize_comp U V W f g h)

lemma step_congr {f g : Op K m L l} (h : ∀ᶠ n in o.U.f, f n = g n) :
    step U V f = step U V g := by
  apply step_eq
  filter_upwards [h] with n hn x
  rw [operate, operate, hn]

lemma readMap_eq_step :
    readMap K m U V = (step U V (fun _ => .id _)).toMap := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
