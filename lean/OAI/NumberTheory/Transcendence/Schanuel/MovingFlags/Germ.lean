module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.FilterProduct

/-!
# Exponential bounds on ultrafilter germs

For a scale tending to infinity, bound a germ by an exponential in the scale. Quantifying over
some or all positive exponents, with either sign, gives four growth and decay conditions. The
scalar estimates extend entrywise to matrices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter

variable {ι A B : Type*}

/-- Shorthand for `Germ u.toFilter`. -/
abbrev UltraGerm (u : Ultrafilter ι) (α : Type*) := Germ u.toFilter α

/-- Shorthand for coercion to germs at an explicit ultrafilter. -/
abbrev seqGerm (u : Ultrafilter ι) {A : Type*} (x : ι → A) : UltraGerm u A := x

/-- A log-scale tending to +infinity. -/
structure LogScale (u : Ultrafilter ι) where
  height : ι → ℝ
  grows : Tendsto height u atTop

/-- The level of control. -/
inductive Regime
| mild | sub | low | tiny

namespace LogScale

variable {u : Ultrafilter ι} (r : LogScale u)

def log : LogScale u :=
  ⟨fun i => Real.log (r.height i), Real.tendsto_log_atTop.comp r.grows⟩

/-- The germwise bound `‖x‖ ≤ exp (c * r)`. -/
def Bound [Norm A] (x : UltraGerm u A) (c : ℝ) : Prop :=
  x.map (‖·‖) ≤ seqGerm u (fun i => Real.exp (c * r.height i))

lemma bound_seqGerm [Norm A] (x : ι → A) (c : ℝ) :
    r.Bound (seqGerm u x) c ↔ ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (c * r.height i) :=
  Germ.coe_le (f := fun i => ‖x i‖)

def quant (q : Regime) (p : ℝ → Prop) : Prop :=
  match q with
  | .mild => ∃ c : ℝ, 0 < c ∧ p c
  | .sub => ∀ c : ℝ, 0 < c → p c
  | .low => ∃ c : ℝ, 0 < c ∧ p (-c)
  | .tiny => ∀ c : ℝ, 0 < c → p (-c)

section

variable [Norm A]

def Good (q : Regime) (x : UltraGerm u A) : Prop :=
  quant q (r.Bound x)

/-- `∃ c : ℝ, 0 < c ∧ ‖x‖ ≤ exp (c * r)`. -/
abbrev Mild : UltraGerm u A → Prop := r.Good .mild

lemma mild_seqGerm (x : ι → A) :
    r.Mild (seqGerm u x) ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (c * r.height i) := by
  simp only [Mild, Good, quant, bound_seqGerm]

/-- `∀ c : ℝ, 0 < c → ‖x‖ ≤ exp (c * r)`. -/
abbrev Sub : UltraGerm u A → Prop := r.Good .sub

lemma sub_seqGerm (x : ι → A) :
    r.Sub (seqGerm u x) ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (c * r.height i) := by
  simp only [Sub, Good, quant, bound_seqGerm]

/-- `∃ c : ℝ, 0 < c ∧ ‖x‖ ≤ exp (-c * r)`. -/
abbrev Low : UltraGerm u A → Prop := r.Good .low

lemma low_seqGerm (x : ι → A) :
    r.Low (seqGerm u x) ↔ ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (-c * r.height i) := by
  simp only [Low, Good, quant, bound_seqGerm]

/-- `∀ c : ℝ, 0 < c → ‖x‖ ≤ exp (-c * r)`. -/
abbrev Tiny : UltraGerm u A → Prop := r.Good .tiny

lemma tiny_seqGerm (x : ι → A) :
    r.Tiny (seqGerm u x) ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in u, ‖x i‖ ≤ Real.exp (-c * r.height i) := by
  simp only [Tiny, Good, quant, bound_seqGerm]

lemma bound_log (x : ι → A) (c : ℝ) :
    r.log.Bound (seqGerm u x) c ↔ ∀ᶠ i in u, ‖x i‖ ≤ r.height i ^ c := by
  rw [bound_seqGerm]
  apply eventually_congr
  filter_upwards [r.grows.eventually (eventually_gt_atTop 0)] with i hi
  rw [Real.rpow_def_of_pos hi, mul_comm _ c]; rfl

lemma sub_log (x : ι → A) :
    r.log.Sub (seqGerm u x) ↔ ∀ c : ℝ, 0 < c → ∀ᶠ i in u, ‖x i‖ ≤ r.height i ^ c := by
  simp only [Sub, Good, quant, bound_log]

lemma Bound.mono {r : LogScale u} {x : UltraGerm u A} {a b : ℝ}
    (h : r.Bound x a) (hab : a ≤ b) : r.Bound x b :=
  le_trans h (Germ.coe_le.mpr (by
    filter_upwards [r.grows.eventually (eventually_ge_atTop 0)] with i hi
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab hi)))

variable {r} {q : Regime} {x y : UltraGerm u A}

lemma quant_imp {p p' : ℝ → Prop} (hh : quant q p) (h : ∀ c : ℝ, p c → p' c) :
    quant q p' := by
  cases q
  · obtain ⟨c,hc,k⟩ := hh
    exact ⟨c, hc, h _ k⟩
  · exact fun c hc => h _ (hh c hc)
  · obtain ⟨c,hc,k⟩ := hh
    exact ⟨c, hc, h _ k⟩
  · exact fun c hc => h _ (hh c hc)

lemma Good.mono [Norm B] {y : UltraGerm u B} (hx : r.Good q x) (hy : y.map (‖·‖) ≤ x.map (‖·‖)) :
    r.Good q y :=
  quant_imp hx (fun _ h => le_trans hy h)

lemma Good.toLow (hx : r.Tiny x) : r.Low x := ⟨1, one_pos, hx _ one_pos⟩

lemma Good.toSub (hx : r.Low x) : r.Sub x := by
  obtain ⟨a, ha, h⟩ := hx
  intro b hb
  exact Bound.mono h (by linarith)

lemma Good.toMild (hx : r.Sub x) : r.Mild x := ⟨1, one_pos, hx _ one_pos⟩

lemma Good.ofTiny (hx : r.Tiny x) : r.Good q x := by
  cases q
  · exact hx.toLow.toSub.toMild
  · exact hx.toLow.toSub
  · exact hx.toLow
  · exact hx

lemma Good.isMild (hx : r.Good q x) : r.Mild x := by
  cases q
  · exact hx
  · exact hx.toMild
  · exact hx.toSub.toMild
  · exact hx.toLow.toSub.toMild

lemma Good.map [Norm B] (hx : r.Good q x) (f : A → B) (hf : ∀ x, ‖f x‖ ≤ ‖x‖) :
    r.Good q (x.map f) := by
  apply hx.mono
  clear hx
  induction x using Germ.inductionOn with
  | _ x => exact (Germ.coe_le (f := fun i => ‖f (x i)‖)).mpr (.of_forall (fun i => hf (x i)))

variable (r)

lemma grows_exp {a : ℝ} (ha : 0 < a) :
    Tendsto (fun i => Real.exp (a * r.height i)) u.toFilter atTop :=
  Real.tendsto_exp_atTop.comp (r.grows.const_mul_atTop ha)

lemma sub_of_bounded {x : ι → A} (c : ℝ) (hx : ∀ᶠ i in u, ‖x i‖ ≤ c) :
    r.Sub (seqGerm u x) := by
  rw [sub_seqGerm]
  intro a ha
  filter_upwards [hx, (r.grows_exp ha).eventually (eventually_ge_atTop c)] with _ h g
  exact h.trans g

lemma sub_const (x : A) : r.Sub (x : UltraGerm u A) :=
  r.sub_of_bounded ‖x‖ (.of_forall (fun _ => le_rfl))

end

variable {q : Regime}

section

variable [SeminormedAddCommGroup A]

lemma good_zero : r.Good q (0 : UltraGerm u A) := by
  apply Good.ofTiny
  change r.Tiny (seqGerm u (fun _ => (0 : A)))
  rw [tiny_seqGerm]
  exact fun _ _ => .of_forall (by intro i; rw [norm_zero]; exact (Real.exp_pos _).le)

variable {r} {x y : UltraGerm u A}

lemma Good.neg (hx : r.Good q x) : r.Good q (-x) :=
  hx.map (-·) (fun _ => (norm_neg _).le)

lemma Bound.add {c d : ℝ} (hx : r.Bound x c) (hy : r.Bound y c) (h : c < d) :
    r.Bound (x + y) d := by
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  rename_i x y
  refine (bound_seqGerm r (x+y) _).mpr ?_
  filter_upwards [(bound_seqGerm r x _).mp hx, (bound_seqGerm r y _).mp hy,
    (r.grows_exp (sub_pos.mpr h)).eventually (eventually_ge_atTop 2)] with i h₁ h₂ h₃
  rw [Pi.add_apply]
  refine ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans ?_
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le).trans
  rw [← Real.exp_add, sub_mul, sub_add_cancel]

lemma Good.add (hx : r.Good q x) (hy : r.Good q y) : r.Good q (x + y) := by
  cases q
  · obtain ⟨a, ha, h⟩ := hx
    obtain ⟨b, hb, g⟩ := hy
    exact ⟨max a b + 1, by positivity, Bound.add (h.mono (le_max_left ..))
      (g.mono (le_max_right ..)) (lt_add_one _)⟩
  · intro c hc
    exact Bound.add (hx _ (half_pos hc)) (hy _ (half_pos hc)) (half_lt_self hc)
  · obtain ⟨a, ha, h⟩ := hx
    obtain ⟨b, hb, g⟩ := hy
    exact ⟨min a b / 2, by positivity,
      Bound.add (h.mono (neg_le_neg (min_le_left ..))) (g.mono (neg_le_neg (min_le_right ..)))
        (neg_lt_neg (half_lt_self (by positivity)))⟩
  · intro c hc
    have hd : 0 < c + 1 := by positivity
    exact Bound.add (hx _ hd) (hy _ hd) (neg_lt_neg (lt_add_one _))

lemma Good.sub (hx : r.Good q x) (hy : r.Good q y) : r.Good q (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

def goodGroup (r : LogScale u) (q : Regime) : AddSubgroup (UltraGerm u A) where
  carrier := Set.ofPred (r.Good q)
  zero_mem' := r.good_zero
  add_mem' := Good.add
  neg_mem' := Good.neg

lemma good_sum (r : LogScale u) {I : Type*} {s : Finset I} {f : I → UltraGerm u A}
    (h : ∀ i ∈ s, r.Good q (f i)) : r.Good q (∑ i ∈ s, f i) := by
  change ∑ i ∈ s, f i ∈ r.goodGroup q
  apply AddSubgroup.sum_mem; exact h

end

section

variable [SeminormedRing A]

lemma sub_one : r.Sub (1 : UltraGerm u A) := r.sub_const (1 : A)
lemma mild_one : r.Mild (1 : UltraGerm u A) := r.sub_one.toMild

variable {r} {x y : UltraGerm u A}

lemma Bound.mul {a b : ℝ} (hx : r.Bound x a) (hy : r.Bound y b) :
    r.Bound (x * y) (a + b) := by
  induction x using Germ.inductionOn
  induction y using Germ.inductionOn
  rename_i x y
  refine (bound_seqGerm r (x*y) _).mpr ?_
  filter_upwards [(bound_seqGerm r x _).mp hx, (bound_seqGerm r y _).mp hy] with i h₁ h₂
  rw [Pi.mul_apply, add_mul, Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) (Real.exp_pos _).le)

lemma Good.tiny_mul (hx : r.Tiny x) (hy : r.Mild y) : r.Tiny (x * y) := by
  obtain ⟨b,hb,g⟩ := hy
  exact fun c hc => (Bound.mul (hx _ (add_pos hc hb)) g).mono (by linarith)

lemma Good.mul_tiny (hx : r.Mild x) (hy : r.Tiny y) : r.Tiny (x * y) := by
  obtain ⟨a,ha,h⟩ := hx
  exact fun c hc => (Bound.mul h (hy _ (add_pos hc ha))).mono (by linarith)

lemma Good.low_mul (hx : r.Low x) (hy : r.Sub y) : r.Low (x * y) := by
  obtain ⟨a,ha,h⟩ := hx
  exact ⟨a/2, half_pos ha, (Bound.mul h (hy _ (half_pos ha))).mono (by linarith)⟩

lemma Good.mul_low (hx : r.Sub x) (hy : r.Low y) : r.Low (x * y) := by
  obtain ⟨b,hb,g⟩ := hy
  exact ⟨b/2, half_pos hb, (Bound.mul (hx _ (half_pos hb)) g).mono (by linarith)⟩

lemma Good.mul (hx : r.Good q x) (hy : r.Good q y) : r.Good q (x * y) := by
  cases q
  · obtain ⟨a,ha,h⟩ := hx
    obtain ⟨b,hb,g⟩ := hy
    exact ⟨_, add_pos ha hb, Bound.mul h g⟩
  · exact fun c hc => (Bound.mul (hx _ (half_pos hc)) (hy _ (half_pos hc))).mono (by linarith)
  · exact hx.low_mul hy.toSub
  · exact hx.tiny_mul hy.isMild

def mildRing (r : LogScale u) : Subring (UltraGerm u A) where
  toAddSubgroup := r.goodGroup .mild
  one_mem' := r.mild_one
  mul_mem' := fun {a b} => Good.mul (x := a) (y := b) (r := r) (q := .mild)

def subRing (r : LogScale u) : Subring (UltraGerm u A) where
  toAddSubgroup := r.goodGroup .sub
  one_mem' := r.sub_one
  mul_mem' := fun {a b} => Good.mul (x := a) (y := b) (r := r) (q := .sub)

end

section

variable {r s : LogScale u} [Norm A] {x : UltraGerm u A}

/-- Transfer of boundedness between scales with an asymptotic gap. -/
lemma Good.stepUp (hx : r.Mild x) (h : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    s.Sub x := by
  obtain ⟨c, -, hx⟩ := hx
  intro d hd
  exact le_trans hx (Germ.coe_le.mpr (by
    filter_upwards [h (c/d)] with i hi
    apply Real.exp_le_exp.mpr
    rwa [← div_le_iff₀' hd, mul_div_right_comm]))

lemma Good.stepDn (hx : s.Low x) (h : ∀ c : ℝ, ∀ᶠ i in u, c * r.height i ≤ s.height i) :
    r.Tiny x := by
  obtain ⟨d, hd, hx⟩ := hx
  intro c _
  exact le_trans hx (Germ.coe_le.mpr (by
    filter_upwards [h (c/d)] with i hi
    apply Real.exp_le_exp.mpr
    rwa [neg_mul, neg_mul, neg_le_neg_iff, ← div_le_iff₀' hd, mul_div_right_comm]))

end

end LogScale

/-! ## Germ maps -/

section

variable [Semiring A] [Semiring B]

/-- Embedding by constant sequences. -/
def constGerm (u : Ultrafilter ι) : A →+* UltraGerm u A :=
  (Germ.coeRingHom _).comp (Pi.constRingHom _ _)

lemma constGerm_injective (u : Ultrafilter ι) : Function.Injective (constGerm u (A := A)) := by
  intro x y h
  exact (Germ.coe_eq (f := fun _ => x) (g := fun _ => y) |>.mp h).exists.choose_spec

lemma ultraGermCharZero (u : Ultrafilter ι) [CharZero A] : CharZero (UltraGerm u A) where
  cast_injective := by
    intro m n h
    exact CharZero.cast_injective (R := A) (constGerm_injective u (by simpa only [map_natCast] using h))

/-- Functoriality of the germ ring in the coefficient ring. -/
def germMap (u : Ultrafilter ι) (f : A →+* B) : UltraGerm u A →+* UltraGerm u B where
  toFun := Germ.map f
  map_zero' := by
    exact (Germ.coe_eq (f := fun _ => f 0)).mpr (.of_forall (fun _ => f.map_zero))
  map_one' := by
    exact (Germ.coe_eq (f := fun _ => f 1)).mpr (.of_forall (fun _ => f.map_one))
  map_add' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => f.map_add _ _)
  map_mul' x y := by
    induction x using Germ.inductionOn; induction y using Germ.inductionOn
    apply Germ.coe_eq.mpr
    exact .of_forall (fun _ => f.map_mul _ _)

lemma germMap_constGerm (u : Ultrafilter ι) (f : A →+* B) (x : A) :
    germMap u f (constGerm u x) = constGerm u (f x) := rfl

lemma germMap_seqGerm (u : Ultrafilter ι) (f : A →+* B) (x : ι → A) :
    germMap u f (seqGerm u x) = seqGerm u (fun i => f (x i)) := rfl

end

/-- Inclusion on integer germs. -/
abbrev glow (u : Ultrafilter ι) : UltraGerm u ℤ →+* UltraGerm u ℂ :=
  germMap u (Int.castRingHom ℂ)

lemma LogScale.Good.glow {u : Ultrafilter ι} {r : LogScale u} {q : Regime} {z : UltraGerm u ℤ}
    (hz : r.Good q z) : r.Good q (glow u z) :=
  hz.map (fun a : ℤ => (a : ℂ)) (by intro a; rw [Complex.norm_intCast]; exact le_refl _)

/-! ## Applying bounds to matrices -/

namespace LogScale

variable {u : Ultrafilter ι}
variable {I J K : Type*}

/-- Entrywise bound for matrices. E.g., `r.All .mild M` asks that `∀ i j, r.Mild (M i j)`. -/
def All [Norm A] (r : LogScale u) (q : Regime) (M : Matrix I J (UltraGerm u A)) : Prop :=
  ∀ i j, r.Good q (M i j)

namespace All

variable {q : Regime} {r : LogScale u}
variable [SeminormedRing A] {M M' : Matrix I J (UltraGerm u A)} {N : Matrix J K (UltraGerm u A)}

lemma toMild (h : r.All q M) : r.All .mild M := fun i j => (h i j).isMild
lemma toSub (h : r.All .low M) : r.All .sub M := fun i j => (h i j).toSub
lemma toLow (h : r.All .tiny M) : r.All .low M := fun i j => (h i j).toLow

lemma zero : r.All q (0 : Matrix I J (UltraGerm u A)) :=
  fun _ _ => r.good_zero

lemma sub_one [DecidableEq I] : r.All .sub (1 : Matrix I I (UltraGerm u A)) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact r.sub_one
  · exact r.good_zero

lemma constGerm (P : Matrix I J A) : r.All .sub (P.map (constGerm u)) := fun _ _ => r.sub_const _

lemma glow {P : Matrix I J (UltraGerm u ℤ)} (h : r.All q P) : r.All q (P.map (glow u)) :=
  fun i j => (h i j).glow

lemma add (h : r.All q M) (h' : r.All q M') : r.All q (M + M') :=
  fun i j => (h i j).add (h' i j)

lemma sub (h : r.All q M) (h' : r.All q M') : r.All q (M - M') :=
  fun i j => (h i j).sub (h' i j)

lemma neg (h : r.All q M) : r.All q (-M) :=
  fun i j => (h i j).neg

variable [Fintype J]

lemma mul (h : r.All q M) (h' : r.All q N) : r.All q (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).mul (h' j k))

lemma tiny_mul (h : r.All .tiny M) (h' : r.All .mild N) : r.All .tiny (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).tiny_mul (h' j k))

lemma mul_tiny (h : r.All .mild M) (h' : r.All .tiny N) : r.All .tiny (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).mul_tiny (h' j k))

lemma low_mul (h : r.All .low M) (h' : r.All .sub N) : r.All .low (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).low_mul (h' j k))

lemma mul_low (h : r.All .sub M) (h' : r.All .low N) : r.All .low (M * N) :=
  fun i k => r.good_sum (fun j _ => (h i j).mul_low (h' j k))

end All

end LogScale

/-- A matrix sequence as a matrix of germs. -/
def matrixGerm (u : Ultrafilter ι) {I J : Type*} (M : ι → Matrix I J A) : Matrix I J (UltraGerm u A) :=
  Matrix.of fun i j => seqGerm u (fun a => M a i j)

variable {I J K : Type*}

lemma matrixGerm_apply (u : Ultrafilter ι) (M : ι → Matrix I J A) (i : I) (j : J) :
    matrixGerm u M i j = seqGerm u (fun a => M a i j) := rfl

lemma matrixGerm_congr {u : Ultrafilter ι} {M N : ι → Matrix I J A} (h : M =ᶠ[u] N) :
    matrixGerm u M = matrixGerm u N := by
  ext i j
  exact Germ.coe_eq.mpr <| h.mono (fun _ ha => congrArg (· i j) ha)

lemma matrixGerm_eq {u : Ultrafilter ι} [Finite I] [Finite J] {M N : ι → Matrix I J A} :
    matrixGerm u M = matrixGerm u N ↔ M =ᶠ[u] N := by
  refine ⟨fun h => ?_, matrixGerm_congr⟩
  have : ∀ᶠ a in u, ∀ i j, M a i j = N a i j :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      Germ.coe_eq.mp (congrArg (· i j) h)
  exact this.mono (fun _ ha => Matrix.ext ha)

lemma matrixGerm_surjective (u : Ultrafilter ι) : Function.Surjective
    (matrixGerm u : (ι → Matrix I J A) → _) := by
  intro x
  have hs : Function.Surjective (seqGerm u (A := A)) := fun y => Germ.inductionOn y fun f => ⟨f,rfl⟩
  choose M hM using fun i j => hs (x i j)
  exact ⟨fun a => Matrix.of fun i j => M i j a, Matrix.ext hM⟩

section

variable [Semiring A] (u : Ultrafilter ι) (M M' : ι → Matrix I J A)

lemma matrixGerm_add : matrixGerm u (fun a => M a + M' a) = matrixGerm u M + matrixGerm u M' := rfl

lemma matrixGerm_const (X : Matrix I J A) : matrixGerm u (fun _ => X) = X.map (constGerm u) := rfl

lemma matrixGerm_zero : matrixGerm u (fun _ => (0 : Matrix I J A)) = 0 := rfl

lemma matrixGerm_one [DecidableEq I] : matrixGerm u (fun _ => (1 : Matrix I I A)) = 1 := by
  rw [matrixGerm_const]
  exact Matrix.map_one _ (map_zero _) (map_one _)

lemma matrixGerm_smul (x : ι → A) : matrixGerm u (fun a => x a • M a) = seqGerm u x • matrixGerm u M := rfl

lemma matrixGerm_mul [Fintype J] (N : ι → Matrix J K A) :
    matrixGerm u (fun a => M a * N a) = matrixGerm u M * matrixGerm u N := by
  ext i k
  rw [Matrix.mul_apply]
  refine Eq.trans ?_
    (map_sum (Germ.coeRingHom u.toFilter) (fun j a => M a i j * N a j k) Finset.univ)
  apply Germ.coe_eq.mpr
  exact .of_forall (fun a => by beta_reduce; rw [Matrix.mul_apply, Finset.sum_apply])

end

lemma matrixGerm_sub [Ring A] (u : Ultrafilter ι) (M M' : ι → Matrix I J A) :
    matrixGerm u (fun a => M a - M' a) = matrixGerm u M - matrixGerm u M' := rfl

section

variable {u : Ultrafilter ι} [Norm A]

lemma LogScale.mild_uniform (r : LogScale u) {I : Type*} [Finite I] {x : I → UltraGerm u A}
    (h : ∀ i, r.Mild (x i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, r.Bound (x i) c := by
  choose c hc hc' using h
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨max 1 C, by positivity, fun i =>
    (hc' i).mono ((hC (Set.mem_range_self i)).trans (le_max_right _ _))⟩

lemma LogScale.low_uniform (r : LogScale u) {I : Type*} [Finite I] {x : I → UltraGerm u A}
    (h : ∀ i, r.Low (x i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ i, r.Bound (x i) (-c) := by
  cases isEmpty_or_nonempty I
  · exact ⟨1, one_pos, isEmptyElim⟩
  · choose c hc hc' using h
    obtain ⟨i₀,h₀⟩ := Finite.exists_min c
    exact ⟨_, hc i₀, fun i => (hc' i).mono (neg_le_neg (h₀ i))⟩

end

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
