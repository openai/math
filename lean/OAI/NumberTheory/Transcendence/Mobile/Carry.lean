module

public import OAI.NumberTheory.Transcendence.Mobile.Machine
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Carries

Recipes use lifts of residue classes modulo the level `n`. If a
coordinate changes by a short amount, its least nonnegative lift
will usually change by that amount; below we make this quantitative
by an elementary summation along a permutation. We also use a faster
sawtooth to trade off frequency of exceptions for smaller amplitude.
This requires no extra arithmetic on the level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Mobile

section Saw
variable {n : ℕ}

/-- Short sawtooth (not necessarily a lift of `x`). -/
def saw (k : ℕ) (x : ZMod n) : ℤ := ((k*x).val : ℤ) / k

@[simp] lemma saw_one (x : ZMod n) : saw 1 x = x.val := by simp [saw]

variable [NeZero n]

lemma abs_saw_mul_lt {k : ℕ} (hk : 0 < k) (x : ZMod n) :
    |saw k x| * k < (n : ℤ) := by
  rw [saw, abs_of_nonneg (Int.ediv_nonneg (by positivity) (by positivity))]
  apply (Int.ediv_mul_le _ (by positivity)).trans_lt
  exact_mod_cast ZMod.val_lt _

private def potential (t : ℤ) (x : ZMod n) : ℤ :=
  if 0 ≤ t then x.val else - (x.val : ℤ)

private lemma potential_est {x y : ZMod n} {t : ℤ} (h : y = x + t) :
    let charge := |t| + potential t x - potential t y
    (charge = 0 ∧ (y.val : ℤ) = x.val + t) ∨ (n : ℤ) ≤ charge := by
  have hx := x.val_lt
  have hy := y.val_lt
  intro charge
  have hdiv : (n : ℤ) ∣ charge := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    unfold charge potential
    split
    · rw [abs_of_nonneg ‹_›]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
    · rw [abs_of_neg (by omega)]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, h]
      abel
  rcases lt_trichotomy charge 0 with hc | hc | hc
  · have hle := Int.le_of_dvd (neg_pos.mpr hc) (dvd_neg.mpr hdiv)
    have := abs_nonneg t
    unfold charge potential at hle; split at hle <;> omega
  · left; refine ⟨hc, ?_⟩
    unfold charge potential at hc; split at hc
    · rw [abs_of_nonneg ‹_›] at hc; omega
    · rw [abs_of_neg (by omega)] at hc; omega
  · exact .inr (Int.le_of_dvd hc hdiv)

variable {I : Type*} [Fintype I]

/-- With exceptional fraction at most `δ`. -/
def Mostly (δ : ℝ) (P : I → Prop) : Prop :=
  ∃ s : Finset I, (s.card : ℝ) ≤ δ * Fintype.card I ∧ ∀ i ∉ s, P i

lemma Mostly.imp {δ : ℝ} {P Q : I → Prop} (h : Mostly δ P) (hp : ∀ i, P i → Q i) :
    Mostly δ Q := by
  obtain ⟨s, hc, hm⟩ := h
  exact ⟨s, hc, fun i hi => hp i (hm i hi)⟩

lemma Mostly.mono {δ ε : ℝ} {P : I → Prop} (h : Mostly δ P) (hδε : δ ≤ ε) :
    Mostly ε P := by
  obtain ⟨s, hs, hm⟩ := h
  exact ⟨s, hs.trans (by gcongr), hm⟩

lemma mostly_all {δ : ℝ} (hδ : 0 ≤ δ) {P : I → Prop} (h : ∀ i, P i) : Mostly δ P :=
  ⟨∅, by simp; positivity, fun i _ => h i⟩

lemma mostly_forall {J : Type*} [Fintype J] {δ : ℝ} {P : J → I → Prop}
    (h : ∀ j, Mostly δ (P j)) : Mostly (Fintype.card J * δ) (fun i => ∀ j, P j i) := by
  classical
  choose s hs hm using h
  refine ⟨Finset.univ.biUnion s, ?_, ?_⟩
  · apply le_trans (Nat.cast_le.mpr Finset.card_biUnion_le)
    rw [Nat.cast_sum]
    apply le_trans (Finset.sum_le_sum (fun j _ => hs j))
    simp [mul_assoc]
  · exact fun i hi j => hm j i fun hj => hi (Finset.mem_biUnion.mpr ⟨j, by simp, hj⟩)

lemma mostly_val {δ : ℝ} (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly δ (fun i => ((x (p i)).val : ℤ) = (x i).val + t i) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let bad i := ((x (p i)).val : ℤ) ≠ (x i).val + t i
  refine ⟨Finset.univ.filter bad, ?_, by simp [bad]⟩
  let w i : ℝ := potential (t i) (x i)
  have bound (i) : (if bad i then (1:ℝ) else 0) * n ≤
      δ * n + w i - w (p i) := by
    have aux : (if bad i then (1:ℤ) else 0) * n ≤
        |t i| + potential (t i) (x i) - potential (t (p i)) (x (p i)) := by
      rw [ht]
      rcases potential_est (hx i) with ⟨he, hg⟩|hle
      · rw [he, ite_eq_right (not_not.mpr hg), zero_mul]
      · apply le_trans _ hle; split <;> simp
    calc
      _ ≤ |(t i : ℝ)| + w i - w (p i) := by unfold w; exact_mod_cast aux
      _ ≤ _ := by
        gcongr
        exact (div_le_iff₀ hn).mp (hb i)
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
  rw [← Finset.sum_mul, Finset.sum_boole, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Equiv.sum_comp p w, add_sub_cancel_right,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at h
  rw [mul_comm]
  exact le_of_mul_le_mul_right h hn

lemma mostly_saw {k : ℕ} (hk : 0 < k) {δ : ℝ}
    (p : Equiv.Perm I) (x : I → ZMod n) (t : I → ℤ)
    (hx : ∀ i, x (p i) = x i + t i) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, |(t i : ℝ)| / n ≤ δ) :
    Mostly (k * δ) (fun i => saw k (x (p i)) = saw k (x i) + t i) := by
  refine Mostly.imp (mostly_val p (fun i => (k : ZMod n) * x i) (fun i => k * t i)
    (by simp [hx, mul_add]) (by simp [ht]) ?_) ?_
  · intro i
    rw [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hb i) (Nat.cast_nonneg _)
  · intro i hi
    unfold saw
    rw [hi, Int.add_mul_ediv_left _ _ (by positivity)]

end Saw

/-! ## Vector estimates and lifts of labels -/

open Matrix
open Real (exp log)
open MatrixApprox

variable {B : Type} {r s : ℝ}

/-- Vector analogue of `MatSmall`. -/
def VecSmall {R : Type} [Norm R] (r : ℝ) (x : B → R) : Prop :=
  ∀ i, ‖x i‖ ≤ exp r

namespace VecSmall

lemma mono {R : Type} [Norm R] {x : B → R}
    (hx : VecSmall r x) (hrs : r ≤ s) : VecSmall s x :=
  fun i => (hx i).trans (Real.exp_le_exp.mpr hrs)

variable {K : Type} [NormedField K] {x y : B → K}

lemma zero : VecSmall r (0 : B → K) := by
  intro i
  simpa using (Real.exp_pos r).le

lemma add (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x + y) :=
  fun i => norm_add_le_exp (hx i) (hy i)

lemma neg (hx : VecSmall r x) : VecSmall r (-x) :=
  fun i => by simpa using hx i

lemma sub (hx : VecSmall r x) (hy : VecSmall s y) :
    VecSmall (max r s + 1) (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma smul (hx : VecSmall r x) {a : K} (ha : ‖a‖ ≤ exp s) : VecSmall (s+r) (a • x) :=
  fun i => norm_mul_le_exp ha (hx i)

lemma signed (hx : VecSmall r x) (b : Bool) : VecSmall r (Layout.signed b x) := by
  cases b
  · exact hx
  · exact hx.neg

lemma mulVec {I : Type} [Fintype B] (hx : VecSmall r x) {M : Matrix I B K} (hM : MatSmall s M) :
    VecSmall (s + r + log (Fintype.card B)) (M *ᵥ x) := by
  intro i
  exact norm_sum_le_exp (fun j => norm_mul_le_exp (hM i j) (hx j))

end VecSmall

lemma glCast_apply [Fintype B] [DecidableEq B] (R : Type) [CommRing R]
    (g : GL B ℤ) (i j) :
    (glCast R g).val i j = (g.val i j : R) := rfl

namespace GLBound

variable [Fintype B] [DecidableEq B]

section
variable {R : Type} [CommRing R] [Norm R] {g : GL B R}

lemma mat (h : GLBound r g) : MatSmall r g.val := h.1

lemma inv (h : GLBound r g) : GLBound r g⁻¹ := ⟨h.2, by rw [inv_inv]; exact h.1⟩

lemma mono (h : GLBound r g) (hrs : r ≤ s) : GLBound s g :=
  ⟨fun i j => (h.1 i j).trans (Real.exp_le_exp.mpr hrs),
   fun i j => (h.2 i j).trans (Real.exp_le_exp.mpr hrs)⟩

end

variable {K : Type} [NormedField K]

lemma one : GLBound 0 (1 : GL B K) :=
  ⟨MatSmall.one, by rw [inv_one]; exact MatSmall.one⟩

lemma mul {g h : GL B K} (hg : GLBound r g) (hh : GLBound s h) :
    GLBound (r + s + log (Fintype.card B)) (g * h) := by
  refine ⟨hg.mat.mul hh.mat, ?_⟩
  rw [_root_.mul_inv_rev, add_comm r]
  exact hh.inv.mat.mul hg.inv.mat

lemma complex {g : GL B ℤ} (h : GLBound r g) : GLBound r (glCast ℂ g) := by
  constructor
  · intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.1 i j
  · rw [← _root_.map_inv]
    intro i j
    rw [glCast_apply, Complex.norm_intCast]
    exact h.2 i j

end GLBound

namespace Layout

lemma gsmul {R : Type} [CommRing R] [Fintype B] [DecidableEq B]
    (g : GL B R) (x : B → R) : g • x = g.val *ᵥ x := rfl

lemma smul_signed {G X : Type} [Group G] [AddGroup X] [DistribMulAction G X]
    (g : G) (b) (x : X) : g • signed b x = signed b (g • x) := by cases b <;> simp

end Layout

lemma VecSmall.gsmul {K : Type} [NormedField K] [Fintype B] [DecidableEq B] {x : B → K}
    (hx : VecSmall r x) {g : GL B K} (hg : GLBound s g) :
    VecSmall (s + r + log (Fintype.card B)) (g • x) :=
  hx.mulVec hg.mat

section Reduce
variable (n : ℕ) (x y : B → ℤ)

lemma reduce_add : reduce n (x+y) = reduce n x + reduce n y := by ext; simp [reduce]
lemma reduce_neg : reduce n (-x) = - reduce n x := by ext; simp [reduce]
lemma reduce_sub : reduce n (x-y) = reduce n x - reduce n y := by ext; simp [reduce]
lemma reduce_zero : reduce n (0 : B → ℤ) = 0 := by ext; simp [reduce]

lemma reduce_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    reduce n (g • x) = glCast (ZMod n) g • reduce n x := by
  funext i
  exact RingHom.map_mulVec (Int.castRingHom _) g.val x i

lemma frac_add : frac n (x+y) = frac n x + frac n y := by ext; simp [frac, add_div]
lemma frac_neg : frac n (-x) = - frac n x := by ext; simp [frac, neg_div]
lemma frac_sub : frac n (x-y) = frac n x - frac n y := by ext; simp [frac, sub_div]
lemma frac_zero : frac n (0 : B → ℤ) = 0 := by ext; simp [frac]

lemma frac_gsmul [Fintype B] [DecidableEq B] (g : GL B ℤ) :
    frac n (g • x) = glCast ℂ g • frac n x := by
  have e (t : B → ℤ) : frac n t = (n : ℂ)⁻¹ • (Int.castRingHom ℂ ∘ t) := by
    ext
    simp [frac, div_eq_inv_mul]
  rw [e, e, Layout.gsmul, Layout.gsmul, mulVec_smul]
  congr 1
  exact funext (RingHom.map_mulVec (Int.castRingHom ℂ) g.val x)

lemma norm_frac (i) : ‖frac n x i‖ = |(x i : ℝ)| / n := by simp [frac]

lemma cast_mul_frac [NeZero n] (i) : (n : ℂ) * frac n x i = x i := by
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)

open Layout

lemma reduce_signed (b) : reduce n (signed b x) = signed b (reduce n x) := by
  cases b <;> simp [reduce_neg]

lemma frac_signed (b) : frac n (signed b x) = signed b (frac n x) := by
  cases b <;> simp [frac_neg]

end Reduce

namespace Layout

variable {n : ℕ}

def vals (x : B → ZMod n) : B → ℤ := fun i => (x i).val

/-- Carry incurred in reducing an integral vector to its least nonnegative lift. -/
def excess (n : ℕ) (x : B → ℤ) (i : B) : ℤ :=
  (vals (reduce n x) i - x i) / n

variable [NeZero n]

@[simp] lemma reduce_vals (x : B → ZMod n) : reduce n (vals x) = x := by
  ext i; exact (Int.cast_natCast _).trans (ZMod.natCast_zmod_val _)

lemma vals_bound (x : B → ZMod n) : VecSmall 0 (frac n (vals x)) := by
  intro i
  rw [Real.exp_zero, norm_frac, div_le_one (by exact_mod_cast NeZero.pos n)]
  unfold vals
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (x i).val_lt.le

lemma excess_eq (x : B → ℤ) (i) :
    n * excess n x i = vals (reduce n x) i - x i := by
  unfold excess
  apply Int.mul_ediv_cancel'
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  exact congrFun (reduce_vals (reduce n x)) i

lemma cast_excess (x : B → ℤ) (i) :
    (excess n x i : ℂ) = frac n (vals (reduce n x)) i - frac n x i := by
  apply mul_left_cancel₀ (show (n : ℂ) ≠ 0 from by exact_mod_cast NeZero.ne n)
  rw [mul_sub, cast_mul_frac, cast_mul_frac]
  exact_mod_cast excess_eq x i

lemma excess_bound {x : B → ℤ} (hx : VecSmall r (frac n x)) :
    VecSmall (max 0 r + 1) (excess n x) := by
  intro i
  change |((excess n x i : ℤ) : ℝ)| ≤ _
  rw [← Complex.norm_intCast, cast_excess]
  exact (vals_bound _).sub hx i

variable {e : Layout}

/-- Read formula relative to a chosen lift, phrased with the sum point. -/
lemma scan_read (m : e.Machine ℂ) (b a) {P : GL e.B ℂ}
    (h : ∀ y : e.B → ℂ, (P • y) m.r = y m.r) {t : e.Sector} {x : e.B → ℤ}
    (hx : reduce e.n x = m.position true t) (z : e.B → ℂ) :
    e.n * z m.r + m.scanCarry b a t =
      (e.n : ℂ) * (SumPoint P e.n z x m.r +
        (excess e.n x m.r - (t.1.guess b a).val)) := by
  have hz : (P⁻¹ • z) m.r = z m.r := by rw [← h (P⁻¹ • z), smul_inv_smul]
  rw [Machine.scanCarry, SumPoint, Pi.add_apply, ← gsmul, hz,
    cast_excess, hx]
  have he : (e.n : ℂ) * frac e.n (vals (m.position true t)) m.r =
      ((m.position true t m.r).val : ℂ) := by
    rw [cast_mul_frac, vals, Int.cast_natCast]
  rw [← he]
  ring

/-- Sum point in terms of the GL action. -/
lemma sumPoint_def [Fintype B] [DecidableEq B] (P : GL B ℂ) (l : ℕ) (z x) :
    SumPoint P l z x = P⁻¹ • z + frac l x := rfl

lemma sumPoint_action (w : e.WorldData) (v) (T : GL e.B ℤ) (z x) :
    SumPoint (w.P (!v)) e.n (w.action v T • z) (T • x) =
      glCast ℂ T • SumPoint (w.P v) e.n z x := by
  simp [sumPoint_def, World.action, mul_smul, frac_gsmul, smul_add]

abbrev Box (r : ℝ) := ↥(Finset.Icc (-⌈exp r⌉) ⌈exp r⌉)

def box {x : ℤ} (h : ‖x‖ ≤ exp r) : Box r :=
  ⟨x, Finset.mem_Icc.mpr (abs_le.mp (by
    have h' : |(x:ℝ)| ≤ (⌈exp r⌉ : ℤ) := h.trans (Int.le_ceil _)
    exact_mod_cast h'))⟩

lemma card_box (hr : 0 ≤ r) : (Fintype.card (Box r) : ℝ) ≤ exp (r + 5) := by
  have h1 : 0 ≤ ⌈exp r⌉ := by positivity
  rw [Fintype.card_coe, ← Int.cast_natCast (R := ℝ),
    Int.card_Icc_of_le _ _ (by omega), Real.exp_add]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 5) (Real.exp_pos r).le
  linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma box_bound (hr : 0 ≤ r) (x : Box r) : ‖x.val‖ ≤ exp (r+1) := by
  have h := abs_le.mpr (Finset.mem_Icc.mp x.property)
  change |(x.val : ℝ)| ≤ _
  apply le_trans (b := (⌈exp r⌉ : ℝ))
  · exact_mod_cast h
  · rw [Real.exp_add]
    have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
    linarith [Int.ceil_lt_add_one (exp r), Real.one_le_exp hr]

lemma card_carry (e : Layout) : (Fintype.card e.Carry : ℝ) ≤ exp (5 * e.s + 5) :=
  card_box (by positivity)

lemma carry_bound (x : e.Carry) : ‖x.val‖ ≤ exp (5 * e.s + 1) :=
  box_bound (by positivity) x

def mkCarry (e : Layout) {x : ℤ} (h : ‖x‖ ≤ exp (5 * e.s)) : e.Carry :=
  box h

instance : Nonempty e.Carry := ⟨mkCarry e (x := 0) (by rw [norm_zero]; positivity)⟩

/-- A finite collection for expansion tags (frames, carries, guesses). -/
@[ext]
structure Tile (e : Layout) (r : ℝ) where
  frame : GL e.B ℤ
  carry : e.B → ℤ
  guess : e.Carry
  frame_bnd : GLBound r frame
  carry_bnd : VecSmall r carry

def tileEmb (e : Layout) (r) :
    e.Tile r ↪ ((e.B × e.B) ⊕ e.B → Box r) × e.Carry where
  toFun t := (Sum.elim (fun ij => box (t.frame_bnd.mat ij.1 ij.2))
    (fun i => box (t.carry_bnd i)), t.guess)
  inj' _ _ h :=
    Tile.ext (Units.ext (Matrix.ext fun i j =>
      congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inl (i,j)))))
    (funext fun i => congrArg Subtype.val (congrFun (congrArg Prod.fst h) (.inr i)))
    (congrArg Prod.snd h)

instance : Fintype (e.Tile r) := Fintype.ofInjective _ (tileEmb e r).injective

lemma card_tile (e : Layout) (hr : 0 ≤ r) :
    (Fintype.card (e.Tile r) : ℝ) ≤
      exp (((Fintype.card e.B : ℝ)^2 + Fintype.card e.B) * (r+5) + (5 * e.s + 5)) := by
  apply le_trans (Nat.cast_le.mpr (Fintype.card_le_of_injective _ (tileEmb e r).injective))
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_prod,
    Nat.cast_mul, Nat.cast_pow, Real.exp_add, sq, ← Nat.cast_mul, ← Nat.cast_add,
    Real.exp_nat_mul]
  gcongr
  · exact card_box hr
  · exact card_carry _

end Layout

section SawVec
variable {n : ℕ}

/-- Vector of saws at log frequency `r`. -/
def sawVec (r : ℝ) (x : B → ZMod n) (i : B) : ℤ :=
  saw ⌈exp r⌉₊ (x i)

variable [NeZero n]

lemma sawVec_bound (r : ℝ) (x : B → ZMod n) :
    VecSmall (-r) (frac n (sawVec r x)) := by
  intro i
  rw [norm_frac, Real.exp_neg, div_le_iff₀ (by exact_mod_cast NeZero.pos n),
    ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (abs_nonneg _))
  exact_mod_cast (abs_saw_mul_lt (k := ⌈exp r⌉₊) (by positivity) (x i)).le

lemma mostly_sawVec [Fintype B] [Nonempty B] {I : Type*} [Fintype I] (hr : 0 ≤ r)
    (p : Equiv.Perm I) (x : I → B → ZMod n) (t : I → B → ℤ)
    (hx : ∀ i, x (p i) = x i + reduce n (t i)) (ht : ∀ i, t (p i) = t i)
    (hb : ∀ i, VecSmall s (frac n (t i))) :
    Mostly (exp (log (Fintype.card B) + (r + 1 + s)))
      (fun i => sawVec r (x (p i)) = sawVec r (x i) + t i) := by
  rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_add]
  suffices ∀ j : B, Mostly (exp (r+1) * exp s)
      (fun i => sawVec r (x (p i)) j = sawVec r (x i) j + t i j) from
    (mostly_forall this).imp (fun _ h => funext h)
  intro j
  refine (mostly_saw (k := ⌈exp r⌉₊) (by positivity) p (fun i => x i j) (fun i => t i j)
    (fun i => congrFun (hx i) j) (by simp [ht])
    (δ := exp s) (fun i => by simpa only [norm_frac] using hb i j)).mono ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [Real.exp_add]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos r).le
  linarith [Nat.ceil_lt_add_one (Real.exp_pos r).le, Real.one_le_exp hr]

end SawVec

end OAI.NumberTheory.Transcendence.Mobile
