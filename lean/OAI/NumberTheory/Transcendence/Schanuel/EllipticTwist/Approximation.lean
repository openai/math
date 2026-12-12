module

public import OAI.NumberTheory.Transcendence.Schanuel.DiskExit.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Alphabet
public import Mathlib.Analysis.Complex.Schwarz

/-! # Approximation near the period lattice (§F11)

Problem: the meromorphic matrix gate, valued in a “room” with
W geometry, gives a holomorphic field on ℍ; how to compare it with
the classical reading? Each label carries an elliptic variable z.
On exiting towards a lattice point n, the boundary state lies near
the quantum knot: the frequencies (quantum ghost coordinates) get
phases labelled by n. The lattice transformation law reduces to
paying for the matrix just off zero. Towards that hole we use:

* residue peeled by a bounded number of layers, using that each
  diagonal costs one bit of temperature change plus logarithmic
  drift, between free constant rotations;
* final g(0), hot gate only, drift;
* final g(0)⁻¹g(z), analytic near identity, tiny analytic test.

This is uniform over arbitrary alphabets of frequencies, which
may be shifted in total by any c (again a cheap bit operation).
Thus the center state approximates the W-center of the knots.
We tolerate small failure branches and interpolation chords.

* Lens: abstraction to a few features of matrix gate action.
* chart_modular, Lens.baseDisk: field properties.
* Lens.rough, Lens.quantum: rough and precise comparison.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticTwist

open UpperHalfPlane Filter
open scoped Topology

open CAT MeasureTheory Metric
open scoped Matrix Matrix.Norms.Elementwise MatrixGroups

/-! Abstract action on anchors: matrix f(x,q) controls for label x a
block diagonal ghost gate. The label-only and ghost-only factors are
cheap (entropy of transferred bit / log drift, respectively).
`tiny` is the analytic estimate from §F3. -/

abbrev Controls (X Q : Type) := X → Q → Block

variable {X Q : Type} {Y : Type*}

def valid (f : Controls X Q) : Prop := ∀ x q, (f x q).det = 1

structure Lens [MetricSpace Y] [WSpace Y] (k C : ℝ) (play : Controls X Q → Y) : Prop where
  one_le : 1 ≤ k
  budget : 1 ≤ C
  left (a b : Controls X Q) : valid a → valid b →
    dist (play (a*b)) (play a) = dist (play b) (play 1)
  holo (f : ℂ → Controls X Q) :
    (∀ z ∈ closedBall (0 : ℂ) 1, valid (f z)) →
    (∀ x q a b, ContinuousOn (fun z => f z x q a b) (closedBall 0 1)) →
    (∀ x q a b, DifferentiableOn ℂ (fun z => f z x q a b) (ball 0 1)) →
    ∃ loop : C(Circle, Y), (∀ z : Circle, loop z = play (f z)) ∧ wCenter loop = play (f 0)
  global_bd (h : ℝ) (f : Controls X Q) : 0 ≤ h → valid f →
    (∀ x q, ‖f x q‖ ≤ Real.exp h) →
    dist (play f) (play 1) ≤ 100 * ((h+1)/k + √(width X))
  label (h : ℝ) (f : X → Block) : 0 ≤ h →
    (∀ x, (f x).det = 1) → (∀ x, ‖f x‖ ≤ Real.exp h) →
    dist (play (fun x _ => f x)) (play 1) ≤ 100 * (h/k + 1)
  ghost (h : ℝ) (f : Q → Block) : 0 ≤ h →
    (∀ q, (f q).det = 1) → (∀ q, ‖f q‖ ≤ Real.exp h) →
    dist (play (fun _ => f)) (play 1) ≤ 100 * (h/k + 1)
  free (f : Q → Block) :
    (∀ q, (f q).det = 1) → (∀ q, f q ∈ unitary Block) → play (fun _ => f) = play 1
  tiny (r : X → ℂ) (f : Q → ℂ → Block) :
    (∀ x, ‖r x‖ ≤ Real.exp (-k)) → (∀ q, f q 0 = 1) →
    (∀ q z, ‖z‖ ≤ 1 → (f q z).det = 1) →
    (∀ q z, ‖z‖ ≤ 1 → ‖f q z - 1‖ ≤ 1/100) →
    (∀ q z, ‖z‖ ≤ 1 → ∀ a b, DifferentiableAt ℂ (fun w => f q w a b) z) →
    dist (play (fun x q => f q (r x))) (play 1) ≤ C

def prismat (g : Gate) (τ : ℍ) (p : Q → Row) (z : X → ℂ) : Controls X Q :=
  fun x q => g.G τ (p q) (z x)

def knot (p : Q → Row) (n : X → IntRow) : Controls X Q :=
  fun x q => phased (n x) (p q)

def chart (g : Gate) (τ : ℍ) (p : Q → Row) (x : X → Row) : Controls X Q :=
  prismat g τ p (fun i => arg τ (x i))

def toll (g : Gate) (C : ℝ) := 10000 + 10000 * g.C + C

lemma toll_ge (g) {C} (hc : 1 ≤ C) : 1 ≤ toll g C := by
  unfold toll; linarith [g.pos]

lemma prismat_valid {τ} {z : X → ℂ} {p : Q → Row} (g)
    (hp : ∀ q, Valid (p q)) (hz : ∀ x, Away τ (z x)) :
    valid (prismat g τ p z) := fun x q => g.det _ _ _ (hp q) (hz x)

lemma chart_modular (g) (γ : SL(2, ℤ)) (τ)
    {p : Q → Row} {x : X → Row} (hp : ∀ q, Valid (p q)) (hx : ∀ i, Off (x i)) :
    chart g (γ • τ) (move γ ∘ p) (move γ ∘ x) = chart g τ p x := by
  funext i q
  exact g.transform _ _ _ _ (hp q) (hx i)

lemma phase_add (n) (p c) : phase n (p+c) = phase n p * phase n c := by
  unfold phase
  rw [← Complex.exp_add]; congr 1
  simp
  ring

lemma phased_add (n) (p c) : phased n (p+c) = phased n p * phased n c := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [phased, phase_add, mul_comm, Matrix.mul_apply, Fin.sum_univ_two]

lemma norm_phased (n) (p) : ‖phased n p‖ ≤ 1 := by
  have a (p) : ‖phase n p‖ = 1 := by simp [phase,Complex.norm_exp]
  apply (Matrix.norm_le_iff zero_le_one).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp [phased,a]

lemma det_phased (n) (p) : (phased n p).det = 1 := by
  simp [phased, Matrix.det_fin_two, ← phase_add]
  simp [phase]

lemma knot_valid (p : Q → Row) (n : X → IntRow) : valid (knot p n) := fun _ _ => det_phased ..

lemma prismat_lattice (g) {τ} {p : Q → Row} {z : X → ℂ} (n : X → IntRow)
    (hp : ∀ q, Valid (p q)) (hz : ∀ x, Away τ (z x)) :
    prismat g τ p (fun x => z x + lat τ (n x)) = knot p n * prismat g τ p z := by
  funext x q
  exact g.lattice _ _ _ _ (hp q) (hz x)

open Matrix

lemma adjugate_bound (A : Block) : ‖A.adjugate‖ ≤ ‖A‖ := by
  rw [adjugate_fin_two]
  apply (Matrix.norm_le_iff (norm_nonneg _)).mpr
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> exact norm_entry_le_entrywise_sup_norm _

lemma mul_bound (A B : Block) : ‖A * B‖ ≤ 2 * (‖A‖ * ‖B‖) := by
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  rw [mul_apply, Fin.sum_univ_two,two_mul]
  have h (k) : ‖A i k * B k j‖ ≤ ‖A‖ * ‖B‖ := by
    rw [norm_mul]
    gcongr <;> exact norm_entry_le_entrywise_sup_norm _
  exact (norm_add_le _ _).trans (add_le_add (h _) (h _))

namespace Peel
variable {f : ℂ → Block} {B : ℝ} (p : Peel f (Real.exp B))

def shrink (B) := Real.exp (-(2*B+2000))

lemma shrink_pos (B) : 0 < shrink B := Real.exp_pos _

lemma shrunk (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖shrink B * z‖ < 1/4 := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (shrink_pos _).le]
  apply lt_of_le_of_lt (mul_le_of_le_one_right (shrink_pos _).le hz)
  rw [shrink, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [Real.add_one_le_exp (2*B+2000)])

def tail (z : ℂ) : Block := (p.g 0).adjugate * p.g (shrink B * z)

lemma tail_zero : p.tail 0 = 1 := by
  rw [tail,mul_zero,adjugate_mul,p.det _ (by norm_num),one_smul]

lemma tail_det (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (p.tail z).det = 1 := by
  rw [tail,det_mul,p.det _ (shrunk bh _ hz).le, det_adjugate,p.det _ (by norm_num)]
  simp

lemma tail_hol (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) (a b) :
    DifferentiableAt ℂ (fun w => p.tail w a b) z := by
  have c (i) := (p.hol _ (shrunk bh _ hz).le i b).comp z
    (differentiableAt_id.const_mul (shrink B : ℂ))
  simp only [tail,mul_apply,Fin.sum_univ_two]
  exact ((c _).const_mul _).add ((c _).const_mul _)

lemma tail_tiny (bh : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖p.tail z - 1‖ ≤ 1/100 := by
  let t := shrink B * z
  have ht : ‖t‖ < 1/4 := shrunk bh _ hz
  have diff : ‖p.g t - p.g 0‖ ≤ 2 * Real.exp B / (1/4) * ‖t‖ := by
    apply (Matrix.norm_le_iff (by positivity)).mpr
    intro i j
    rw [Matrix.sub_apply, ← dist_eq_norm, ← dist_zero_right t]
    have bd (x) (hx : ‖x‖ ≤ 1/4) : ‖p.g x i j‖ ≤ Real.exp B :=
      (norm_entry_le_entrywise_sup_norm _).trans (p.bound x hx)
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (f := fun w => p.g w i j)
    · intro x hx
      exact (p.hol x (le_of_lt (by simpa using hx)) i j).differentiableWithinAt
    · intro x hx
      rw [mem_closedBall,dist_eq_norm,two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (bd _ (le_of_lt (by simpa using hx)))
        (bd _ (by norm_num)))
    · simpa using ht
  rw [← p.tail_zero,tail,tail,mul_zero, ← mul_sub]
  apply (mul_bound _ _).trans
  have tb : ‖t‖ ≤ shrink B := by
    dsimp only [t]
    rw [ norm_mul, Complex.norm_real, Real.norm_of_nonneg (shrink_pos _).le]
    exact mul_le_of_le_one_right (shrink_pos _).le hz
  calc
    _ ≤ 2 * (Real.exp B * (2 * Real.exp B / (1/4) * shrink B)) := by
      apply mul_le_mul_of_nonneg_left (mul_le_mul _ (diff.trans _) (norm_nonneg _) (Real.exp_pos _).le)
        (by norm_num)
      · exact (adjugate_bound _).trans (p.bound _ (by norm_num))
      · gcongr
    _ ≤ _ := by
      rw [shrink, Real.exp_neg, Real.exp_add, two_mul B,Real.exp_add]
      field_simp
      linarith [Real.add_one_le_exp 2000]

lemma tail_eq (w : ℂ) : p.g w = p.g 0 * p.tail (w / shrink B) := by
  rw [tail,mul_div_cancel₀ _ (by exact_mod_cast (shrink_pos _).ne'),
    ← mul_assoc,mul_adjugate,p.det 0 (by norm_num),one_smul,one_mul]

end Peel

open scoped Classical in
def root (z : ℂ) : ℂ := if z = 0 then 0 else Complex.exp (Complex.log z / 2)

lemma root_sq (z) : root z ^ 2 = z := by
  obtain rfl|h := eq_or_ne z 0
  · simp [root]
  rw [root,ite_eq_right h,sq, ← Complex.exp_add, add_halves, Complex.exp_log h]

lemma root_ne {z} (hz : z ≠ 0) : root z ≠ 0 := fun e =>
  hz (by rw [← root_sq z,e]; simp)

def sl (z : ℂ) : Block := (root z)⁻¹ • layer z

lemma sl_det {z} (hz : z ≠ 0) : (sl z).det = 1 := by
  rw [sl,det_smul]
  simp [layer,det_fin_two,root_sq,hz]

lemma sl_bd {z h} (hz : Real.exp (-h) ≤ ‖z‖) (z1 : ‖z‖ ≤ 1) :
    ‖sl z‖ ≤ Real.exp h := by
  have r : ‖root z‖ ^ 2 = ‖z‖ := by rw [← norm_pow,root_sq]
  have t : Real.exp (-h) ≤ ‖root z‖ := hz.trans (by nlinarith [norm_nonneg (root z)])
  have b : ‖layer z‖ ≤ 1 := by
    apply (Matrix.norm_le_iff zero_le_one).mpr
    intro i j
    fin_cases i <;> fin_cases j <;> simp [layer,z1]
  rw [sl,norm_smul,norm_inv]
  apply (mul_le_of_le_one_right (by positivity) b).trans
  simpa [Real.exp_neg] using inv_anti₀ (Real.exp_pos _) t

lemma Peel.factor {f B} (p : Peel f (Real.exp B)) {z} (hz : z ≠ 0) (z1 : ‖z‖ ≤ 1/4) :
    f z = p.g 0 * p.tail (z / shrink B) *
      sl z * p.u 0 * sl z * p.u 1 * sl z * p.u 2 * sl z * p.u 3 := by
  rw [← p.tail_eq]
  simp only [sl,smul_mul_assoc,mul_smul_comm, ← p.eqn z hz z1, smul_smul]
  suffices (root z)⁻¹ * ((root z)⁻¹ * ((root z)⁻¹ * (root z)⁻¹)) * z^2 = 1 by
    rw [this,one_smul]
  field_simp [root_ne hz]
  rw [show (4:ℕ) = 2*2 by rfl, pow_mul,root_sq]

variable [MetricSpace Y]

def OK (play : Controls X Q → Y) (a : Controls X Q) (b : ℝ) : Prop :=
  valid a ∧ dist (play a) (play 1) ≤ b

namespace Lens
variable [WSpace Y] {play : Controls X Q → Y} {k C : ℝ} (l : Lens k C play)
include l

lemma mul {a b s t} (ha : OK play a s) (hb : OK play b t) :
    OK play (a*b) (s+t) := by
  refine ⟨fun x q => ?_, ?_⟩
  · simp [ha.1 x q,hb.1 x q]
  · apply (dist_triangle _ (play a) _).trans
    rw [l.left a b ha.1 hb.1, add_comm]
    exact add_le_add ha.2 hb.2

private lemma tail_control {f : Q → ℂ → Block} {B L : ℝ} (bh : 0 ≤ B)
    (big : k + (2*B+2000) + 2 ≤ L)
    (p : ∀ q, Peel (f q) (Real.exp B))
    {z : X → ℂ} (hi : ∀ x, ‖z x‖ ≤ 2 * Real.exp (-L)) :
    OK play (fun x q => (p q).tail (z x / Peel.shrink B)) C := by
  have h (x) : ‖z x / Peel.shrink B‖ ≤ Real.exp (-k) := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Peel.shrink_pos _).le,
      div_le_iff₀ (Peel.shrink_pos _)]
    calc
      _ ≤ 2 * Real.exp (-L) := hi x
      _ ≤ Real.exp 1 * Real.exp (-L) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [Peel.shrink, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]; linarith
  constructor
  · exact fun x q => (p q).tail_det bh _ ((h x).trans
      (Real.exp_le_one_iff.mpr (by linarith [l.one_le])))
  · exact l.tiny _ _ h (fun q => (p q).tail_zero) (fun q => (p q).tail_det bh)
      (fun q => (p q).tail_tiny bh) (fun q => (p q).tail_hol bh)

private lemma near_control {f : Q → ℂ → Block} {B L : ℝ} (bh : 0 ≤ B)
    (big : k + (2*B+2000) + 2 ≤ L)
    (p : ∀ q, Peel (f q) (Real.exp B))
    {z : X → ℂ} (lo : ∀ x, Real.exp (-L) ≤ ‖z x‖)
    (hi : ∀ x, ‖z x‖ ≤ 2 * Real.exp (-L)) :
    OK play (fun x q => f q (z x)) (C + 500 * (L/k+1)) := by
  have k1 := l.one_le
  have zn (x) : z x ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le (lo x))
  have z1 (x) : ‖z x‖ ≤ 1/4 := by
    apply (hi x).trans
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp L]
  have s : OK play (fun x _ => sl (z x)) (100 * (L/k+1)) :=
    ⟨fun x _ => sl_det (zn x), l.label L _ (by linarith) (fun x => sl_det (zn x))
      (fun x => sl_bd (lo x) ((z1 x).trans (by norm_num)))⟩
  have u (i) : OK play (fun _ q => (p q).u i) 0 := by
    refine ⟨fun _ q => (p q).special i, ?_⟩
    rw [l.free _ (fun q => (p q).special i) (fun q => (p q).unitary i),dist_self]
  have g : OK play (fun _ q => (p q).g 0) (100 * (L/k+1)) :=
    ⟨fun _ q => (p q).det _ (by norm_num), l.ghost L _ (by linarith)
      (fun q => (p q).det _ (by norm_num))
      (fun q => ((p q).bound _ (by norm_num)).trans (Real.exp_le_exp.mpr (by linarith)))⟩
  have h := l.mul g (l.tail_control bh big p hi)
  have h := l.mul (l.mul h s) (u 0)
  have h := l.mul (l.mul h s) (u 1)
  have h := l.mul (l.mul h s) (u 2)
  have h := l.mul (l.mul h s) (u 3)
  convert h using 1
  · funext x q
    exact (p q).factor (zn x) (z1 x)
  · ring

variable {τ : ℍ} {p : Q → Row} {h : ℝ}

theorem rough (g : Gate) (yt : 1/2 ≤ τ.im) (hn : 0 ≤ h)
    (hp : ∀ q, Guard τ h (arg τ (p q + p q)))
    {z : X → ℂ} (hz : ∀ x, Guard τ h (z x)) :
    dist (play (prismat g τ p z)) (play 1) ≤
      toll g C / 4 * ((τ.im + h)/k + √(width X)) := by
  have y : 1/2 ≤ τ.im + h := by linarith
  have k1 := l.one_le
  have c1 := l.budget
  have G := g.pos
  have kp : 0 < k := by linarith
  apply (l.global_bd (g.C * (τ.im + h)) _ (mul_nonneg G.le (by linarith))
    (prismat_valid g (fun q => (away_iff ..).mp (hp q).away) (fun x => (hz x).away))
    (fun x q => g.bound _ yt _ _ _ hn (hp q) (hz x))).trans
  unfold toll
  rw [mul_add,mul_add _ (_ / k)]
  apply add_le_add
  · rw [← mul_div_assoc, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ kp.le
    nlinarith
  · gcongr; linarith

lemma knot_shift (p : Q → Row) (n : X → IntRow) (c : Row) :
    dist (play (knot p n)) (play (knot (fun q => p q - c) n)) ≤ 100 := by
  have e : knot p n = knot (fun q => p q - c) n * knot (fun _ => c) n := by
    funext x q
    exact (congrArg (phased (n x)) (sub_add_cancel (p q) c)).symm.trans (phased_add ..)
  rw [e,l.left _ _ (knot_valid _ _) (knot_valid _ _)]
  unfold knot
  simpa using l.label 0 (fun x => phased (n x) c) le_rfl (fun x => det_phased ..)
    (fun x => by simpa using norm_phased (n x) c)

lemma hole (g : Gate) (yt : 1/2 ≤ τ.im) (hn : 0 ≤ h)
    (hp : ∀ q, Guard τ h (arg τ (p q + p q)))
    {L} (large : toll g C * (τ.im + h + k) ≤ L)
    {z : X → ℂ} (hz : ∀ x, Guard τ L (z x))
    {n : X → IntRow} (near : ∀ x, dist (z x) (lat τ (n x)) ≤ 2 * Real.exp (-L))
    (c : Row) :
    dist (play (prismat g τ p z)) (play (knot (fun q => p q - c) n)) ≤
      toll g C * (L/k) := by
  let w (x) := z x - lat τ (n x)
  have v (q) : Valid (p q) := (away_iff ..).mp (hp q).away
  have a (x) : Away τ (w x) := fun m e =>
    (hz x).away (m + n x) (by rw [lat_add, ← e]; exact (sub_add_cancel ..).symm)
  have e : prismat g τ p z = knot p n * prismat g τ p w := by
    simpa [w] using prismat_lattice g n v a
  apply (dist_triangle _ (play (knot p n)) _).trans
  rw [e, l.left _ _ (knot_valid _ _) (prismat_valid g v a)]
  have k1 := l.one_le
  have c1 := l.budget
  have G := g.pos
  have b : 0 ≤ g.C * (τ.im + h) := mul_nonneg G.le (by linarith)
  have big : k + (2 * (g.C * (τ.im + h)) + 2000) + 2 ≤ L := by
    apply le_trans _ large
    unfold toll
    nlinarith
  have ok := l.near_control b big (fun q => g.peel _ yt _ _ hn (hp q))
    (z := w) (fun x => by simpa [w,dist_eq_norm] using hz x (n x))
    (fun x => by simpa [w,dist_eq_norm] using near x)
  apply (add_le_add ok.2 (l.knot_shift p n c)).trans
  have r : 1 ≤ L/k := (le_div_iff₀ (by linarith : 0 < k)).mpr (by linarith)
  unfold toll
  nlinarith

lemma baseDisk (g : Gate) {x : X → Row} (hp : ∀ q, Valid (p q)) (hx : ∀ i, Off (x i))
    (t : ℂ → ℍ) (tc : ContinuousOn (fun z => (t z : ℂ)) (closedBall 0 1))
    (td : DifferentiableOn ℂ (fun z => (t z : ℂ)) (ball 0 1)) :
    ∃ loop : C(Circle, Y), (∀ z : Circle, loop z = play (chart g (t z) p x)) ∧
      wCenter loop = play (chart g (t 0) p x) := by
  apply l.holo (fun z => chart g (t z) p x)
  · exact fun z _ => prismat_valid g hp (fun i => (away_iff ..).mpr (hx i))
  · intro i q a b z hz
    have c := g.holBase _ _ (hp q) (hx i) (t z) a b
    have r := c.continuousAt.comp_continuousWithinAt (f := fun z => (t z : ℂ)) (tc z hz)
    simpa [Function.comp_def,chart,prismat,coord] using r
  · intro i q a b z hz
    have c := g.holBase _ _ (hp q) (hx i) (t z) a b
    have r := c.comp_differentiableWithinAt z (td z hz)
    simpa [Function.comp_def,chart,prismat,coord] using r

variable [Space Y]

omit l [WSpace Y] in
private lemma chord_bound (x : Y) (r : ℝ) : Geoconvex {y | dist x y ≤ r} := by
  intro a ha b hb t
  change dist x a ≤ r at ha
  change dist x b ≤ r at hb
  have h := dist_chord_le x x a b t
  rw [chord_same] at h
  exact h.trans (by nlinarith [t.property.1,t.property.2])

/-- DiskExit loop hits `knot` on success, identity on failure. -/
theorem quantum (g : Gate) (yt : 1/2 ≤ τ.im) (hn : 0 ≤ h)
    (hp : ∀ q, Guard τ h (arg τ (p q + p q)))
    {z : X → ℂ} (hz : ∀ x, Guard τ h (z x))
    {L} (large : toll g C * (τ.im + h + k) ≤ L)
    {B ε} (P : DiskExit.SimultaneousExit X τ (Real.exp (-L)) z B ε)
    (c : Row) :
    dist (play (prismat g τ p z))
        (wCenter (P.loop (fun n => play (knot (fun q => p q - c) n)) (play 1))) ≤
      toll g C * (L/k + √(width X) * ε) := by
  have t1 := toll_ge g l.budget
  have k1 := l.one_le
  have kp : 0 < k := by linarith
  have t0 : 0 ≤ toll g C := by linarith
  have yl : τ.im + h + k ≤ L :=
    (le_mul_of_one_le_left (by linarith) t1).trans large
  have hl : Real.exp (-L) ≤ Real.exp (-h) := Real.exp_le_exp.mpr (by linarith)
  have v (q) : Valid (p q) := (away_iff ..).mp (hp q).away
  have guard (u) (hu : u ∈ closedBall (0 : ℂ) 1) (x) : Guard τ L (P.d u x) :=
    fun n => (le_min le_rfl (hl.trans (hz x n))).trans (P.lower u hu x n)
  let f (u) := prismat g τ p (P.d u)
  have d (x q a b u) (hu : u ∈ closedBall (0 : ℂ) 1) :
      DifferentiableAt ℂ (fun t => f t x q a b) u :=
    (g.hol _ _ _ (v q) (guard u hu x).away a b).comp
      (g := fun w => (g.G τ (p q) w) a b) (f := fun w => P.d w x) u (P.hol x u hu).differentiableAt
  obtain ⟨loop,e,w⟩ := l.holo f
    (fun u hu => prismat_valid g v (fun x => (guard u hu x).away))
    (fun x q a b u hu => (d x q a b u hu).continuousAt.continuousWithinAt)
    (fun x q a b u hu => (d x q a b u (ball_subset_closedBall hu)).differentiableWithinAt)
  dsimp only [f] at w
  rw [P.zero] at w
  rw [← w]
  apply (dist_wCenter_le ..).trans
  let s (u : Circle) := toll g C * (L/k + √(width X) * P.q u)
  have sc : Continuous s :=
    continuous_const.mul (continuous_const.add (continuous_const.mul P.continuous_q))
  refine le_trans (integral_mono (loop_integrable
    (loop.continuous.dist (ContinuousMap.continuous _))) (loop_integrable sc) ?_) ?_
  · intro u
    dsimp only
    rw [e]
    have gu := guard u (sphere_subset_closedBall u.property)
    apply P.of_loop (R := fun y => dist (play (f u)) y ≤ s u) (chord_bound _ _)
    · intro good
      apply (l.hole g yt hn hp large gu (fun x => (P.near u good x).le) c).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (Real.sqrt_nonneg _) (P.nonneg u))) t0
    · intro bad
      apply (l.rough g yt (by linarith : 0 ≤ L)
        (fun q n => hl.trans (hp q n)) gu).trans
      rw [div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ t0
      rw [add_div, div_right_comm (_ + _)]
      apply add_le_add
      · gcongr; linarith
      · rw [div_eq_mul_one_div]
        gcongr
  · unfold s
    rw [integral_const_mul, integral_add (integrable_const _)
      ((loop_integrable P.continuous_q).const_mul _), integral_const, integral_const_mul]
    simp
    gcongr
    exact P.small
