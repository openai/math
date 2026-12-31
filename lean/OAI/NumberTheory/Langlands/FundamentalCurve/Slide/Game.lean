module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.VarTransfer

/-!
# Analytic data for sliding estimates

We work with the real price data throughout the variation calculation.
The source in degrees on graded lattices comes back only at the end.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slide

open Filter Topology MeasureTheory Set

/-- Quadratic and cross term. -/
structure Quad (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  b : E →L[ℝ] E →L[ℝ] ℝ

namespace Quad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : Quad E)
  {X : Type*} [TopologicalSpace X] {f g : X → E}

def val (x : E) := q.b x x

instance : CoeFun (Quad E) (fun _ => E → ℝ) := ⟨Quad.val⟩

def cross (x y : E) := q.b x y + q.b y x

@[fun_prop]
theorem cont (hf : Continuous f) : Continuous (fun z => q (f z)) := by
  unfold val; fun_prop

@[fun_prop]
theorem cont_cross (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => q.cross (f z) (g z)) := by unfold cross; fun_prop

lemma zero : q 0 = 0 := by simp [val]

lemma add (x y) : q (x+y) = q x + q.cross x y + q y := by simp [val,cross]; ring

lemma scale (r : ℝ) (x) : q (r • x) = r^2 * q x := by simp [val]; ring

lemma symm (x y) : q.cross x y = q.cross y x := add_comm ..

lemma scale_left (r : ℝ) (x y) : q.cross (r • x) y = r * q.cross x y := by
  simp [cross,mul_add]

lemma scale_right (r : ℝ) (x y) : q.cross x (r • y) = r * q.cross x y := by
  rw [q.symm, scale_left, q.symm y]

lemma deriv (x y) (p : ℝ) :
    HasDerivAt (fun t : ℝ => q (x + t • y)) (q.cross x y + 2 * q y * p) p := by
  have d := hasDerivAt_id' p
  have e := (((d.mul_const (q.cross x y)).const_add (q x)).add
    ((d.mul d).mul_const (q y)))
  rw [show 1*q.cross x y + (1*p+p*1)*q y = q.cross x y + 2*q y*p by ring] at e
  simp only [add,scale_right,scale,sq]
  exact e

end Quad

/-- Call, put. -/
structure Book where
  c : ℝ → ℝ
  p : ℝ → ℝ
  cpos (t) : 0 ≤ c t
  ppos (t) : 0 ≤ p t
  cmono : Antitone c
  pmono : Monotone p
  cc : Continuous c
  pc : Continuous p

namespace Book

variable (b : Book)

/-- First absolute tail cost. -/
def tail (g t : ℝ) := b.c (g+t) + b.p (g-t)

/-- Cost integral (truncated half energy). -/
def half (g R : ℝ) := intg 0 R (b.tail g)

lemma tail0 (g) : b.tail g 0 = b.c g + b.p g := by simp [tail]

lemma tail_pos (g t) : 0 ≤ b.tail g t := add_nonneg (b.cpos _) (b.ppos _)

lemma tail_mono (g) : Antitone (b.tail g) :=
  fun _ _ h => add_le_add (b.cmono (by linarith)) (b.pmono (by linarith))

lemma tail_cont (g) : Continuous (b.tail g) :=
  (b.cc.comp (continuous_const.add continuous_id)).add
    (b.pc.comp (continuous_const.sub continuous_id))

lemma half_pos (g) {R} (h : 0 ≤ R) : 0 ≤ b.half g R :=
  intg_nonneg h (b.tail_cont _) fun _ _ => b.tail_pos ..

lemma half_mono (g) : Monotone (b.half g) := by
  intro a r h
  unfold half
  rw [← intg_chain 0 a r]
  exact le_add_of_nonneg_right (intg_nonneg h (b.tail_cont _) fun _ _ => b.tail_pos ..)

/-- Form with absolute prices. -/
lemma half_eq (g R) : b.half g R = intg g (g+R) b.c + intg (g-R) g b.p := by
  have e := intg_reflect 0 R (f := fun t => b.p (g+t))
    (b.pc.comp (continuous_const.add continuous_id))
  unfold half tail
  rw [Abacus.add, intg_translate _ _ b.cc]
  simp only [sub_eq_add_neg,e,intg_translate _ _ b.pc, neg_zero,add_zero]

end Book

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Price decrease. -/
structure Step (p q : Price n) (i : Fin n) (ℓ : ℝ) : Prop where
  mono : Monotone q
  pos : 0 ≤ ℓ
  at_i : p i = q i + ℓ
  elsewhere (j : Fin n) : j ≠ i → p j = q j

def prepay (m : Price n) (Y : Fin n → Quad E) (i : Fin n) (x : E) (p : Price n) :=
  ∑ j, if j < i then Y j x - m j * p j else 0

/-- Sliding data. The suffix pressures K are what remains of the best net
score when holding a prefix, beyond the net score of that prefix. -/
structure Game (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) where
  m : Price n    -- mass
  hm (i) : 0 ≤ m i

  -- horizontal books
  Y : Fin n → Quad E     -- total
  H : Fin n → E → Book
  parity (i x t) : (H i x).c t - (H i x).p t = Y i x - m i*t
  tails (i x) : Tendsto ((H i x).tail 0) atTop (𝓝 0)

  -- pressure
  W : E → Price n → ℝ
  B : ℝ
  high (x p) : (∀ i, B*‖x‖^2 ≤ p i) → W x p = 0
  low (x p) : (∀ i, p i ≤ -(B*‖x‖^2)) → W x p = ∑ i, (Y i x - m i * p i)
  hB : 0 ≤ B
  upper (x p) : W x p ≤ ∑ i, (H i x).c (p i)
  lower (i x p) : prepay m Y i x p + (H i x).c (p i) ≤ W x p
  step (x) {p q i ℓ} : Step p q i ℓ → W x q - W x p ∈ Icc 0 (ℓ*m i)

  K : Fin (n+1) → E → Price n → ℝ
  kc (j x) : Continuous (K j x)
  k0 : K 0 = W
  kend (x p) : K (Fin.last n) x p = 0
  knext (i : Fin n) (x p) : Monotone p →
    K i.castSucc x p ≤ (H i x).c (p i) + K i.succ x p
  kstep (j x) {p q : Price n} {i ℓ} : Step p q i ℓ →
    (if j ≤ i.castSucc then W x q - W x p else 0) ≤ K j x q - K j x p

  D : Quad E -- rent
  e : Quad E -- mixed term

  -- pins
  M : ℝ
  hM : 0 ≤ M
  c : Price n
  pin : Fin n → E → ℝ → ℝ → ℝ
  pin_cont (i : Fin n) {ℓ : ℝ} : 0 < ℓ → Continuous (fun z : E × ℝ => pin i z.1 z.2 ℓ)
  pin_mid (i x s t) {ℓ : ℝ} : 0 < ℓ → 2*pin i x s ℓ ≤ pin i x (s+t) ℓ + pin i x (s-t) ℓ
  P : E → Price n → Price n → Fin n → ℝ → ℝ   -- penalty
  penalty (x p q i ℓ) : P x p q i ℓ =
    M * max (max 0 (W x q - W x p - ℓ*(m i - c i)))
      (pin i x ((p i + q i)/2) ℓ + ℓ/2 * c i + prepay m Y i x p - W x p)

  -- vertical books and energy budgets
  y : Price n
  V : Fin n → Book
  vpar (i t) : (V i).c t - (V i).p t = y i + M * c i - m i*t
  budget : Fin n → ℝ → ℝ
  enough (i g) {R} : 0 ≤ R → (V i).half g R ≤ budget i g

  cert : Certificate W D e y (fun i => (V i).c) B P

variable {X : Type*} [TopologicalSpace X] {x : X → E} {p q : X → Price n}

@[fun_prop]
theorem continuous_prepay (m Y i) (hx : Continuous x) (hp : Continuous p) :
    Continuous (fun z => prepay m Y i (x z) (p z)) := by
  unfold prepay
  apply continuous_finsetSum
  intro j _
  split_ifs <;> fun_prop

namespace Game

variable (G : Game E n)

lemma penalty_cont (hx : Continuous x) (hp : Continuous p) (hq : Continuous q)
    (h : ∀ z, Monotone (p z)) (h' : ∀ z, Monotone (q z))
    (i : Fin n) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (fun z => G.P (x z) (p z) (q z) i ℓ) := by
  have cp := G.cert.cont hx hp h
  have cq := G.cert.cont hx hq h'
  have cb : Continuous (fun z => G.pin i (x z) ((p z i + q z i)/2) ℓ) :=
    (G.pin_cont i hℓ).comp (hx.prodMk (by fun_prop))
  simp only [G.penalty]
  fun_prop

/-! ### Continuity by isolation -/

def tail (x : E) (R : ℝ) := ∑ i, (G.H i x).tail 0 R

lemma tail_pos (x R) : 0 ≤ G.tail x R :=
  Finset.sum_nonneg fun _ _ => Book.tail_pos ..

lemma tail_mono (x) : Antitone (G.tail x) :=
  fun _ _ h => Finset.sum_le_sum fun _ _ => Book.tail_mono _ _ h

lemma tail_lim (x) : Tendsto (G.tail x) atTop (𝓝 0) := by
  simpa using! tendsto_finsetSum Finset.univ (fun i _ => G.tails i x)

/-- Upper error for the lower testing inequality at isolated prices. -/
lemma isolate (i x) (p : Price n) (R : ℝ)
    (hl : ∀ j < i, p j ≤ -R) (hh : ∀ j, i < j → R ≤ p j) :
    G.W x p - prepay G.m G.Y i x p ≤ (G.H i x).c (p i) + G.tail x R := by
  have e : (G.H i x).c (p i) = ∑ j, if j = i then (G.H j x).c (p j) else 0 := by simp
  refine (sub_le_sub (G.upper x p) le_rfl).trans ?_
  rw [e,prepay,tail,← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rcases lt_trichotomy j i with h|h|h
  · rw [ite_eq_left h, ite_eq_right h.ne, zero_add, ← G.parity, sub_sub_cancel, Book.tail,
      zero_add, zero_sub]
    exact le_add_of_nonneg_of_le (Book.cpos ..) ((G.H j x).pmono (hl j h))
  · subst j
    rw [ite_eq_right (lt_irrefl _), ite_eq_left rfl, sub_zero]
    exact le_add_of_nonneg_right (Book.tail_pos ..)
  · rw [ite_eq_right h.not_gt, ite_eq_right h.ne', sub_zero, zero_add, Book.tail, zero_add]
    exact le_add_of_le_of_nonneg ((G.H j x).cmono (hh j h)) (Book.ppos ..)

private lemma isolate_approx (i) (R) {t : X → ℝ} (hx : Continuous x) (ht : Continuous t) :
    ∃ f : X → ℝ, Continuous f ∧ ∀ z,
      f z ∈ Icc ((G.H i (x z)).c (t z)) ((G.H i (x z)).c (t z) + G.tail (x z) R) := by
  let p : X → Price n := fun z j =>
    if j < i then min (-R) (t z) else if i < j then max R (t z) else t z
  have hp : Continuous p := continuous_pi (fun j => by unfold p; split_ifs <;> fun_prop)
  have mp (z) : Monotone (p z) := by
    intro j k h
    unfold p; split_ifs <;> grind
  refine ⟨_, (G.cert.cont hx hp mp).sub (continuous_prepay G.m G.Y i hx hp), fun z => ?_⟩
  rw [← show p z i = t z by simp [p]]
  exact ⟨le_sub_iff_add_le'.mpr (G.lower _ _ _), G.isolate _ _ _ _
    (fun j h => by simp [p,h]) (fun j h => by simp [p,h,h.not_gt])⟩

private lemma cusc (i) {t : X → ℝ} (hx : Continuous x) (ht : Continuous t) :
    UpperSemicontinuous (fun z => (G.H i (x z)).c (t z)) := by
  intro z b hb
  obtain ⟨R,hR⟩ := ((G.tail_lim (x z)).eventually
    (gt_mem_nhds (sub_pos.mpr hb))).exists
  obtain ⟨f,hf,app⟩ := G.isolate_approx i R hx ht
  exact (hf.continuousAt.eventually
    (gt_mem_nhds ((app z).2.trans_lt (lt_sub_iff_add_lt'.mp hR)))).mono
      fun w h => (app w).1.trans_lt h

lemma put_eq (i x t) : (G.H i x).p t = (G.H i x).c t + (G.m i*t - G.Y i x) := by
  linarith [G.parity i x t]

private lemma tail_usc (R) (hx : Continuous x) :
    UpperSemicontinuous (fun z => G.tail (x z) R) := by
  simp only [tail,Book.tail,G.put_eq]
  apply upperSemicontinuous_sum
  intro i _
  exact (G.cusc _ hx continuous_const).add ((G.cusc _ hx continuous_const).add
    (continuous_const.sub ((G.Y i).cont hx)).upperSemicontinuous)

@[fun_prop]
lemma ccont (i) {t : X → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => (G.H i (x z)).c (t z)) := by
  rw [continuous_iff_continuousAt]
  intro z
  refine tendsto_order.2 ⟨fun a ha => ?_,fun _ h => G.cusc i hx ht z _ h⟩
  obtain ⟨R,hR⟩ := ((G.tail_lim (x z)).eventually
    (gt_mem_nhds (sub_pos.mpr ha))).exists
  obtain ⟨f,hf,app⟩ := G.isolate_approx i R hx ht
  have usc := (G.tail_usc R hx).add hf.neg.upperSemicontinuous
  have : G.tail (x z) R + -f z < -a := by linarith only [(app z).1,hR]
  exact (usc z _ this).mono fun w h => by linarith only [show G.tail (x w) R + -f w < -a from h,(app w).2]

@[fun_prop]
lemma pcont (i) {t : X → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => (G.H i (x z)).p (t z)) := by
  simp only [G.put_eq]; fun_prop

@[fun_prop]
lemma cont_tail {t : X → ℝ} (hx : Continuous x) (ht : Continuous t) :
    Continuous (fun z => G.tail (x z) (t z)) := by unfold tail Book.tail; fun_prop

lemma tendsto_tail {ι : Type*} {l : Filter ι} {w : ι → E} {x : E} {t : ι → ℝ}
    (hw : Tendsto w l (𝓝 x)) (ht : Tendsto t l atTop) :
    Tendsto (fun i => G.tail (w i) (t i)) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (G.tail_pos ..),
    fun b hb => ?_⟩
  obtain ⟨R,hR⟩ := ((G.tail_lim x).eventually (gt_mem_nhds hb)).exists
  have h := G.cont_tail continuous_id (continuous_const (y := R))
  filter_upwards [(h.continuousAt.tendsto.comp hw).eventually (gt_mem_nhds hR),
    ht.eventually (eventually_ge_atTop R)] with i hi hti
  exact (G.tail_mono _ hti).trans_lt hi

/-- Initial scale estimate, also allowing an equal price blur. -/
lemma tail_scale :
    ∃ f : E → ℝ, Continuous f ∧ ∀ x (t : ℝ), G.tail (t • x) (-(t^2)) ≤ t^2 * f x := by
  let v (x : E) := G.B * ‖x‖^2
  let z i x := prepay G.m G.Y i x (fun _ => v x)
  refine ⟨fun x => ∑ i, (2 * (G.m i * (v x + 1) - z i x) + G.m i - G.Y i x), ?_, ?_⟩
  · unfold z v; fun_prop
  intro x t
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Book.tail, zero_add, zero_sub, neg_neg, G.put_eq, Quad.scale]
  have s : v (t • x) = t^2 * v x := by
    unfold v; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have s' : z i (t • x) = t^2 * z i x := by
    simp only [z,prepay,Finset.mul_sum,Quad.scale,s]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have h := G.lower i (t • x) (fun _ => v (t • x))
  rw [G.high _ _ (fun _ => le_rfl)] at h
  change z i _ + (G.H i _).c (v _) ≤ 0 at h
  rw [s', s] at h
  have hv : 0 ≤ v x := mul_nonneg G.hB (sq_nonneg _)
  have hp := (G.H i (t • x)).pmono
    (show -(t^2) ≤ t^2 * v x from (neg_nonpos.mpr (sq_nonneg _)).trans (by positivity))
  rw [G.put_eq,G.put_eq] at hp
  linarith only [h,hp,(G.H i (t • x)).cmono (show -(t^2) ≤ t^2 by linarith only [sq_nonneg t])]
