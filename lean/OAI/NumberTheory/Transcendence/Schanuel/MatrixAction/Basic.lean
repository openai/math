module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Basic

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Filter ComplexGL
open scoped Topology

/-- Holomorphic disk of SL gates. -/
structure ComplexGL.HolomorphicDisk {X : Type} {Q : Type} [Fintype Q] [DecidableEq Q]
    (g : ℂ → X → ComplexGL Q) : Prop where
  continuousOn (x : X) (i j : Q) :
    ContinuousOn (fun z => (g z x).val i j) (Metric.closedBall 0 1)
  differentiableOn (x : X) (i j : Q) :
    DifferentiableOn ℂ (fun z => (g z x).val i j) (Metric.ball 0 1)
  det (z : ℂ) (hz : z ∈ Metric.closedBall 0 1) (x : X) :
    (g z x).val.det = 1

namespace MatrixAction

/-- Regularity test: single-entry unipotents with vanishing scalar parameter. -/
def Soft {X : Type} {Q : Type} [Fintype Q] [DecidableEq Q]
    (b : (X → ComplexGL Q) → ℝ) : Prop :=
  ∀ (r : X → ℂ) (i j : Q) (h : i ≠ j),
    Tendsto (fun c : ℂ => b (fun x => additive h (c * r x))) (𝓝 0) (𝓝 0)

/-- A partial isometric relation preserved by W and geodesic interpolation. -/
structure Link (D E : Type*) [MetricSpace D] [MetricSpace E]
    [Space D] [Space E] [WSpace D] [WSpace E] where
  Rel : D → E → Prop
  dist_eq : ∀ {a b : D} {c d : E}, Rel a c → Rel b d → dist a b = dist c d
  chord : ∀ {a b : D} {c d : E}, Rel a c → Rel b d →
    ∀ t, Rel (chord a b t) (chord c d t)
  center : ∀ {a : C(Circle,D)} {b : C(Circle,E)}, (∀ z, Rel (a z) (b z)) →
    Rel (wCenter a) (wCenter b)

abbrev Quart := Fin 2 × Fin 2

end MatrixAction

open scoped BigOperators

/-- Matched diagonal drift squared for wave (exponent has real part `d`). -/
def MatrixAction.driftSq (k : ℝ) {X Q : Type} [Fintype X] [Fintype Q] (d : X → Q → ℝ) : ℝ :=
  (2 / k ^ 2) * ((𝔼 x, 𝔼 q, (d x q)^2) - (𝔼 x, 𝔼 q, d x q)^2)

structure MatrixAction (A : StateSpace) (k C₀ : ℝ) where
  one_le_k : 1 ≤ k
  one_le_C : 1 ≤ C₀
  Room (X : Type) [Alphabet X]
    (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q] : Type 1
  [metricRoom : ∀ {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q],
    MetricSpace (Room X Q)]
  [catRoom : ∀ {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q],
    Space (Room X Q)]
  [wRoom : ∀ {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q],
    WSpace (Room X Q)]

  /-- Screen a classical state together with a quantum ghost at temperature t. -/
  screen {X : Type} [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (t : ℝ) : Room X Q
  dist_screen_sq {X : Type} [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (x y : A X) (t u : ℝ) :
    dist (screen Q x t) (screen Q y u) ^ 2 =
      dist x y ^ 2 + 2 * (t - u)^2 * width Q
  w_screen (X : Type) [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) :
    WMap (fun x : A X => screen Q x t)

  /-- Gate action. -/
  turn {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (g : X → ComplexGL Q) : Room X Q → Room X Q
  turn_one {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (a : Room X Q) : turn 1 a = a
  turn_mul {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (g h : X → ComplexGL Q) (a : Room X Q) :
    turn (g * h) a = turn g (turn h a)
  isometry_turn {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (g : X → ComplexGL Q) : Isometry (turn g)
  w_turn {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (g : X → ComplexGL Q) : WMap (turn g)

  /-- Distance moved when screening. -/
  bill {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (t : ℝ) (g : X → ComplexGL Q) : ℝ
  bill_eq {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (x : A X) (t : ℝ) (g : X → ComplexGL Q) :
    bill x t g = dist (turn g (screen Q x t)) (screen Q x t)
  bill_run {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (e : X ≃ Y) (x : A X) (t : ℝ) (g : Y → ComplexGL Q) :
    bill (run e x) t g = bill x t (g ∘ e)
  bill_wire {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]
      (e : Q ≃ R) (x : A X) (t : ℝ) (g : X → ComplexGL Q) :
    bill x t (fun a => wire e (g a)) = bill x t g

  bill_spectator {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (x : A X) (y : A Y) (t : ℝ) (g : X → ComplexGL Q) :
    bill (x ⊠ y) t (fun p => g p.1) = bill x t g
  bill_pack_sq {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]
      (x : A X) (y : A Y) (t : ℝ) (g : X → ComplexGL Q) (h : Y → ComplexGL R) :
    bill (x ⊠ y) t (fun p => (g p.1).kronecker (h p.2)) ^ 2 =
      bill x t g ^ 2 + bill y t h ^ 2
  bill_flipPair {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (n : ℕ) (x : A (X × Y)) (t : ℝ) (g : Y → ComplexGL Q) :
    bill (A.flipPair n x) t (fun p => g p.2) = bill x t (fun p => g p.2)
  bill_anchor_uni {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) {g : X → ComplexGL Q} (hg : ∀ a, Uni (g a)) :
    bill (A.anchor X t) t g = 0
  bill_anchor_wave_sq {X : Type} [Alphabet X] [Fintype X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) (d : X → Q → ℂ) :
    bill (A.anchor X t) t (fun a => wave (d a)) ^ 2 =
      MatrixAction.driftSq k (fun a q => (d a q).re)

  /-- Holomorphic act centering, assuming ordinary unipotent continuity at each value. -/
  diskCenter {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) {g : ℂ → X → ComplexGL Q} (hg : HolomorphicDisk g)
      (u : C(Circle, A X)) (hu : ∀ z, MatrixAction.Soft (Q := Q) (bill (u z) t)) :
    ∃ v : C(Circle, Room X Q), (∀ z : Circle, v z = turn (g z) (screen Q (u z) t)) ∧
      wCenter v = turn (g 0) (screen Q (wCenter u) t)
  /-- Continuity of gate action at any screening passing the same test. -/
  soft_tendsto {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (t : ℝ) (x : A X) (hx : MatrixAction.Soft (Q := Q) (bill x t))
      (g : X → ComplexGL Q) (hg : ∀ a, (g a).val.det = 1)
      (gg : ℕ → X → ComplexGL Q) (hgg : ∀ n a, (gg n a).val.det = 1)
      (h : ∀ a i j, Tendsto (fun n => (gg n a).val i j) atTop (𝓝 ((g a).val i j))) :
    Tendsto (fun n => turn (gg n) (screen Q x t)) atTop (𝓝 (turn g (screen Q x t)))

  /-- Add an extra ghost. -/
  pad {X : Type} [Alphabet X]
    {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (a : Room X Q) (t : ℝ) : Room X (Q × R)
  dist_pad_sq {X : Type} [Alphabet X] {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (a b : Room X Q) (t u : ℝ) :
    dist (pad R a t) (pad R b u) ^ 2 =
      dist a b ^ 2 + 2 * (t - u)^2 * width R
  w_pad (X : Type) [Alphabet X] (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (t : ℝ) :
    WMap (fun a : Room X Q => pad R a t)

  pad_turn {X : Type} [Alphabet X]
      {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (a : Room X Q) (t : ℝ) (g : X → ComplexGL Q) :
    pad R (turn g a) t = turn (fun x => (g x).kronecker 1) (pad R a t)
  pad_screen {X : Type} [Alphabet X]
      (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
      (x : A X) (t : ℝ) :
    pad R (screen Q x t) t = screen (Q × R) x t
  pad_bill_right {X : Type} [Alphabet X]
      (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]
      (x : A X) (u t : ℝ) (g : X → ComplexGL R) :
    dist (turn (fun a => (1 : ComplexGL Q).kronecker (g a)) (pad R (screen Q x u) t))
      (pad R (screen Q x u) t) = bill x t g

  /-- Two-temperature thermal bit estimate. -/
  thermal {X : Type} [Alphabet X]
      (x : A X) {u t : ℝ} (hu : |u| ≤ 2) (ht : |t| ≤ 2)
      {a : ℝ} (ha : 0 ≤ a)
      {p q : MatrixAction.Quart} {i j : Fin 2} (hp : p ≠ q) (hi : i ≠ j) :
    let b := pad (Fin 2) (screen MatrixAction.Quart x u) t
    let h : (p,i) ≠ (q,j) := fun e => hp (congrArg Prod.fst e)
    dist (turn (fun _ => additive h (Real.exp (-a * k))) b) b ≤ C₀ * Real.exp (-a / C₀)

  /-- Mask: when simultaneous translation into a cold classical mask is free,
  the quantum translation identifies isometrically (including chords and W centers)
  with classical translation at the quantum temperature. -/
  mask (X : Type) [Alphabet X]
      (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
      [AddCommGroup Q]
      {l t : ℝ} (h : l ≤ t) :
    ∃ L : MatrixAction.Link (Room X Q) (A (X × Q)),
    ∀ (x : A X) (f : X → Q),
      run (shear f).symm (x ⊠ A.anchor Q l) = x ⊠ A.anchor Q l →
      L.Rel
        (turn (fun a => perm (Equiv.addRight (f a))) (screen Q x t))
        (run (shear f).symm (x ⊠ A.anchor Q t))

namespace MatrixAction

attribute [instance] metricRoom catRoom wRoom

/-- Frequencies, doubled with signs on a bit. -/
def pairFreq {Q : Type} (w : Q → ℂ) : Q × Fin 2 → ℂ :=
  fun i => if i.2 = 0 then w i.1 else -w i.1

/-- Act by a query. -/
def ticket (k : ℝ) {X Q : Type} [Fintype Q] [DecidableEq Q]
    (w : Q → ℂ) (z : X → ℂ) : X → ComplexGL (Q × Fin 2) :=
  fun a => wave (fun i => k * pairFreq w i * z a)

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
  {R : Type} [Alphabet R] [Fintype R] [DecidableEq R]

/-- Displacement by a phase query. -/
def fee (x : A X) (t : ℝ) (w : Q → ℂ) (z : X → ℂ) : ℝ :=
  T.bill x t (ticket k w z)

/-- Gate displacement in any Room. -/
def cost (a : T.Room X Q) (g : X → ComplexGL Q) : ℝ := dist (T.turn g a) a

lemma isometry_screen (X Q : Type) [Alphabet X] [Alphabet Q] [Fintype Q] [DecidableEq Q] (t : ℝ) :
    Isometry (fun x : A X => T.screen Q x t) := by
  apply Isometry.of_dist_eq
  intro x y
  have h := T.dist_screen_sq Q x y t t
  rw [sub_self, show (2:ℝ) * 0^2 * width Q = 0 by simp, add_zero] at h
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h

@[simp] lemma dist_screen_same (x y : A X) (t : ℝ) :
    dist (T.screen Q x t) (T.screen Q y t) = dist x y :=
  (T.isometry_screen X Q t).dist_eq x y

lemma isometry_pad (X Q R : Type) [Alphabet X] [Alphabet Q] [Alphabet R]
    [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] (t : ℝ) :
    Isometry (fun a : T.Room X Q => T.pad R a t) := by
  apply Isometry.of_dist_eq
  intro a b
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [T.dist_pad_sq]

@[simp] lemma dist_turn (g : X → ComplexGL Q) (a b : T.Room X Q) :
    dist (T.turn g a) (T.turn g b) = dist a b :=
  (T.isometry_turn g).dist_eq ..

attribute [simp] turn_one

@[simp] lemma turn_inv_turn (g : X → ComplexGL Q) (a : T.Room X Q) :
    T.turn g⁻¹ (T.turn g a) = a := by simp [← turn_mul]

@[simp] lemma turn_turn_inv (g : X → ComplexGL Q) (a : T.Room X Q) :
    T.turn g (T.turn g⁻¹ a) = a := by simp [← turn_mul]

section Cost

variable (a b : T.Room X Q) (g h : X → ComplexGL Q)

lemma cost_nonneg : 0 ≤ T.cost a g := dist_nonneg

lemma cost_zero_iff : T.cost a g = 0 ↔ T.turn g a = a := dist_eq_zero

@[simp] lemma cost_one : T.cost a 1 = 0 := by simp [cost_zero_iff]

@[simp] lemma cost_inv : T.cost a g⁻¹ = T.cost a g := by
  unfold cost
  rw [← T.dist_turn g, turn_turn_inv, dist_comm]

lemma cost_mul : T.cost a (g * h) ≤ T.cost a g + T.cost a h := by
  unfold cost
  rw [turn_mul]
  exact (dist_triangle _ (T.turn g a) _).trans_eq (by rw [dist_turn, add_comm])

lemma cost_dist : T.cost a g ≤ T.cost b g + 2 * dist a b := by
  unfold cost
  exact (dist_triangle4 _ (T.turn g b) b _).trans_eq (by rw [dist_turn, dist_comm b a]; ring)

lemma cost_mul_zero_left (hg : T.cost a g = 0) : T.cost a (g * h) = T.cost a h := by
  unfold cost
  rw [turn_mul, ← T.dist_turn g (T.turn h a) a, (T.cost_zero_iff a g).mp hg]

lemma cost_mul_zero_right (hh : T.cost a h = 0) : T.cost a (g * h) = T.cost a g := by
  unfold cost
  rw [turn_mul, (T.cost_zero_iff a h).mp hh]

lemma cost_conj (hg : T.cost a g = 0) : T.cost a (g * h * g⁻¹) = T.cost a h := by
  rw [cost_mul_zero_right, cost_mul_zero_left _ _ _ _ hg]
  rw [cost_inv, hg]

lemma cost_turn : T.cost (T.turn g a) h = T.cost a (g⁻¹ * h * g) := by
  simp [cost, turn_mul, ← T.dist_turn g⁻¹ (T.turn h (T.turn g a))]

lemma cost_lipschitz : LipschitzWith 2 (fun a => T.cost a g) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, NNReal.coe_ofNat]
  have h₁ := T.cost_dist x y g
  have h₂ := T.cost_dist y x g
  rw [dist_comm] at h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma cost_chord (s : unitInterval) :
    T.cost (chord a b s) g ≤ (1-s) * T.cost a g + s * T.cost b g := by
  unfold cost
  rw [(T.isometry_turn g).map_chord]
  exact dist_chord_le ..

end Cost

lemma cost_pad_left (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (a : T.Room X Q) (t : ℝ) (g : X → ComplexGL Q) :
    T.cost (T.pad R a t) (fun z => (g z).kronecker 1) = T.cost a g := by
  rw [cost, ← pad_turn]
  exact (T.isometry_pad X Q R t).dist_eq ..

lemma cost_pad_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (u t : ℝ) (g : X → ComplexGL R) :
    T.cost (T.pad R (T.screen Q x u) t) (fun z => (1 : ComplexGL Q).kronecker (g z)) =
      T.bill x t g := T.pad_bill_right ..

section Bill

variable (x y : A X) (t : ℝ) (g h : X → ComplexGL Q)

@[simp] lemma cost_screen : T.cost (T.screen Q x t) g = T.bill x t g := (T.bill_eq ..).symm

lemma bill_nonneg : 0 ≤ T.bill x t g := by rw [bill_eq]; exact dist_nonneg

lemma bill_zero_iff : T.bill x t g = 0 ↔ T.turn g (T.screen Q x t) = T.screen Q x t := by
  rw [bill_eq, dist_eq_zero]

@[simp] lemma bill_one : T.bill x t (1 : X → ComplexGL Q) = 0 := by simp [bill_zero_iff]

@[simp] lemma bill_inv : T.bill x t g⁻¹ = T.bill x t g := by
  rw [← cost_screen, cost_inv, cost_screen]

lemma bill_mul : T.bill x t (g * h) ≤ T.bill x t g + T.bill x t h := by
  simpa only [cost_screen] using T.cost_mul (T.screen Q x t) g h

lemma bill_dist : T.bill x t g ≤ T.bill y t g + 2 * dist x y := by
  simpa only [cost_screen, dist_screen_same] using
    T.cost_dist (T.screen Q x t) (T.screen Q y t) g

lemma bill_conj (hg : T.bill x t g = 0) :
    T.bill x t (g * h * g⁻¹) = T.bill x t h := by
  simp only [← cost_screen] at *
  exact T.cost_conj _ _ _ hg

lemma bill_lipschitz : LipschitzWith 2 (fun x => T.bill x t g) := by
  simp only [← cost_screen]
  simpa only [Function.comp_def, mul_one] using (T.cost_lipschitz g).comp (T.isometry_screen X Q t).lipschitzWith

lemma bill_chord (s : unitInterval) :
    T.bill (chord x y s) t g ≤ (1-s) * T.bill x t g + s * T.bill y t g := by
  simp only [← cost_screen]
  have e : T.screen Q (chord x y s) t = chord (T.screen Q x t) (T.screen Q y t) s :=
    (T.isometry_screen X Q t).map_chord ..
  rw [e]; exact T.cost_chord ..

end Bill

lemma screen_chord₂ (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x y : A X) (t u : ℝ) (s : unitInterval) :
    T.screen Q (chord x y s) ((1-s)*t+s*u) =
      chord (T.screen Q x t) (T.screen Q y u) s := by
  have hs : 0 ≤ (s : ℝ) := s.2.1
  have hs' : 0 ≤ 1 - (s : ℝ) := sub_nonneg.mpr s.2.2
  apply eq_chord
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs dist_nonneg)).mp
    rw [dist_screen_sq, dist_chord_left, mul_pow (s : ℝ) (dist (T.screen Q x t) _),
      dist_screen_sq]
    ring
  · apply le_of_eq
    apply (sq_eq_sq₀ dist_nonneg (mul_nonneg hs' dist_nonneg)).mp
    rw [dist_screen_sq, dist_chord_right, mul_pow (1 - (s : ℝ)) (dist (T.screen Q x t) _),
      dist_screen_sq]
    ring

lemma bill_chord₂ (x y : A X) (t u : ℝ) (g : X → ComplexGL Q) (s : unitInterval) :
    T.bill (chord x y s) ((1-s)*t+s*u) g ≤
      (1-s)*T.bill x t g + s*T.bill y u g := by
  simp only [← cost_screen, screen_chord₂]
  exact T.cost_chord ..

lemma bill_spectator' (x : A X) (y : A Y) (t : ℝ) (g : Y → ComplexGL Q) :
    T.bill (x ⊠ y) t (fun p => g p.2) = T.bill y t g := by
  rw [← T.bill_spectator y x, ← run_swap x y, bill_run]
  rfl

lemma bill_const (x : A X) (y : A Y) (t : ℝ) (g : ComplexGL Q) :
    T.bill x t (fun _ => g) = T.bill y t (fun _ => g) :=
  (T.bill_spectator x y t (fun _ => g)).symm.trans
    (T.bill_spectator' x y t (fun _ => g))

lemma bill_const_uni (x : A X) (t : ℝ) {g : ComplexGL Q} (hg : Uni g) :
    T.bill x t (fun _ => g) = 0 := by
  rw [T.bill_const x (A.anchor X t)]
  exact T.bill_anchor_uni _ (fun _ => hg)

lemma turn_screen_const (x : A X) (t : ℝ) {g : ComplexGL Q} (hg : Uni g) :
    T.turn (fun _ => g) (T.screen Q x t) = T.screen Q x t :=
  (T.bill_zero_iff ..).mp (T.bill_const_uni x t hg)

lemma bill_const_conj (x : A X) (t : ℝ) (g : X → ComplexGL Q) {h : ComplexGL Q} (hh : Uni h) :
    T.bill x t (fun z => h * g z * h⁻¹) = T.bill x t g :=
  T.bill_conj x t (fun _ => h) g (T.bill_const_uni x t hh)

lemma bill_left (R : Type) [Alphabet R] [Fintype R] [DecidableEq R]
    (x : A X) (t : ℝ) (g : X → ComplexGL Q) :
    T.bill x t (fun z => (g z).kronecker (1 : ComplexGL R)) = T.bill x t g := by
  simpa only [pad_screen, cost_screen] using T.cost_pad_left R (T.screen Q x t) t g

lemma bill_right (Q : Type) [Alphabet Q] [Fintype Q] [DecidableEq Q]
    (x : A X) (t : ℝ) (g : X → ComplexGL R) :
    T.bill x t (fun z => (1 : ComplexGL Q).kronecker (g z)) = T.bill x t g := by
  simpa only [pad_screen, cost_screen] using T.cost_pad_right Q x t t g

section Ticket

variable (k : ℝ) (w w' : Q → ℂ) (z z' : X → ℂ)
omit [Alphabet X] [Alphabet Q]

@[simp] lemma ticket_zero : ticket k w (0 : X → ℂ) = 1 := by
  funext a
  simp [ticket, show (fun _ : Q × Fin 2 => (0:ℂ)) = 0 from rfl]

lemma ticket_add : ticket k w (z + z') = ticket k w z * ticket k w z' := by
  funext a
  unfold ticket
  rw [Pi.mul_apply, ← wave_add]
  congr 1; funext; simp [mul_add]

lemma ticket_neg : ticket k w (-z) = (ticket k w z)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← ticket_add, neg_add_cancel, ticket_zero]

lemma ticket_smul (c : ℂ) : ticket k w (c • z) = ticket k (c • w) z := by
  funext a
  unfold ticket
  congr 1; funext i
  by_cases h : i.2 = 0 <;> simp [pairFreq, h] <;> ring

lemma ticket_add_freq : ticket k (w + w') z = ticket k w z * ticket k w' z := by
  funext a
  unfold ticket
  rw [Pi.mul_apply, ← wave_add]
  congr 1; funext i
  by_cases h : i.2 = 0 <;> simp [pairFreq, h] <;> ring

lemma ticket_det (a : X) : (ticket k w z a).val.det = 1 := by
  simp [ticket, Matrix.det_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
    pairFreq, ← Complex.exp_add]

end Ticket

section Fee

variable (x x' : A X) (y : A Y) (t : ℝ) (w w' : Q → ℂ) (z z' : X → ℂ)

lemma fee_nonneg : 0 ≤ T.fee x t w z := T.bill_nonneg ..

@[simp] lemma fee_zero : T.fee x t w 0 = 0 := by simp [fee]

lemma fee_add : T.fee x t w (z + z') ≤ T.fee x t w z + T.fee x t w z' := by
  rw [fee, ticket_add]; exact T.bill_mul ..

@[simp] lemma fee_neg : T.fee x t w (-z) = T.fee x t w z := by rw [fee, ticket_neg, bill_inv, fee]

lemma fee_sub : T.fee x t w (z - z') ≤ T.fee x t w z + T.fee x t w z' := by
  simpa only [sub_eq_add_neg, fee_neg] using T.fee_add x t w z (-z')

lemma fee_add_freq : T.fee x t (w + w') z ≤ T.fee x t w z + T.fee x t w' z := by
  rw [fee, ticket_add_freq]; exact T.bill_mul ..

lemma fee_smul (c : ℂ) : T.fee x t w (c • z) = T.fee x t (c • w) z := by
  rw [fee, ticket_smul, fee]

lemma fee_dist : T.fee x t w z ≤ T.fee x' t w z + 2 * dist x x' := T.bill_dist ..

lemma fee_lipschitz : LipschitzWith 2 (fun x : A X => T.fee x t w z) := T.bill_lipschitz t _

lemma fee_chord (s : unitInterval) :
    T.fee (chord x x' s) t w z ≤ (1-s) * T.fee x t w z + s * T.fee x' t w z :=
  T.bill_chord ..

lemma fee_chord₂ (u : ℝ) (s : unitInterval) :
    T.fee (chord x x' s) ((1-s)*t+s*u) w z ≤ (1-s) * T.fee x t w z + s * T.fee x' u w z :=
  T.bill_chord₂ ..

lemma fee_spectator :
    T.fee (x ⊠ y) t w (fun p => z p.1) = T.fee x t w z :=
  T.bill_spectator x y t (ticket k w z)

end Fee

lemma fee_spectator' (x : A X) (y : A Y) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (x ⊠ y) t w (fun p => z p.2) = T.fee y t w z :=
  T.bill_spectator' x y t (ticket k w z)

lemma fee_run (e : X ≃ Y) (x : A X) (t : ℝ) (w : Q → ℂ) (z : Y → ℂ) :
    T.fee (run e x) t w z = T.fee x t w (z ∘ e) :=
  T.bill_run e x t (ticket k w z)

lemma bill_mask [AddCommGroup Q] (x : A X) (f : X → Q) {l t : ℝ} (h : l ≤ t)
    (hf : run (shear f).symm (x ⊠ A.anchor Q l) = x ⊠ A.anchor Q l) :
    T.bill x t (fun a => perm (Equiv.addRight (f a))) =
      dist (run (shear f).symm (x ⊠ A.anchor Q t)) (x ⊠ A.anchor Q t) := by
  obtain ⟨L, hL⟩ := T.mask X Q h
  rw [bill_eq]
  apply L.dist_eq (hL x f hf)
  have e₀ : (shear (0 : X → Q)).symm = (idG : (X × Q) ⇝ (X × Q)) := by
    apply Equiv.ext; intro p; change _ = p; simp
  have e₁ : (fun a => perm (Equiv.addRight ((0 : X → Q) a))) = 1 := by
    have e : Equiv.addRight (0 : Q) = 1 := by ext; simp
    funext a; simp [e]
  have ee (a : A (X × Q)) : run (shear (0 : X → Q)).symm a = a := by
    rw [e₀]; exact run_id a
  have H := hL x 0 (ee _)
  rw [ee, e₁, turn_one] at H
  exact H

section W

open Metric

lemma bill_holo (t : ℝ) {g : ℂ → X → ComplexGL Q} (hg : HolomorphicDisk g)
    (u : C(Circle, A X)) (hu : ∀ z, Soft (Q := Q) (T.bill (u z) t)) :
    Continuous (fun z : Circle => T.bill (u z) t (g z)) ∧
    T.bill (wCenter u) t (g 0) ≤ ∫ z : Circle, T.bill (u z) t (g z) ∂circleMeasure := by
  obtain ⟨v, hv, hv₀⟩ := T.diskCenter t hg u hu
  have m := T.w_screen X Q t
  let w : C(Circle, T.Room X Q) := ⟨_, m.continuous.comp u.continuous⟩
  simp only [bill_eq, ← hv, ← hv₀]
  rw [m.map u w (fun _ => rfl)]
  exact ⟨v.continuous.dist w.continuous, dist_wCenter_le v w⟩

lemma bill_center (t : ℝ) (g : X → ComplexGL Q) (u : C(Circle, A X)) :
    T.bill (wCenter u) t g ≤ ∫ z : Circle, T.bill (u z) t g ∂circleMeasure := by
  have m := T.w_screen X Q t
  let w : C(Circle, T.Room X Q) := ⟨_, m.continuous.comp u.continuous⟩
  have a := T.w_turn g
  let v : C(Circle, T.Room X Q) := ⟨_, a.continuous.comp w.continuous⟩
  simp only [bill_eq]
  rw [m.map u w (fun _ => rfl), a.map w v (fun _ => rfl)]
  exact dist_wCenter_le v w

variable {D : Type*} [TopologicalSpace D] [FirstCountableTopology D] {s : Set D}

lemma turn_continuousOn (x : A X) (t : ℝ) (hx : Soft (Q := Q) (T.bill x t))
    (g : D → X → ComplexGL Q)
    (hc : ∀ a i j, ContinuousOn (fun z => (g z a).val i j) s)
    (hd : ∀ z ∈ s, ∀ a, (g z a).val.det = 1) :
    ContinuousOn (fun z => T.turn (g z) (T.screen Q x t)) s := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u z hz
  exact T.soft_tendsto t x hx (g z) (hd z z.2) (fun n => g (u n)) (fun n => hd _ (u n).2)
    (fun a i j => (hc a i j).domRestrict.continuousAt.tendsto.comp hz)

lemma bill_continuousOn (x : A X) (t : ℝ) (hx : Soft (Q := Q) (T.bill x t))
    (g : D → X → ComplexGL Q)
    (hc : ∀ a i j, ContinuousOn (fun z => (g z a).val i j) s)
    (hd : ∀ z ∈ s, ∀ a, (g z a).val.det = 1) :
    ContinuousOn (fun z => T.bill x t (g z)) s := by
  simp only [bill_eq]
  rw [continuousOn_iff_continuous_domRestrict]
  exact (T.turn_continuousOn x t hx g hc hd).domRestrict.dist continuous_const

lemma fee_continuousOn (x : A X) (t : ℝ) (w : Q → ℂ)
    (hx : Soft (Q := Q × Fin 2) (T.bill x t)) {f : D → X → ℂ}
    (hf : ∀ a, ContinuousOn (fun z => f z a) s) :
    ContinuousOn (fun z => T.fee x t w (f z)) s := by
  unfold fee
  refine T.bill_continuousOn x t hx (fun z => ticket k w (f z)) ?_
    (fun _ _ a => ticket_det ..)
  intro a i j
  by_cases h : i = j
  · subst j; simp only [ticket, wave_val, Matrix.diagonal_apply_eq]
    exact (continuousOn_const.mul (hf a)).cexp
  · simp only [ticket, wave_val, Matrix.diagonal_apply_ne _ h]
    exact continuousOn_const

lemma fee_holo (t : ℝ) (w : Q → ℂ) (u : C(Circle, A X))
    (hu : ∀ z, Soft (Q := Q × Fin 2) (T.bill (u z) t))
    (f : ℂ → X → ℂ)
    (hc : ∀ a, ContinuousOn (fun z => f z a) (closedBall 0 1))
    (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball 0 1)) :
    Continuous (fun z : Circle => T.fee (u z) t w (f z)) ∧
    T.fee (wCenter u) t w (f 0) ≤ ∫ z : Circle, T.fee (u z) t w (f z) ∂circleMeasure := by
  refine T.bill_holo t (g := fun z => ticket k w (f z)) ?_ u hu
  exact {
    continuousOn a i j := by
      by_cases h : i = j
      · subst j; simp only [ticket, wave_val, Matrix.diagonal_apply_eq]
        exact (continuousOn_const.mul (hc a)).cexp
      · simp only [ticket, wave_val, Matrix.diagonal_apply_ne _ h]
        exact continuousOn_const
    differentiableOn a i j := by
      by_cases h : i = j
      · subst j; simp only [ticket, wave_val, Matrix.diagonal_apply_eq]
        exact ((differentiableOn_const _).mul (hd a)).cexp
      · simp only [ticket, wave_val, Matrix.diagonal_apply_ne _ h]
        exact differentiableOn_const _
    det _ _ _ := ticket_det .. }

end W

end MatrixAction

end OAI.NumberTheory.Transcendence.Schanuel
