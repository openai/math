module

public import OAI.NumberTheory.Transcendence.MumfordTate.L.Compile
public import OAI.NumberTheory.Transcendence.Tensor.Sensor.Often
import OAI.NumberTheory.Transcendence.MatrixApprox.Basic
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# The mounted arithmetic experiment, and its game

Use slot witnesses at a fixed level and block. The experiment consists
of a block-diagonal gate, indexed by top-label occurrences and key
choices, with one cell (a single slot gate) per slot. Each cell can be
stacked in some multiplicity. We use the following timings:

* `start`: slots at a common jet length, with possible multiplicities.
* `finish`: jet lengths stretched according to the multiplicities
  (stacking now trivial).

At every place the experiment can take inputs: the de Rham parameters
(per occurrence and slot, vector in the top variables), and arbitrary
instruction coefficients (per slot and key). May also conjugate the tape
per slot.

We prove the basic game rules:

* **opening** at start: non-loss from resolving samples;
* **terminal**: approximate loss from thin samples;
* **bridge**, from start to finish: single-cell recovery criteria for
  pulling back loss to approximate loss.

Finally we allow the de Rham parameters to come from a tube with
possibly some free columns. Loss over the tube transfers arithmetically
using positive-density local criteria, with a hypothesis on the
height needed to run individual cells.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Compiler Slots MatrixApprox Filter
open Real (exp)
open Fintype (card)
open Matrix

structure Engine (T F S : Type)
    [Fintype T] [Fintype F] [Fintype S] [DecidableEq S]
    (c : Costs) (k m : ℕ) where
  N : ℕ
  slots : card S ≤ c.B
  kp : 0 < k
  mp : 0 < m
  game : (c.scale k m N).Arena
  rules : Multi (c.scale k m N) T F S game

structure Timing (S : Type) where
  len : S → ℕ
  copies : S → ℕ

namespace Timing

variable {S : Type}

def start (m : ℕ) (d : S → ℕ) : Timing S := ⟨fun _ => m, d⟩

def finish (m : ℕ) (d : S → ℕ) : Timing S := ⟨fun s => d s * m, fun _ => 1⟩

abbrev Sector (τ : Timing S) (F : Type) (n : ℕ) (s : S) :=
  Fin (τ.copies s) × Fin (τ.len s) × Bott F n

lemma card_start (m : ℕ) (d : S → ℕ) (F : Type) [Fintype F] [DecidableEq F]
    (n : ℕ) [NeZero n] (s : S) :
    card ((start m d).Sector F n s) = card (Fin (d s * m) × Bott F n) := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  rfl

end Timing

open Timing (start finish)

section

variable {T F S : Type} [Fintype T] [Fintype F] [Fintype S]
  [DecidableEq S] [DecidableEq F]
  {c : Costs} {n : ℕ} [NeZero n]
  {k m : ℕ} (e : Engine T F S c k m) {I : Type}
  {M t t' r X : ℝ} {d : S → ℕ} {τ : Timing S}

namespace Engine

abbrev scale := c.scale k m e.N

def fee := e.scale.fee (card T) (card F) (card S)

def budget (t : ℝ) := (1+t) * e.fee

structure Valid (n : ℕ) [NeZero n] (τ : Timing S) (M : ℝ) : Prop where
  ge (s : S) : m ≤ τ.len s
  limit (s : S) : (τ.len s:ℝ) ≤ M*m
  idle : ∏ s, card (τ.Sector F n s) = e.N

variable {e}

lemma Valid.finish (h : e.Valid n (start m d) 1)
    (hd : ∀ s, 0 < d s) (hd' : ∀ s, d s ≤ M) : e.Valid n (finish m d) M := by
  refine ⟨fun s => Nat.le_mul_of_pos_left _ (hd s), fun s => ?_, ?_⟩
  · change ((d s * m:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (hd' s) (Nat.cast_nonneg _)
  · rw [← h.idle]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [Timing.card_start, Fintype.card_prod, Fintype.card_fin]
    exact one_mul _

lemma Valid.cap (h : e.Valid n τ M) [Fintype I]
    (count : card I ≤ k ^ (card T * card S)) :
    (card ((S → Slot.Key c.B) × I):ℝ) * ∏ s, (card (τ.Sector F n s):ℝ) ≤
      e.scale.cap (card T) (card S) :=
  c.cap_multi m e.slots I count _ h.idle

lemma Valid.prec (h : e.Valid n τ M) (hX : 1 ≤ X) (s : S) :
    e.scale.prec (c.v X m) (c.price X m) ≤ c.K X * τ.len s :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ((c.prec_le hX k m e.N).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h.ge s))
      (zero_le_one.trans (hX.trans (c.K_ge hX)))))

lemma Valid.bound (h : e.Valid n τ M) (hM : M ≤ X) (s : S) :
    c.H * τ.len s ≤ c.v X m :=
  mul_le_mul_of_nonneg_left ((h.limit s).trans
    (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))) c.H_nonneg

omit [DecidableEq F] in
lemma fee_nonneg (e : Engine T F S c k m) : 0 ≤ e.fee := c.fee_nonneg ..

end Engine

variable [DecidableEq T] {C : Core T F} {ρ : GQ →* GL T ZHat}
  {p : Kit C c} {b : Block C ρ n} {q : ℕ}
  {K K' : Type}

abbrev Paint (c : Costs) (S K : Type) := S → Slot.Key c.B → ℕ → K

local notation "here" => algebraMap qbar ℂ

namespace Kit

variable (p)

include p in
lemma engines [PackingPrinciple] [Nonempty T] [Nonempty S]
    (n : ℕ) [NeZero n]
    (hs : card S ≤ c.B) (hk : c.A ≤ k) (hd : ∀ s, 0 < d s) :
    ∀ᶠ m in atTop, ∃ e : Engine T F S c k m, e.Valid n (start m d) 1 := by
  filter_upwards [c.eventually_valid Fintype.card_pos p.complexity.dim
      Fintype.card_pos hs hk, eventually_gt_atTop 0,
    c.idle_prod hs (fun s => d s * card (Bott F n))] with m valid hm hi
  have valid' := valid _ (Finset.prod_pos fun s _ =>
    Nat.mul_pos (Nat.mul_pos (hd s) Fintype.card_pos) hm) hi
  obtain ⟨g,rules⟩ := PackingPrinciple.multi _ T F S valid'
  refine ⟨⟨_, hs, c.k_pos hk, hm, g, rules⟩, fun _ => le_rfl, fun _ => (one_mul _).ge, ?_⟩
  refine Finset.prod_congr rfl fun s _ => ?_
  rw [Timing.card_start, Fintype.card_prod, Fintype.card_fin, mul_right_comm]

section

variable (b) (q k : ℕ)
variable [CommRing K] [CommRing K']

def reel (φ : qbar →+* K) (g : GQ) : Tape K :=
  p.tape.map (φ.comp g.toRingHom)

/-- A cell: a single slot gate (with possibly conjugated tape). -/
def cell (m : ℕ) (φ : qbar →+* K) (g : GQ)
    (u : T → ZMod n) (z : T → K) (a : ℕ → K) :=
  b.gate φ u q z p.sc a k (p.reel φ g) m

lemma cell_galois (m : ℕ) (φ : qbar →+* K) (g : GQ)
    (u : T → ZMod n) (z : T → K) (a : ℕ → K) (g' : GQ) :
    p.cell b q k m (φ.comp g'.toRingHom) g u z a =
      p.cell b q k m φ (g'*g) (labAct ρ g' u) z a := by
  unfold cell
  rw [b.gate_galois]
  rfl

lemma map_cell (m : ℕ) (φ : qbar →+* K) (g : GQ)
    (u : T → ZMod n) (z : T → K) (a : ℕ → K) (f : K →+* K') :
    (p.cell b q k m φ g u z a).map f =
      p.cell b q k m (f.comp φ) g u (f ∘ z) (f ∘ a) := by
  unfold cell reel
  rw [b.map_gate]
  rfl

lemma cell_arch (m : ℕ) (g : GQ) (u : T → ZMod n) (z : T → ℂ) (a : ℕ → ℂ) :
    p.cell b q k m here g u z a =
      (b.charts u).raw q z p.sc a k (p.tape.map ((here).comp g.toRingHom)) m :=
  b.gate_arch ..

variable (τ : Timing S)
    (φ : qbar →+* K) (σ : S → GQ)
    (u : I → S → T → ZMod n) (z : I → S → T → K) (a : Paint c S K)

/-- Mount-ready slot family. -/
def ensemble (x : (S → Slot.Key c.B) × I) (s : S) :=
  stack (fun _ : Fin (τ.copies s) =>
    p.cell b q k (τ.len s) φ (σ s) (u x.2 s) (z x.2 s) (a s (x.1 s)))

/-- The complete mounted experiment. -/
def trial [DecidableEq I] :=
  mount (p.ensemble b q k τ φ σ u z a)

variable [DecidableEq I]

omit [DecidableEq S] in
lemma map_trial (f : K →+* K') :
    (p.trial b q k τ φ σ u z a).map f =
      p.trial b q k τ (f.comp φ) σ u (fun i s => f ∘ z i s) (fun s j => f ∘ a s j) := by
  unfold trial ensemble
  simp only [map_mount, map_stack _ (map_zero f), map_cell]

omit [DecidableEq S] in
lemma trial_galois (g : GQ) :
    p.trial b q k τ (φ.comp g.toRingHom) σ u z a =
      p.trial b q k τ φ (fun s => g * σ s) (fun i s => labAct ρ g (u i s)) z a := by
  unfold trial ensemble
  simp only [cell_galois]

end

/-- Ordinary slot materials at load X and length m, with
radius parameter D. -/
structure Stock (b : Block C ρ n) (q k : ℕ) (X D : ℝ) (m : ℕ) : Prop where
  load : 1 ≤ X
  pos : 0 < D
  control : ControlledSamples C.P c.B k D m
  ordinary : Slot.Ordinary c.B c.H (c.K X) (c.rho X) q k p.sc p.tape D m b.charts
  works : ∃ α J, Slot.Cheap c.B c.H (c.K X) (c.rho X) J ∧
    ∀ u, Slot.Works false c.B (c.A^2) (c.K X) (c.rho X) q k p.sc p.tape α D m J (b.charts u)

lemma stocks (b : Block C ρ n) (q : ℕ) (hk : 0 < k) (hX : 1 ≤ X) :
    ∀ᶠ D in atTop, ∀ᶠ m in atTop, p.Stock b q k X D m := by
  filter_upwards [(p.atRate q hk hX).ordinary _ b.valid b.label, eventually_gt_atTop 0,
    eventually_controlledSamples C.P (Nat.cast_nonneg c.B) (Nat.cast_pos.mpr hk)]
    with D ready hD ctrl
  filter_upwards [ready, ctrl] with m h ctrl
  exact ⟨hX, hD, ctrl, h.2, h.1⟩

variable {p} {D : ℝ}

lemma Stock.radius (h : p.Stock b q k X D m) : 1 ≤ exp (m/D) :=
  Real.one_le_exp (div_nonneg (Nat.cast_nonneg _) h.pos.le)

lemma Stock.small (h : p.Stock b q k X D m)
    (g : GQ) (u : T → ZMod n)
    {z : T → ℂ} (hz : ‖z‖ ≤ exp (m/D))
    {a : ℕ → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1) :
    MatSmall (c.H * m) (p.cell b q k m here g u z a) := by
  rw [cell_arch]
  exact h.ordinary.small _ u (fun j => (ha j).trans h.radius) hz

lemma Stock.bridge (h : p.Stock b q k X D m)
    (g : GQ) {u u' : T → ZMod n}
    {z z' : T → ℂ} (hz : ‖z‖ ≤ exp (m/D)) (hz' : ‖z'‖ ≤ exp (m/D))
    {a : ℕ → ℂ} (ha : ∀ j, ‖a j‖ ≤ 1)
    (drift : Slot.Drift C q (Slot.driftBound c.H (c.K X) (c.rho X) q) u u' z z') :
    CloseFrom (c.rho X * m * Slot.vol T F (Bott F n) c.B k) (-(c.K X * m))
      (p.cell b q k m here g u z a) (p.cell b q k m here g u' z' a) := by
  rw [cell_arch, cell_arch]
  obtain ⟨_,_,near⟩ := h.ordinary.bridge ((here).comp g.toRingHom)
    (fun j => (ha j).trans h.radius) hz hz' drift
  exact closeFrom_warped near

end Kit

namespace Engine

variable [Fintype I] [DecidableEq I] {D : ℝ} {u : I → S → T → ZMod n}

/-- The opening: if the samples resolve, there are instruction
parameters giving non-loss at time zero. -/
lemma opening (valid : e.Valid n (start m d) 1)
    (count : card I ≤ k ^ (card T * card S)) (h : p.Stock b q k X D m)
    {l : I → S → T → ℚ}
    (lifts : ∀ i s j, IsLift c.B q (QZ.ofZMod n (u i s j)) (l i s j))
    {z : I → S → T → ℂ} (hz : ∀ i s, ‖z i s‖ ≤ exp (m/D))
    (res : Samples.Resolves (k-1) m
      (fun i x => samplePt C.P (l i x.2) (z i x.2) x.1 : I → T × S → ℂ)) :
    ∃ a, ¬e.game.lost 0 e.fee (p.trial b q k (start m d) here 1 u z a) := by
  obtain ⟨α, _, _, works⟩ := h.works
  refine ⟨fun _ => α, ?_⟩
  choose key ready using fun i s => p.ready e.kp h.load e.N
    ((works (u i s)).good (b.lifts (lifts i s)) (hz i s))
  let Z := (start m d).Sector F n
  let W i s := samplePt C.P (l i s) (z i s)
  let mark (x : (S → Slot.Key c.B) × I) s :=
    Costs.picked m (key x.2 s) (fun _ => W x.2 s) (x.1 s)
  unfold Kit.trial
  refine e.rules.good (e:=p.chart e.kp m e.N)
    (pick:=fun x s (y : Z s) => mark x s y.2)
    (p.fits e.kp m _) (valid.cap count) ?_ ?_
  · intro x s
    refine Scale.Ready.stack (pick:=fun _ => mark x s) (fun _ => ?_)
    rw [Kit.cell_arch]
    exact ready x.2 s (x.1 s)
  · let f (j : ((s : S) → Z s) × I) :=
      (((fun s => key j.2 s (j.1 s).2.2), j.2), j.1)
    refine ⟨_, _, inferInstance, inferInstance, f,
      (fun _ i x => W i x.2 x.1), ?_, ?_, fun _ _ _ => ⟨rfl,rfl⟩, fun _ => res, ?_⟩
    · rw [Fintype.card_pi]
      exact valid.idle.ge
    · exact fun _ _ eq => congrArg (fun j => (j.2,j.1.2)) eq
    · rintro _ i ⟨j,s⟩
      exact (norm_le_pi_norm (W i s) j).trans
        (h.control _ (fun t => (lifts i s t).bound) _ (hz i s))

section

variable {A V W U : Type} [Fintype A] [Fintype V] [Fintype W] [Fintype U]
  [NormedField K] [CharZero K]

/-- Loss to within transfer price, at time `t'`, rank budget
for (earlier) time `t`. -/
abbrev Stumbles (t t' X : ℝ) (G : Matrix (V × W) (A × U) K) : Prop :=
  Falters e.game t' (e.budget t) (c.price X m) G

omit [DecidableEq T] [DecidableEq F] in
lemma stumbles_terminal (step : Costs.Step M t t' r X)
    {G : Matrix (V × W) (A × U) K}
    (h : Falters e.game 1 (4 * e.fee) (c.price X m) G) :
    e.Stumbles t t' X G := by
  obtain ⟨G', loss, small⟩ := h
  refine ⟨G', loss.mono step.one (mul_le_mul_of_nonneg_right ?_ e.fee_nonneg), small⟩
  linarith only [step.le, step.one]

end

/-- Terminal move, for any conjugation pattern for the tape,
when samples admit thin approximants. -/
lemma terminal (step : Costs.Step M t t' r X)
    (valid : e.Valid n τ M)
    (count : card I ≤ k ^ (card T * card S))
    (hk : c.threshold X ≤ k) (hs : ∀ s, p.Stock b q k X D (τ.len s))
    {l : I → S → T → ℚ}
    (lifts : ∀ i s j, IsLift c.B q (QZ.ofZMod n (u i s j)) (l i s j))
    {z : I → S → T → ℂ} (hz : ∀ i s, ‖z i s‖ ≤ exp (τ.len s / D))
    {W : I → T × S → ℂ}
    (close : ∀ i s, ‖samplePt C.P (l i s) (z i s) - (fun j => W i (j,s))‖ ≤
      exp (-(τ.len s : ℝ)/c.B))
    (thin : Samples.Thin c.a k W)
    (σ : S → GQ)
    {a : Paint c S ℂ} (ha : ∀ s i j, ‖a s i j‖ ≤ 1) :
    e.Stumbles t t' X (p.trial b q k τ here σ u z a) := by
  choose α J cheap works using fun s => (hs s).works
  unfold Kit.trial
  refine e.stumbles_terminal step (e.rules.terminal
    (K:=fun s => p.collect (J s) (a s)) (w:=fun x s _ j => W x.2 (j,s))
    (c.v_nonneg step.ge m) (c.price_nonneg step.ge m) (p.fits e.kp m _) (valid.cap count)
    (fun s => p.stacked_input e.kp m _ _ _ _)
    (fun s => p.cheap hk m _ (cheap s) (a s)) ?_ ?_ ?_)
  · rintro ⟨v,i⟩ s
    refine Scale.Ends.stack (w:=fun _ _ j => W i (j,s)) (fun _ => ?_)
    rw [Kit.cell_arch]
    have te := (works s (u i s)).terminal ((here).comp (σ s).toRingHom)
      (fun j => (ha s (v s) j).trans (hs s).radius) (b.lifts (lifts i s)) (hz i s)
      (W':=fun _ j => W i (j,s)) (fun _ => close i s) (fun _ _ => rfl)
    exact (p.ends step.ge m _ (a s) (v s) te).mono (valid.prec step.ge s)
  · exact fun x s => MatSmall.stack (fun _ =>
      ((hs s).small _ _ (hz x.2 s) (ha s (x.1 s))).mono (valid.bound step.M_le s))
  · exact thin.comp (fun j : ((S → Slot.Key c.B) × I) × ((s : S) → τ.Sector F n s) => j.1.2)

variable [NormedField K] [CharZero K]
  {φ : qbar →+* K} {σ σ' : S → GQ} {u' : I → S → T → ZMod n}
  {z z' : I → S → T → K} {a a' : Paint c S K}

local notation "old" => p.cell b q k m φ

/-- A bridge. Recovery is required slot-by-slot (including multiplicity
in the rank budget) and key-by-key. -/
lemma bridge (step : Costs.Step 1 t t' r X)
    (valid : e.Valid n (start m d) 1)
    (count : card I ≤ k ^ (card T * card S))
    (loss : e.game.lost t' (e.budget t') (p.trial b q k τ φ σ' u' z' a'))
    (small : ∀ i s ω, MatSmall (c.H * m)
      (old (σ s) (u i s) (z i s) (a s ω)))
    (recover : ∀ i s ω, CloseFrom
      (c.rho X * ((d s * m : ℕ):ℝ) * Slot.vol T F (Bott F n) c.B k) (-(c.K X * m)+1)
      (stack fun _ : Fin (d s) => old (σ s) (u i s) (z i s) (a s ω))
      (stack fun _ : Fin (τ.copies s) =>
        p.cell b q k (τ.len s) φ (σ' s) (u' i s) (z' i s) (a' s ω))) :
    e.Stumbles t t' X (p.trial b q k (start m d) φ σ u z a) := by
  unfold Stumbles Kit.trial
  unfold Kit.trial at loss
  refine e.rules.bridge (z:=fun s => card ((start m d).Sector F n s))
    (c.v_nonneg step.ge m) (c.price_nonneg step.ge m)
    (div_nonneg zero_le_one step.pos) (fun _ => Nat.cast_nonneg _)
    (valid.cap count) (fun _ => p.stacked_input e.kp m _ _ _ _)
    (fun x s => MatSmall.stack fun _ =>
      (small x.2 s (x.1 s)).mono (valid.bound step.M_le s))
    (fun x s => (recover x.2 s (x.1 s)).mono ?_ ?_)
    (step.rank e.fee_nonneg) loss
  · rw [Timing.card_start]
    exact c.rank_share p.complexity.dim _ step.ge k m e.N _
  · linarith only [c.prec_le step.ge k m e.N,
      show (1:ℝ) ≤ m from Nat.one_le_cast.mpr e.mp]

end Engine

end

/-! ## Tubes and Transfer -/

open Arith Emb

/-- Algebraic tube with some free columns. -/
structure Tube (B J : Type) where
  coeff : Matrix B J qbar
  free : J → Bool

variable {B J K K' : Type}

namespace Tube

def solid (Λ : Matrix B J qbar) : Tube B J := ⟨Λ, fun _ => false⟩

variable [CommRing K] [CommRing K']
  (L : Tube B J) (φ : qbar →+* K) (Y : Matrix B J K)

def fill : Matrix B J K :=
  of fun i j => if L.free j then Y i j else φ (L.coeff i j)

lemma solid_fill (Λ : Matrix B J qbar) : (solid Λ).fill φ Y = Λ.map φ := rfl

lemma map_fill (f : K →+* K') :
    (L.fill φ Y).map f = L.fill (f.comp φ) (Y.map f) := by
  ext; simp [fill, apply_ite f]

lemma fill_galois (g : GQ) (h : L.coeff.map g = L.coeff) :
    L.fill (φ.comp g.toRingHom) Y = L.fill φ Y := by
  ext i j
  simp [fill, show g _ = _ from congrFun (congrFun h i) j]

end Tube

lemma small_mount [NormedField K] {I S : Type} [DecidableEq I] [Fintype S]
    {A V W U : S → Type} {G : I → ∀ s, Matrix (V s × W s) (A s × U s) K}
    {H : S → ℝ} (h : ∀ i s, MatSmall (H s) (G i s)) :
    MatSmall (∑ s, H s) (mount G) := by
  intro i j
  rw [mount_apply]
  split
  · rw [Real.exp_sum, norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => h _ _ _ _)
  · rw [norm_zero]; exact Real.exp_nonneg _

variable {T F S I : Type} [Fintype J]

/-- Project a family in a column space into the de Rham slots. -/
def dr [CommRing K] (π : T × S → B) (Y : Matrix B J K) (x : I → J → K) :
    I → S → T → K :=
  fun i s j => (Y *ᵥ x i) (π (j,s))

lemma map_dr [CommRing K] [CommRing K']
    (π : T × S → B) (Y : Matrix B J K) (x : I → J → K) (f : K →+* K') :
    (fun i s => f ∘ dr π Y x i s) = dr π (Y.map f) (fun i => f ∘ x i) := by
  funext i s j
  exact f.map_mulVec ..

variable [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {ρ : GQ →* GL T ZHat}
  {n : ℕ} [NeZero n] {c : Costs}

namespace Kit

variable (p : Kit C c) (b : Block C ρ n) (q k m : ℕ)

/-- Height criterion for arithmetic transfer, over a tube. -/
def Light (L : Tube B J) : Prop :=
  ∃ H : Emb qbar → ℝ, light H ∧ (∀ v, 0 ≤ H v) ∧ mean qbar H ≤ c.D * m ∧
    ∀ (v : Emb qbar) (g : GQ) (u : T → ZMod n) (π : T → B)
      {Y} (_ : ∀ i j, ‖Y i j‖ ≤ 1) {x} (_ : ‖x‖ ≤ 1) {a} (_ : ∀ j, ‖a j‖ ≤ 1),
      MatSmall (H v) (p.cell b q k m v.cHom g u (((L.fill v.cHom Y) *ᵥ x) ∘ π) a)

end Kit

namespace Engine

variable [Fintype S] [DecidableEq S] [Fintype I] [DecidableEq I]
  {k m : ℕ} (e : Engine T F S c k m)
  (p : Kit C c) (b : Block C ρ n) (q : ℕ)

/-- Loss on a tube of labels at one timing. -/
def Loss (τ : Timing S) (t : ℝ)
    (u : I → S → T → ZMod n) (π : T × S → B) (L : Tube B J) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (φ : qbar →+* K)
    (σ : S → GQ) (Y : Matrix B J K) (x : I → J → K) (a : Paint c S K),
    e.game.lost t (e.budget t)
      (p.trial b q k τ φ σ u (dr π (L.fill φ Y) x) a)

/-- Local criterion: stumble on unit inputs. -/
def Slip (τ : Timing S) (t t' X : ℝ)
    (u : I → S → T → ZMod n) (π : T × S → B) (L : Tube B J)
    [NormedField K] [CharZero K] (κ : qbar →+* K) : Prop :=
  ∀ (σ : S → GQ) {Y} (_ : ∀ i j, ‖Y i j‖ ≤ 1)
    {x} (_ : ∀ i, ‖x i‖ ≤ 1) {a} (_ : ∀ s i j, ‖a s i j‖ ≤ 1),
    e.Stumbles t t' X (p.trial b q k τ κ σ u (dr π (L.fill κ Y) x) a)

variable {p b q} {τ : Timing S} {M t t' r X : ℝ}
  {u : I → S → T → ZMod n} {π : T × S → B} {L : Tube B J}

omit [DecidableEq T] in
lemma transfer_cost (step : Costs.Step M t t' r X)
    (valid : e.Valid n τ M)
    {H : S → Emb qbar → ℝ}
    (hh : ∀ s, mean qbar (H s) ≤ c.D * τ.len s) :
    c.A * (c.A * m + mean qbar (fun v => ∑ s, H s v)) ≤
      (t'-t) * (c.price X m * (1/r)) := by
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) c.A_nonneg)
    (step.transfer c m)
  rw [mean_sum, mul_assoc]
  calc
    _ ≤ ∑ _ : S, c.D * (M*m) := Finset.sum_le_sum fun s _ =>
      (hh s).trans (mul_le_mul_of_nonneg_left (valid.limit s) c.D_nonneg)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr e.slots)
        (mul_nonneg c.D_nonneg (mul_nonneg (zero_le_one.trans step.length) (Nat.cast_nonneg _)))

/-- Transfer from local stumbling, at a single place on positive
mass of conjugations, to global loss. -/
lemma transfer (step : Costs.Step M t t' r X) (valid : e.Valid n τ M)
    (light : ∀ s, p.Light b q k (τ.len s) L)
    (P : Option Nat.Primes) (κ : qbar →+* completedAt P)
    (slip : Often (1/r) fun g =>
      L.coeff.map g = L.coeff ∧
        e.Slip p b q τ t t' X (fun i s => labAct ρ g (u i s)) π L κ) :
    e.Loss p b q τ t u π L := by
  choose H hH hH₀ hm bound using light
  intro K _ _ φ σ Y x a
  let V := (B × J) ⊕ (I × J) ⊕ (S × Slot.Key c.B × ℕ)
  let y : V → K := Sum.elim (fun ij => Y ij.1 ij.2)
    (Sum.elim (fun ij => x ij.1 ij.2) (fun sj => a sj.1 sj.2.1 sj.2.2))
  refine (e.game.step_natural_often (r:=e.budget t) (σ:=V) (p:=⟨_,_,_,_⟩) P κ
    (fun f z => p.trial b q k τ f σ u
      (dr π (L.fill f (of fun i j => z (.inl (i,j)))) (fun i j => z (.inr (.inl (i,j)))))
      (fun s i j => z (.inr (.inr (s,i,j)))))
    ?_ (fun v => ∑ s, H s v) (c.price X m)
    step.zero step.le step.one (light_sum (fun s _ => hH s))
    (fun v => Finset.sum_nonneg fun s _ => hH₀ s v) (c.price_nonneg step.ge m)
    (e.transfer_cost step valid hm) ?_ ?_ φ y : _)
  · intros; rw [Kit.map_trial, map_dr, Tube.map_fill]; rfl
  · intro v z hz
    refine small_mount (fun i s => MatSmall.stack fun _ => ?_)
    exact bound s v _ _ (fun j => π (j,s))
      (fun _ _ => hz _) ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => hz _) (fun _ => hz _)
  · refine slip.mono le_rfl (fun g ⟨fix, h⟩ z hz => ?_)
    rw [Kit.trial_galois, Tube.fill_galois _ _ _ _ fix]
    exact h _ (fun _ _ => hz _)
      (fun _ => (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => hz _) (fun _ _ _ => hz _)

lemma not_loss (ht : 0 ≤ t)
    {d : S → ℕ} (valid : e.Valid n (Timing.start m d) 1)
    (count : card I ≤ k ^ (card T * card S))
    {D : ℝ} (h : p.Stock b q k X D m)
    (Λ : Matrix B J qbar)
    {l : I → S → T → ℚ}
    (lifts : ∀ i s j, IsLift c.B q (QZ.ofZMod n (u i s j)) (l i s j))
    (x : I → J → ℂ)
    (hz : ∀ i s, ‖dr π (Λ.map qbar.val) x i s‖ ≤ exp (m/D))
    (res : Samples.Resolves (k-1) m
      (fun i (j : T × S) =>
        samplePt C.P (l i j.2) (dr π (Λ.map qbar.val) x i j.2) j.1)) :
    ¬e.Loss p b q (Timing.start m d) t u π (.solid Λ) := by
  obtain ⟨a,h⟩ := e.opening valid count h lifts hz res
  intro loss
  exact h ((loss (algebraMap qbar ℂ) 1 0 x a).mono ht
    (le_mul_of_one_le_left e.fee_nonneg (le_add_of_nonneg_right ht)))

end Engine

end OAI.NumberTheory.Transcendence.MumfordTate.L
