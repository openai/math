module

public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.GateEvaluation
public import OAI.NumberTheory.Transcendence.VolumeComparison.GateCompiler.WireEvaluation
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.QuadraticTails
import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.TailDecay

/-!
# Rapid tails and metric guarantees for compiler inputs and outputs

`EvaluationScale.Fast`: rapid at budget in dais units. Applied to:
* offered seeds and bids, assuming budgets earned;
* staged cables, hence also endpoints from such a baseline
  under appropriate scripts;
* mock operands from compiler receipts.
Also the metric cost of these alternatives to operands.

Credits as in `Play`, `Current.Rapid`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel ShiftedLattice CAT
attribute [local instance] clipTail

lemma Rapid.of_call_decay {W : Type*} [Lattice W] [Book W] [MetricSpace W]
    [Priced W] [Space W] {x y : W}
    (hxy : ∀ {t}, 0 ≤ t → call x y t ≤ 2 * dist x y * Real.exp (-t / dist x y))
    (hyx : ∀ {t}, 0 ≤ t → call y x t ≤ 2 * dist y x * Real.exp (-t / dist y x)) :
    Rapid x y (20 * dist x y) 0 := by
  rw [show (20:ℝ) = 2*10 by norm_num, mul_assoc]
  refine .of_decay (by linarith only [dist_nonneg (x:=x) (y:=y)]) (fun s hs => ?_)
  rw [tail_fee x y hs]
  exact (decay_clip hxy hyx s).trans_eq (by ring)

variable {ι : Type} [OperatorBounds] {C : PriceSystem ι} {X Y : Safe C.mood}

lemma Rapid.act {x y : Hall C X} {B e : ℝ} (h : Rapid x y B e) (g : Mov X Y) :
    Rapid (g.act C x) (g.act C y) B e := by
  refine h.compare (fun s hs => ?_)
  have E : ShiftedLattice.clip (g.act C x) (g.act C y) s = g.act C (ShiftedLattice.clip x y s) := by simp [ShiftedLattice.clip]
  rw [tail_fee _ _ hs, tail_fee _ _ hs, E, Mov.dist_act]

namespace FlagTests.FlagTemplateLaws

variable (h : FlagTemplateLaws C)
include h

lemma rapid_flag (hX : X.Warm) (a : ∀ i, AddCommGroup (X i)) (b t b' t' : ℝ) :
    Rapid (C.flag X a b t) (C.flag X a b' t')
      (20 * dist (C.flag X a b t) (C.flag X a b' t')) 0 :=
  .of_call_decay (h.decay_flag hX a b t b' t') (h.decay_flag hX a b' t' b t)

lemma rapid_ghz (hX : X.Warm) (b t b' t' : ℝ) :
    Rapid (C.ghz X b t) (C.ghz X b' t')
      (20 * dist (C.ghz X b t) (C.ghz X b' t')) 0 :=
  .of_call_decay (h.decay_ghz hX b t b' t') (h.decay_ghz hX b' t' b t)

end FlagTests.FlagTemplateLaws

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.VolumeComparison

open OAI.NumberTheory.Transcendence.Schanuel CAT Circuit Presentation ShiftedLattice PeriodBounds Filter

attribute [local instance] clipTail clipMassTail

variable [OperatorBounds] {ι : Type} {C : PriceSystem ι} {G : Reg ι → Type*} {F : Reg ι → Type*}
    {X Y Z : Reg ι}

namespace EvaluationScale

def Fast (d : EvaluationScale ι) (n : ℕ) {X : Safe C.mood} (x y : Hall C X) : Prop :=
  Rapid x y (n * d.R) 0

variable {d : EvaluationScale ι} {n m : ℕ}

namespace Fast

variable {A B : Safe C.mood} {x y z : Hall C A}

lemma rapid (h : d.Fast n x y) : Rapid x y (n * d.R) 0 := h

lemma dist_le (h : d.Fast n x y) : dist x y ≤ n * d.R := by
  simpa using h.rapid.dist_le

lemma mono (h : d.Fast n x y) (l : n ≤ m) : d.Fast m x y :=
  h.rapid.mono (d.pay_mono l) le_rfl

lemma refl (x : Hall C A) : d.Fast n x x :=
  (Rapid.refl _).mono (mul_nonneg (Nat.cast_nonneg _) d.hR.le) le_rfl

lemma symm (h : d.Fast n x y) : d.Fast n y x := h.rapid.symm

lemma trans (h : d.Fast n x y) (k : d.Fast m y z) : d.Fast (n+m) x z := by
  simpa [Fast, add_mul] using h.rapid.trans k.rapid

lemma pack {v w : Hall C B} (h : d.Fast n x y) (k : d.Fast m v w) :
    d.Fast (n+m) (x ⊠ v) (y ⊠ w) := by
  simpa [Fast, add_mul] using h.rapid.pack k.rapid

lemma chord {v w : Hall C A} (h : d.Fast n x y) (k : d.Fast n v w) (u) :
    d.Fast n (chord x v u) (chord y w u) :=
  h.rapid.chord k.rapid _

lemma strip (h : Strip x y (n * d.R)) : d.Fast n x y := Rapid.of_strip h

lemma run (h : d.Fast n x y) (g : A ⇝ B) : d.Fast n (run g x) (run g y) :=
  h.rapid.run _

lemma perm (h : d.Fast n (hallO C A) y) (e : ∀ i, A i ≃ B i) :
    d.Fast n (hallO C B) (Circuit.run (AdmissibleGate.perm e) y) := by
  rw [← AdmissibleGate.run_perm_hallO C e]
  exact h.run _

end Fast

end EvaluationScale

/-- Cable as a (gate-free) seed. -/
def Cable.seed : {X : Reg ι} → Cable X → Seed G X
  | _, .O _ => .O _
  | _, .wire _ t => .ghz _ t t
  | _, .tensor b c => b.seed.tensor c.seed
  | _, .perm e b => b.seed.perm e

lemma Cable.eval_seed (b : Cable X) (σ : Program C.mood G) :
    b.seed.eval C σ = b.eval C := by
  induction b <;> simp only [seed, Seed.eval, eval, *]

omit [OperatorBounds] in
lemma Cable.all_seed (b : Cable X) (P) : (b.seed (G := G)).All P := by
  induction b <;> simp [seed, Seed.All, *]

omit [OperatorBounds] in
lemma Cable.depth_seed (b : Cable X) : (b.seed (G := G)).depth = b.depth := by
  induction b <;> simp [seed, depth, *]

omit [OperatorBounds] in
lemma Cable.Format.seed {L T} {b : Cable X} (h : b.Format L T) :
    (b.seed (G := G)).Format L T := by
  induction b with
  | O => trivial
  | wire => exact ⟨h.1,h.2,h.2⟩
  | tensor _ _ i j => exact ⟨i h.1, j h.2⟩
  | perm _ _ i => exact i h

lemma Plan.Guard.strip {w : ℝ} {p : Plan G X} (h : p.Guard w)
    (σ : Program C.mood G) (b : Cable X) :
    Strip (b.eval C) (planEval C σ b p) w := by
  have g := Sheet.strip_play C.U (endpoint C σ b) p h
  unfold endpoint at g
  rw [Script.play_ident] at g
  exact g.symm

lemma Operand.extend_eval (σ : Program C.mood G) (τ : Program C.mood F)
    (x : Operand G F X) (z : Hall C (Z.safe C.mood)) :
    Script.play C τ (x.seed.eval C σ ⊠ z) (x.finalGate.tensor (.ident Z)) =
      x.eval C σ τ ⊠ z := by
  rw [Script.play_tensor, Script.play_ident]
  rfl

namespace EvaluationScale

variable {d : EvaluationScale ι} {n M w : ℕ} {ε : ℝ} {x : Operand G F X} {σ : Program C.mood G}

omit [OperatorBounds] in
lemma Stage.seed {b : Cable X} (h : d.Stage n b) : d.InputBounds n (b.seed (G := G)) :=
  ⟨h.crew, h.format.seed.tepid, by rw [Cable.depth_seed]; exact h.depth⟩

lemma Receipt.dist_mock {b : Cable (X.prod Z)} {p : Plan G (X.prod Z)}
    (h : d.Receipt n M w ε x.seed b p) (t : d.Trial C)
    (hσ : x.seed.All (Earnings C σ (n * d.R))) (τ : Program C.mood F) :
    dist (x.mock C σ τ b p) (x.eval C σ τ ⊠ hallO C (Z.safe C.mood)) ≤ ε * d.R := by
  rw [← Operand.extend_eval]
  unfold Operand.mock Script.play
  rw [Mov.dist_act]
  exact h.cost C t σ hσ

/-- Budget for seeds at depth k. Scripts at depth k also fit. -/
def tariff (n k : ℕ) : ℕ := 2^k * (20 * heat n)

omit [OperatorBounds] in
theorem costEstimate_mono (n : ℕ) : Monotone (tariff n) :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

omit [OperatorBounds] in
theorem costEstimate_add (n k : ℕ) : tariff n k + tariff n k = tariff n (k+1) := by
  unfold tariff
  ring

theorem strip_script {k} {s : Script G X} (hd : s.depth ≤ k)
    (h : s.All (Earnings C σ (n * d.R))) :
    Strip (hallO C _) (s.play C σ (hallO C _)) (tariff n k * d.R) :=
  (s.cost σ h).mono (by
    rw [← mul_assoc, ← Nat.cast_mul]
    apply d.pay_mono
    apply Nat.mul_le_mul (s.length_gates_le.trans (Nat.pow_le_pow_right (by decide) hd))
    have := le_heat n
    omega)

lemma Fast.play {m k : ℕ} {v : Hall C (X.safe C.mood)} (hv : d.Fast m (hallO C _) v)
    {s : Script G X} (hd : s.depth ≤ k) (h : s.All (Earnings C σ (n * d.R))) :
    d.Fast (tariff n k + m) (hallO C _) (s.play C σ v) :=
  (Fast.strip (strip_script hd h)).trans (hv.rapid.act _)

lemma Trial.fast_flag (t : d.Trial C) (hw : d.crew n X) (hp : Powered d.L X)
    (a : ∀ i, AddCommGroup (X i))
    {s r : ℝ} (hs : |s| ≤ n*d.k) (hr : |r| ≤ n*d.k) :
    d.Fast (tariff n 0) (hallO C _) (C.flag (X.safe C.mood) a s r) := by
  have h := t.flagTemplateLaws.rapid_flag (hw.warm t hp) a s r 0 0
  rw [t.flagTemplateLaws.flag_zero] at h
  refine h.symm.mono ?_ le_rfl
  simp [tariff, mul_assoc]
  exact (t.meter_flag hw hp a hs hr).bound

lemma Trial.fast_ghz (t : d.Trial C) (hw : d.crew n X) (hp : Powered d.L X)
    {s r : ℝ} (hs : |s| ≤ n*d.k) (hr : |r| ≤ n*d.k) :
    d.Fast (tariff n 0) (hallO C _) (C.ghz (X.safe C.mood) s r) := by
  rw [← C.ghz_max, ← C.flag_of_le _ (fun _ => FlagTests.someAdd _) (le_max_left ..)]
  refine t.fast_flag hw hp _ hs ?_
  cases le_total s r with
  | inl l => rwa [max_eq_right l]
  | inr l => rwa [max_eq_left l]

private lemma fast_seed (t : d.Trial C) {x : Seed G X}
    (h : d.InputBounds n x) (g : x.All (Earnings C σ (n * d.R))) :
    d.Fast (tariff n x.depth) (hallO C _) (x.eval C σ) := by
  induction x with
  | O => exact .refl _
  | flag =>
    exact t.fast_flag h.crew h.tepid.1 _
      (lim_score (h.tepid.2.1.filter_mono t.ultra)) (lim_score (h.tepid.2.2.filter_mono t.ultra))
  | ghz =>
    exact t.fast_ghz h.crew h.tepid.1
      (lim_score (h.tepid.2.1.filter_mono t.ultra)) (lim_score (h.tepid.2.2.filter_mono t.ultra))
  | tensor _ _ i j =>
    rw [Seed.eval, Seed.depth, ← costEstimate_add, Hall.hallO_pair]
    exact ((i h.of_tensor.1 g.1).mono (costEstimate_mono _ (le_max_left ..))).pack
      ((j h.of_tensor.2 g.2).mono (costEstimate_mono _ (le_max_right ..)))
  | seg u _ _ i j =>
    rw [Seed.eval, Seed.depth, ← chord_same (hallO ..) (limUnder C.U u)]
    exact ((i h.of_seg.1 g.1).mono (costEstimate_mono _ (by omega))).chord
      ((j h.of_seg.2 g.2).mono (costEstimate_mono _ (by omega))) _
  | perm e _ i =>
    exact ((i h.of_perm g).perm e).mono (costEstimate_mono _ (Nat.le_succ _))
  | gate s _ i =>
    rw [Seed.depth, ← costEstimate_add]
    exact ((i h.of_gate.1 g.2).mono (costEstimate_mono _ (le_max_right ..))).play
      (le_max_left ..) g.1

lemma InputBounds.fast {x : Seed G X} (h : d.InputBounds n x) (t : d.Trial C)
    (g : x.All (Earnings C σ (n * d.R))) :
    d.Fast (tariff n n) (hallO C _) (x.eval C σ) :=
  (fast_seed t h g).mono (costEstimate_mono n h.depth)

lemma Stage.fast {b : Cable X} (h : d.Stage n b) (t : d.Trial C) :
    d.Fast (tariff n n) (hallO C _) (b.eval C) := by
  let G₀ := fun _ : Reg ι => Empty
  let σ₀ : Program C.mood G₀ := fun _ g => nomatch g
  rw [← b.eval_seed σ₀]
  exact h.seed.fast t (b.all_seed _)

variable {τ : Program C.mood F}

lemma Bid.fast (h : d.Bid n x) (t : d.Trial C)
    (g : x.All (Earnings C σ (n * d.R)) (Earnings C τ (n * d.R))) :
    d.Fast (tariff n (n+1)) (hallO C _) (x.eval C σ τ) := by
  rw [← costEstimate_add]
  exact (h.offer.fast t g.1).play h.finalGate g.2

lemma Receipt.fast {x : Seed G X} {b : Cable (X.prod Z)} {p : Plan G (X.prod Z)}
    (h : d.Receipt n M w ε x b p) (t : d.Trial C) (σ : Program C.mood G) :
    d.Fast (tariff M M + w) (hallO C _) (planEval C σ b p) :=
  (h.stage.fast t).trans (Fast.strip (h.guard.strip σ b))

lemma Receipt.fast_mock {b : Cable (X.prod Z)} {p : Plan G (X.prod Z)}
    (h : d.Receipt n M w ε x.seed b p) (t : d.Trial C) (k : d.Bid n x)
    (g : x.finalGate.All (Earnings C τ (n * d.R))) (σ : Program C.mood G) :
    d.Fast (tariff n (n+1) + (tariff M M + w)) (hallO C _) (x.mock C σ τ b p) := by
  unfold Operand.mock
  refine (h.fast t σ).play ?_ ⟨g, trivial⟩
  simpa using k.finalGate

end EvaluationScale
end OAI.NumberTheory.Transcendence.VolumeComparison
