module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.LocalBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play.Vector

/-!
# State tracks in physical installations
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands Digit EN Lab Real MeasureTheory _root_.Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

variable {p n a b : ℕ} {I : Type}

abbrev μ (p : ℕ) := volume.restrict (slit p)

instance muFinite : IsFiniteMeasure (μ p) :=
  inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Ioc _ _)))

lemma ae_slit : ∀ᵐ u ∂μ p, u ∈ slit p := ae_restrict_mem measurableSet_Ioc

structure OK (p : ℕ) (f : ℝ → ℝ) : Prop where
  meas : AEMeasurable f (μ p)
  bounded : ∃ C, ∀ u ∈ slit p, |f u| ≤ C

namespace OK

variable {f g : ℝ → ℝ}

lemma const (r) : OK p (fun _ => r) :=
  ⟨aemeasurable_const, |r|, fun _ _ => le_rfl⟩

lemma add (hf : OK p f) (hg : OK p g) : OK p (f + g) :=
  let ⟨_, a⟩ := hf.bounded
  let ⟨_, b⟩ := hg.bounded
  ⟨hf.meas.add hg.meas, _, fun u h => (abs_add_le ..).trans (add_le_add (a u h) (b u h))⟩

lemma mul (hf : OK p f) (hg : OK p g) : OK p (f * g) := by
  obtain ⟨x, a⟩ := hf.bounded
  obtain ⟨y, b⟩ := hg.bounded
  exact ⟨hf.meas.mul hg.meas, x * y, fun u h =>
    (abs_mul ..).trans_le (mul_le_mul (a u h) (b u h) (abs_nonneg _) ((abs_nonneg _).trans (a u h)))⟩

lemma smul (hf : OK p f) (r : ℝ) : OK p (r • f) := (const r).mul hf
lemma neg (hf : OK p f) : OK p (-f) := by simpa using hf.smul (-1)
lemma sub (hf : OK p f) (hg : OK p g) : OK p (f - g) := by rw [sub_eq_add_neg]; exact hf.add hg.neg

lemma exp : OK p Real.exp :=
  ⟨measurable_exp.aemeasurable, 1, fun _ h => (abs_of_pos (exp_pos _)).trans_le
    (exp_le_one_iff.mpr h.2)⟩

lemma exp_neg [Fact p.Prime] : OK p (fun u => Real.exp (-u)) :=
  ⟨by fun_prop, p, fun _ h => (abs_of_pos (exp_pos _)).trans_le
    (exp_neg_bounds p h).2.le⟩

lemma integrable (hf : OK p f) : Integrable f (μ p) := by
  obtain ⟨x, h⟩ := hf.bounded
  refine (integrable_const x).mono' hf.meas.aestronglyMeasurable ?_
  filter_upwards [ae_slit] with u hu
  exact (Real.norm_eq_abs _).trans_le (h u hu)

lemma square (hf : OK p f) : Integrable (fun u => f u ^ 2) (μ p) := by
  simp_rw [sq]
  exact (hf.mul hf).integrable

end OK

lemma mass [Fact p.Prime] : (μ p).real Set.univ = logP p := by
  rw [measureReal_def, μ, Measure.restrict_apply_univ, slit, Real.volume_Ioc, zero_sub,
    neg_neg, ENNReal.toReal_ofReal (logP_pos p).le]

/-- Temperature array. -/
abbrev Track (I : Type) (n : ℕ) := I → Fin n → ℝ → ℝ

def Regular (p : ℕ) (x : Track I n) : Prop := ∀ i j, OK p (x i j)

def Ordered (p : ℕ) (x : Track I n) : Prop :=
  ∀ u ∈ slit p, ∀ i, Antitone fun j => x i j u

structure Good (p : ℕ) (x : Track I n) : Prop where
  reg : Regular p x
  ord : Ordered p x

def Track.slice (x : Track I n) (f : Fin a → Fin n) : Track I a :=
  fun i => x i ∘ f

lemma Track.slice_zero (f : Fin a → Fin n) : (0 : Track I n).slice f = 0 := rfl

variable {x y : Track I n}

lemma Regular.zero : Regular p (0 : Track I n) := fun _ _ => OK.const 0

lemma Regular.add (h : Regular p x) (k : Regular p y) : Regular p (x + y) :=
  fun i j => (h i j).add (k i j)

lemma Regular.sub (h : Regular p x) (k : Regular p y) : Regular p (x - y) :=
  fun i j => (h i j).sub (k i j)

lemma Regular.smul (h : Regular p x) (r : ℝ) : Regular p (r • x) :=
  fun i j => (h i j).smul r

lemma Regular.bounded [Finite I] (h : Regular p x) :
    ∃ C, ∀ i j, ∀ u ∈ slit p, |x i j u| ≤ C := by
  choose c hc using fun ij : I × Fin n => (h ij.1 ij.2).bounded
  obtain ⟨C, k⟩ := (Set.finite_range c).bddAbove
  exact ⟨C, fun i j u hu => (hc (i, j) u hu).trans (k (Set.mem_range_self _))⟩

lemma Good.zero : Good p (0 : Track I n) :=
  ⟨Regular.zero, fun _ _ _ => antitone_const⟩

lemma Good.slice (h : Good p x) {f : Fin a → Fin n} (hf : Monotone f) :
    Good p (x.slice f) :=
  ⟨fun i j => h.reg i (f j), fun u hu i => (h.ord u hu i).comp_monotone hf⟩

lemma Good.add (h : Good p x) (k : Good p y) : Good p (x + y) :=
  ⟨h.reg.add k.reg, fun u hu i => (h.ord u hu i).add (k.ord u hu i)⟩

lemma Good.smul (h : Good p x) {r : ℝ} (hr : 0 ≤ r) : Good p (r • x) :=
  ⟨h.reg.smul r, fun u hu i _ _ k => mul_le_mul_of_nonneg_left (h.ord u hu i k) hr⟩

variable [Fintype I]

/-- Energy. -/
def energy (p : ℕ) (x : Track I n) : ℝ :=
  ∑ i, ∑ j, ∫ u, (x i j u) ^ 2 ∂μ p

lemma energy_nonneg (x : Track I n) : 0 ≤ energy p x := by
  unfold energy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => integral_nonneg (fun _ => sq_nonneg _)

lemma energy_smul (x : Track I n) (r : ℝ) : energy p (r • x) = r ^ 2 * energy p x := by
  simp only [energy, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul, Finset.mul_sum]

lemma energy_cut (x : Track I n) (h : Cut n a b) :
    energy p x = energy p (x.slice h.first) + energy p (x.slice h.last) := by
  unfold energy
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => h.sum _

variable [Fact p.Prime]

/-- Convert temperature to lattice depth. -/
def Track.depth (x : Track I n) (u : ℝ) (i : I) (j : Fin n) := x i j u * exp (-u)

def sheet (p : ℕ) [Fact p.Prime] (x : Track I n) : DShell p (Vec p n I) :=
  fun u => diagonal p (x.depth u)

omit [Fact p.Prime] [Fintype I] in
lemma Ordered.depth (h : Ordered p x) {u} (hu : u ∈ slit p) (i) :
    Antitone (x.depth u i) :=
  fun _ _ k => mul_le_mul_of_nonneg_right (h _ hu i k) (exp_pos _).le

variable [API]

/-- Shell property, first on one column. -/
lemma Regular.column (h : Regular p x) (i) :
    IsShell fun u => stair.cyclic p (x.depth u i) := by
  obtain ⟨t, ht⟩ := h.bounded
  let W (s : Finset (Fin n)) : DShell p (C p n) := fun u =>
    (⨆ j ∈ s, tread p _ j (x.depth u i j)) ⊔ scalar p _ t u
  have ok s : IsShell (W s) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [W, Finset.notMem_empty, iSup_of_empty, iSup_bot, bot_sup_eq]
      exact scalar_shell t
    | @insert j s _ ih =>
      have d : OK p (fun u => x.depth u i j) := (h i j).mul OK.exp_neg
      obtain ⟨_, bd⟩ := d.bounded
      have b : IsShell fun u => bar p (C p n) (x.depth u i j) :=
        ShellFacts.shift_var isShellOn_std d.meas bd
      refine (Player.sup_shell (nsmulAddMonoidHom (p ^ j.val)) b ih).congr ?_
      intro u _
      simp only [W, Finset.iSup_insert, sup_assoc]
      rfl
  refine (ok Finset.univ).congr fun u hu => ?_
  simp only [W, Finset.mem_univ, iSup_true]
  exact sup_eq_left.mpr (stair.le_cyclic _ fun j =>
    mul_le_mul_of_nonneg_right ((le_abs_self _).trans (ht i j u hu)) (exp_pos _).le)

lemma Regular.shell (h : Regular p x) : IsShell (sheet p x) := by
  classical
  refine (IsShellOn.directPi h.column).congr fun _ _ => ?_
  exact directPi_apply ..

lemma Good.dSq (h : Good p x) (k : Good p y) :
    (physical p _).dSq (sheet p x) (sheet p y) = energy p (x - y) := by
  refine (ShellFacts.dSq h.reg.shell k.reg.shell).trans ?_
  trans ∫ u, ∑ i, ∑ j, ((x - y) i j u) ^ 2 ∂μ p
  · apply integral_congr_ae
    filter_upwards [ae_slit] with u hu
    rw [sheet, sheet, diagonal.dSq _ _ (h.ord.depth hu) (k.ord.depth hu)]
    simp only [Finset.mul_sum, Track.depth, ←sub_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [←mul_pow, mul_left_comm, ←exp_add, add_neg_cancel, exp_zero, mul_one]; rfl
  · have ii i j := (h.reg.sub k.reg i j).square
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => ii i j)]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => ii i j

/-- Uniform across columns. -/
def Together (x : Track I n) : Prop := ∃ v, x = fun _ => v

namespace Player

variable {G : Geo finiteKit} (m : Player p G)

/-- State in dressed coordinates. -/
def run (B : Dress p I) (x : Track I n) : St G (Vec p n I) :=
  push (gate (B.act n).toEquiv) (m.play (sheet p x))

variable (B : Dress p I)

lemma dist_run (h : Good p x) (k : Good p y) :
    dist (m.run B x) (m.run B y) ^ 2 = m.w * energy p (x - y) := by
  rw [run, run, dist_push, m.dSq h.reg.shell k.reg.shell, h.dSq k]

omit [API] in
lemma run_zero : m.run B (0 : Track I n) = 0 := by
  have e : sheet p (0 : Track I n) = fun _ => Digit.std p _ := by
    funext u
    unfold sheet
    rw [show (0 : Track I n).depth u = fun _ _ => 0 by funext i j; exact zero_mul _,
      diagonal.const, bar, shift_zero]
  rw [run, e, m.std, push_zero]

lemma run_together (h : Regular p x) (hx : Together x) :
    m.run B x = m.play (sheet p x) := by
  obtain ⟨v, rfl⟩ := hx
  rw [run, ←m.relabel _ h.shell]
  apply congrArg m.play
  funext u
  unfold project sheet Track.depth
  rw [diagonal.uniform, stair.stair_map _ (B.act n).surjective]

lemma run_split (h : Cut n a b) (e : Section (h.ins p I) (h.head p I))
    (t) (hx : Good p x)
    (hk : ∀ u ∈ slit p, ∀ i j, x i (h.last j) u ≤ t)
    (hq : ∀ u ∈ slit p, ∀ i j, t ≤ x i (h.first j) u) :
    push e.split (m.run B x) =
      m.run B (x.slice h.last) ⊗ₑ m.run B (x.slice h.first) := by
  unfold run
  have k u (hu : u ∈ slit p) i j : x.depth u i (h.last j) ≤ t * exp (-u) :=
    mul_le_mul_of_nonneg_right (hk _ hu i j) (exp_pos _).le
  have q u (hu : u ∈ slit p) i j : t * exp (-u) ≤ x.depth u i (h.first j) :=
    mul_le_mul_of_nonneg_right (hq _ hu i j) (exp_pos _).le
  apply e.push_change _ _ _ (B.ins h) (B.commute h.le)
  exact m.split _ t (hx.slice h.last_strict.monotone).reg.shell
    (hx.slice h.first_strict.monotone).reg.shell
    (fun u hu => ⟨diagonal.ge _ (k _ hu), diagonal.le _ (q _ hu)⟩)
    (fun u hu => diagonal.splice _ h _ (k _ hu) (q _ hu))

end Player

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play
