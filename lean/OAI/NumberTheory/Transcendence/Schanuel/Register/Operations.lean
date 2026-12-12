module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.PushPull

/-!
# Digital registers: operations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace Register

variable [StateSpace.Facts]

variable {B : ScaledFamily ι} {n : ι → ℕ}

variable [Finite α] [Finite β]

/-- Put two registers side by side. -/
def pair (x : Register B n α) (y : Register B n β) : Register B n (α ⊕ β) :=
  LimitState.relabel (fun _ => (ComplexDigits.binary ..).symm.toEquiv) (x.pack y)

/-- Reindex slots. -/
def reindex (e : α ≃ β) (x : Register B n α) : Register B n β :=
  LimitState.relabel (fun _ => (ComplexDigits.reindex _ e).toEquiv) x

/-- Complex conjugate register. -/
def conj (x : Register B n α) : Register B n α :=
  LimitState.relabel (fun _ => (ComplexDigits.bar ..).toEquiv) x

/-- Wire pushforward for the band [0,1]. -/
def push (g : Matrix β α (UltraGerm B.U ℂ)) (x : Register B n α) : Register B n β :=
  LimitState.back (q n g) 0 x

/-- Wire pullback. -/
def pull (g : Matrix β α (UltraGerm B.U ℂ)) (y : Register B n β) : Register B n α :=
  LimitState.forward (q n g) 1 y

/-- Read off a window of digits, at slot-varying offsets. -/
def strip (s : α → ι → ℕ) (b : ι → ℕ) (x : Register B n α) : Register B b α :=
  LimitState.forward (fun i ↦ ComplexDigits.slice (fun j => s j i) (b i)) 1 x

/-- Cold on the first s low bits, hot on the rest. -/
def step (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] (s : ι → ℕ) : Register B n α :=
  LimitState.forward (fun i ↦ ComplexDigits.place 0 (n i)) 1 (LimitState.anchor B (fun i ↦ ComplexDigits (s i) α) 0)

end Register

namespace DigitScale

variable (M : DigitScale ι)

/-- A radius of O(k) bits. -/
def Slack (d : ι → ℕ) : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in M.U, d i ≤ c * M.k i

/-- A radius of o(N) bits. -/
def Fringe (d : ι → ℕ) : Prop := ∀ c : ℝ, ∀ᶠ i in M.U, c * d i ≤ M.N i

def half (i : ι) : ℕ := M.N i / 2

end DigitScale

namespace FullRegister

open Register
variable [StateSpace.Facts]

/-- The central thermometer step. -/
def marker (M : DigitScale ι) (α : Type) [Finite α] : FullRegister M α :=
  step M.toScaledFamily M.width α M.N

variable {M : DigitScale ι} [Finite α]

/-- Between two step bounds. -/
def Boxed (d : ι → ℕ) (x : FullRegister M α) : Prop :=
  step M.toScaledFamily M.width α (M.N + d) ≤ x ∧
  x ≤ step M.toScaledFamily M.width α (M.N - d)

/-- Localized to an interval of O(k) bits about the center. -/
def Tight (x : FullRegister M α) : Prop := ∃ d, M.Slack d ∧ Boxed d x

/-- Localized to an interval of o(N) bits about the center. -/
def Padded (x : FullRegister M α) : Prop := ∃ d, M.Fringe d ∧ Boxed d x

/-- Wide GL action on padded plates. -/
def turn [Finite β] (g : Matrix β α (UltraGerm M.U ℂ)) (x : FullRegister M α) : FullRegister M β :=
  push g x ⊔ step M.toScaledFamily M.width β (M.N + M.half)

end FullRegister

/-! ### Growth-bounded GL convenience -/

section

variable {F : Type*} [SeminormedRing F]
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]

namespace MovingFlags.LogScale

variable {u : Ultrafilter ι}

/-- Mutually inverse, bounds both ways. -/
structure TwoWay (r : LogScale u) (q : Regime)
    (g : Matrix β α (UltraGerm u F)) (h : Matrix α β (UltraGerm u F)) : Prop extends InversePair g h where
  fwd : r.All q g
  bwd : r.All q h

variable {r : LogScale u} {q : Regime}
variable {g : Matrix β α (UltraGerm u F)} {h : Matrix α β (UltraGerm u F)}

lemma TwoWay.symm (e : r.TwoWay q g h) : r.TwoWay q h g :=
  ⟨e.toInversePair.symm, e.bwd, e.fwd⟩

lemma TwoWay.mul {g' : Matrix α γ (UltraGerm u F)} {h' : Matrix γ α (UltraGerm u F)}
    (e : r.TwoWay q g h) (e' : r.TwoWay q g' h') : r.TwoWay q (g * g') (h' * h) :=
  ⟨e.toInversePair.mul e'.toInversePair, e.fwd.mul e'.fwd, e'.bwd.mul e.bwd⟩

lemma TwoWay.sub_one : r.TwoWay .sub (1 : Matrix α α (UltraGerm u F)) 1 :=
  ⟨.one, .sub_one, .sub_one⟩

lemma TwoWay.toMild (e : r.TwoWay q g h) : r.TwoWay .mild g h :=
  ⟨e.toInversePair, e.fwd.toMild, e.bwd.toMild⟩

lemma TwoWay.constGerm {g : Matrix β α F} {h : Matrix α β F} (e : InversePair g h) :
    r.TwoWay .sub (g.map (constGerm u)) (h.map (constGerm u)) :=
  ⟨e.map _, .constGerm _, .constGerm _⟩

end MovingFlags.LogScale

namespace DigitScale

variable (M : DigitScale ι)
variable (g : Matrix β α (UltraGerm M.U F)) (h : Matrix α β (UltraGerm M.U F))

abbrev SmallGL := M.K.log.TwoWay .sub g h

abbrev SlimGL := M.K.TwoWay .mild g h

abbrev WideGL := M.abyss.TwoWay .sub g h

variable {M g h}

lemma SmallGL.slim (e : M.SmallGL g h) : M.SlimGL g h :=
  ⟨e.toInversePair, Small.slim e.fwd, Small.slim e.bwd⟩

lemma SlimGL.wide (e : M.SlimGL g h) : M.WideGL g h :=
  ⟨e.toInversePair, Slim.wide e.fwd, Slim.wide e.bwd⟩

lemma SmallGL.wide (e : M.SmallGL g h) : M.WideGL g h := e.slim.wide

end DigitScale

end

/-! ### Complex conjugation -/

namespace Register

open Growth.LimitState

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

lemma map_conj (x : Register B n α) :
    Map (fun _ a => ComplexDigits.bar _ _ a) x (conj x) :=
  map_relabel (.addEquiv _) _

@[simp] lemma conj_conj (x : Register B n α) : conj (conj x) = x :=
  relabel_symm_cancel (.addEquiv (fun _ => ComplexDigits.bar _ _)) x

@[simp] lemma conj_le_conj {x y : Register B n α} : conj x ≤ conj y ↔ x ≤ y :=
  relabel_le_relabel (.addEquiv _)

lemma conj_mono {x y : Register B n α} (h : x ≤ y) : conj x ≤ conj y :=
  conj_le_conj.mpr h

@[simp] lemma length_conj (x : Register B n α) : (conj x).length = x.length :=
  length_relabel (.addEquiv _) _

@[simp] lemma D_conj (x y : Register B n α) : D (conj x) (conj y) = D x y :=
  D_relabel (.addEquiv _) _ _

@[simp] lemma conj_anchor (t : ℝ) :
    conj (anchor B (fun i => ComplexDigits (n i) α) t) = anchor B _ t :=
  relabel_anchor (.addEquiv _) _

lemma band_conj {x : Register B n α} {l u} (h : Band l u x) : Band l u (conj x) :=
  h.relabel (.addEquiv _)

lemma conj_le_iff {x y : Register B n α} : conj x ≤ y ↔ x ≤ conj y := by
  rw [← conj_le_conj, conj_conj]

@[simp] lemma conj_inj {x y : Register B n α} : conj x = conj y ↔ x = y :=
  Function.Involutive.injective conj_conj |>.eq_iff

lemma conj_inf (x y : Register B n α) : conj (x ⊓ y) = conj x ⊓ conj y :=
  relabel_inf (.addEquiv _) _ _

lemma conj_sup (x y : Register B n α) : conj (x ⊔ y) = conj x ⊔ conj y :=
  relabel_sup (.addEquiv _) _ _

lemma conj_shift (x : Register B n α) (t : ℝ) : conj (x.shift t) = (conj x).shift t :=
  relabel_shift (.addEquiv _) _ _

lemma conj_geo (x y : Register B n α) (t) : conj (x.geo y t) = geo (conj x) (conj y) t :=
  relabel_geo (.addEquiv _) _ _ _

lemma represents_conj {x : StateFamily B (fun i => ComplexDigits (n i) α)} {a : Register B n α}
    (h : x.Represents a) : (x.run (fun _ => (ComplexDigits.bar _ _).toEquiv)).Represents (conj a) :=
  h.run _

end Register

/-! ### Bit radius arithmetic -/

namespace DigitScale

variable (M : DigitScale ι)

lemma half_le (i) : M.half i ≤ M.N i := Nat.div_le_self ..

lemma slack_zero : M.Slack 0 :=
  ⟨1, one_pos, .of_forall fun i => by simpa using (M.k_pos i).le⟩

variable {M} {d e : ι → ℕ}

lemma Slack.mono (h : M.Slack d) (he : ∀ᶠ i in M.U, e i ≤ d i) : M.Slack e := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨c,hc, ?_⟩
  filter_upwards [he, h] with i he hd
  exact (Nat.cast_le.mpr he).trans hd

lemma Slack.add (h : M.Slack d) (g : M.Slack e) : M.Slack (d+e) := by
  obtain ⟨c,hc,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨c+b, add_pos hc hb, ?_⟩
  filter_upwards [h,g] with i hd he
  rw [Pi.add_apply, Nat.cast_add, add_mul]
  exact add_le_add hd he

lemma Slack.fringe (h : M.Slack d) : M.Fringe d := by
  obtain ⟨c,hc,h⟩ := h
  intro b
  filter_upwards [h, M.deep (|b| * c)] with i hd hN
  rw [mul_assoc] at hN
  exact (mul_le_mul (le_abs_self b) hd (by positivity) (abs_nonneg _)).trans hN

lemma fringe_zero (M : DigitScale ι) : M.Fringe 0 := M.slack_zero.fringe

lemma Fringe.mono (h : M.Fringe d) (he : ∀ᶠ i in M.U, e i ≤ d i) : M.Fringe e := by
  intro c
  filter_upwards [he, h |c|] with i he hd
  exact (mul_le_mul (le_abs_self c) (Nat.cast_le.mpr he) (by positivity) (abs_nonneg _)).trans hd

lemma Fringe.add (h : M.Fringe d) (g : M.Fringe e) : M.Fringe (d+e) := by
  intro c
  filter_upwards [h (2*c), g (2*c)] with i hd he
  rw [Pi.add_apply, Nat.cast_add]
  linarith

lemma Fringe.le_half (h : M.Fringe d) : ∀ᶠ i in M.U, d i ≤ M.half i := by
  filter_upwards [h 2] with i hi
  rw [half, Nat.le_div_iff_mul_le (by decide), mul_comm]
  exact_mod_cast hi

lemma Fringe.le_N (h : M.Fringe d) : ∀ᶠ i in M.U, d i ≤ M.N i :=
  h.le_half.mono fun _ hi => hi.trans (M.half_le _)

lemma slack_ceil (M : DigitScale ι) {c : ℝ} (hc : 0 ≤ c) :
    M.Slack (fun i => ⌈c * M.k i⌉₊) := by
  refine ⟨c+1, by positivity, .of_forall fun i => ?_⟩
  refine (Nat.ceil_lt_add_one (mul_nonneg hc (M.k_pos i).le)).le.trans ?_
  rw [add_mul, one_mul]
  exact add_le_add le_rfl (le_trans (by norm_num) (M.two_le i))

end DigitScale

lemma FullRegister.Tight.padded [StateSpace.Facts] {M : DigitScale ι} [Finite α] {x : FullRegister M α}
    (hx : x.Tight) : x.Padded :=
  let ⟨d,hd,h⟩ := hx
  ⟨d,hd.fringe,h⟩

end OAI.NumberTheory.Transcendence.Schanuel
