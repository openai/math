module

public import OAI.NumberTheory.Langlands.EN.Em.EmitterDefs
public import OAI.NumberTheory.Langlands.EN.LowAll
public import OAI.NumberTheory.Langlands.LabelFinite

/-!
# Positive emitter germs

When computing with the local measurements the required p-adic precision
is finitary, but grows as the tests become hotter or go to higher jet orders.
Rather than thread a different finite alphabet through each lemma we use
precision-polymorphic readings ("echoes") on the full additive alphabet R.

Semantically these are predicates on finite states x with output value f in R,
presented by finitely many tests (generators under conjunction). A test uses
an additive map into a finite abelian group Q and an emitter on Q. Instructions
(forming joints of tests, pulling back along alphabet maps) thus compose trivially.

For geometries obeying the emitter axioms, an echo is equivalently a *single*
nonnegative emitter on a finite quotient of R, up to inflation along refinements.
The key qualification is that all echo tests are relative to x already emitting
everything at temperature zero; we only test on states satisfying LowAll x 0.

This file: definitions/operations, agnostic of any theory or geometry axioms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN
open ALab (ofFinite)

namespace Echo

abbrev Pred (G : Geo finiteKit) (R : Type) :=
  ∀ (A : Lab finiteKit), State G A → (A → R) → Prop

variable {G : Geo finiteKit} {R : Type} [AddCommGroup R]

def rawTest {Q : Type} [AddCommGroup Q] [Finite Q]
    (p : R →+ Q) (e : Em G (ofFinite Q)) : Pred G R :=
  fun _ x f => LowAll x 0 → Emit (ofFinite Q) ⟨fun a => p (f a), trivial⟩ x e.state

inductive Built : Pred G R → Prop where
  | nil : Built (fun _ _ _ => True)
  | test {Q : Type} [AddCommGroup Q] [Finite Q] (p : R →+ Q) (e : Em G (ofFinite Q)) :
      Built (rawTest p e)
  | pair {P P'} : Built P → Built P' → Built (fun A x f => P A x f ∧ P' A x f)

end Echo

structure Echo (G : Geo finiteKit) (R : Type) [AddCommGroup R] where
  /-- x emits f. Vacuous unless x has lower cap 0. -/
  Reads : {A : Lab finiteKit} → State G A → (A → R) → Prop
  built : Echo.Built (@Reads)

namespace Echo

variable {G : Geo finiteKit} {R S T : Type} [AddCommGroup R] [AddCommGroup S] [AddCommGroup T]
variable {Q : Type} [AddCommGroup Q] [Finite Q]
variable {A : Lab finiteKit} {x : State G A} {f : A → R}

@[ext]
lemma ext {P P' : Echo G R}
    (h : ∀ A (x : State G A) f, P.Reads x f ↔ P'.Reads x f) :
    P = P' := by
  obtain ⟨P,hP⟩ := P
  obtain ⟨P',hP'⟩ := P'
  have : @P = @P' := by
    funext A x f
    exact propext (h A x f)
  cases this; rfl

instance : SemilatticeSup (Echo G R) where
  le P P' := ∀ ⦃A x f⦄, @Reads G R _ P' A x f → P.Reads x f
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ r := h (h' r)
  le_antisymm _ _ h h' := ext fun _ _ _ => ⟨fun r => h' r, fun r => h r⟩
  sup P P' := ⟨fun x f => P.Reads x f ∧ P'.Reads x f, .pair P.built P'.built⟩
  le_sup_left _ _ _ _ _ r := r.1
  le_sup_right _ _ _ _ _ r := r.2
  sup_le _ _ _ h h' _ _ _ r := ⟨h r, h' r⟩

lemma le_def {P P' : Echo G R} :
    P ≤ P' ↔ ∀ ⦃A⦄ ⦃x : State G A⦄ ⦃f⦄, P'.Reads x f → P.Reads x f := .rfl

lemma Reads.mono {P P' : Echo G R} (r : P'.Reads x f) (h : P ≤ P') : P.Reads x f := h r

instance : OrderBot (Echo G R) where
  bot := ⟨fun _ _ => True,.nil⟩
  bot_le _ _ _ _ _ := True.intro

instance : Inhabited (Echo G R) := ⟨⊥⟩

@[simp] lemma reads_bot : Reads ⊥ x f := True.intro

@[simp] lemma reads_sup {P P' : Echo G R} :
    (P ⊔ P').Reads x f ↔ P.Reads x f ∧ P'.Reads x f := .rfl

/-- Echo specified on a finite alphabet. -/
def test (p : R →+ Q) (e : Em G (ofFinite Q)) : Echo G R :=
  ⟨fun {A} => rawTest p e A, .test p e⟩

lemma reads_test {p : R →+ Q} {e : Em G (ofFinite Q)} :
    (test p e).Reads x f ↔
      (LowAll x 0 → Emit (ofFinite Q) ⟨fun a => p (f a), trivial⟩ x e.state) := .rfl

/-- Read the whole quotient at temperature t. -/
def tap (G : Geo finiteKit) (p : R →+ Q) (t : ℝ) := test p (Em.c G _ t)

lemma reads_tap {p : R →+ Q} {t : ℝ} :
    (tap G p t).Reads x f ↔
      (LowAll x 0 → Low (ofFinite Q) ⟨fun a => p (f a), trivial⟩ x t) := .rfl

@[elab_as_elim]
theorem induct {motive : Echo G R → Prop}
    (nil : motive ⊥)
    (pair : ∀ {P P'}, motive P → motive P' → motive (P ⊔ P'))
    (test : ∀ {Q : Type} [AddCommGroup Q] [Finite Q] (p : R →+ Q) (e : Em G (ofFinite Q)),
      motive (test p e))
    (P : Echo G R) : motive P := by
  obtain ⟨P,h⟩ := P
  induction h with
  | nil => exact nil
  | @pair P P' h h' ih ih' => exact pair ih ih'
  | test p e => exact test p e

lemma reads_of_not_low {P : Echo G R} (h : ¬LowAll x 0) : P.Reads x f := by
  induction P using induct with
  | nil => trivial
  | pair a b => exact ⟨a,b⟩
  | test => exact fun hx => (h hx).elim

lemma le_of_reads {P P' : Echo G R}
    (h : ∀ {A} (x : State G A) f, LowAll x 0 → P'.Reads x f → P.Reads x f) : P ≤ P' := by
  intro A x f r
  by_cases hx : LowAll x 0
  · exact h x f hx r
  exact reads_of_not_low hx

@[simp]
lemma tap_zero (p : R →+ Q) : tap G p 0 = ⊥ :=
  bot_unique fun _ _ _ _r hx => hx _ _

lemma Built.pre (p : R →+ S) {P : Pred G S} (h : Built P) :
    Built (fun A x f => P A x (fun a => p (f a))) := by
  induction h with
  | nil => exact .nil
  | test q e => exact Built.test (q.comp p) e
  | pair _ _ a b => exact .pair a b

/-- Precompose along an additive map. -/
def pull (p : R →+ S) (P : Echo G S) : Echo G R :=
  ⟨_, P.built.pre p⟩

@[simp] lemma reads_pull {p : R →+ S} {P : Echo G S} :
    (P.pull p).Reads x f ↔ P.Reads x (fun a => p (f a)) := .rfl

@[simp] lemma pull_bot (p : R →+ S) : pull (G := G) p ⊥ = ⊥ := rfl
@[simp] lemma pull_sup (p : R →+ S) (P P' : Echo G S) :
    (P ⊔ P').pull p = P.pull p ⊔ P'.pull p := rfl

lemma pull_test (p : R →+ S) (q : S →+ Q) (e : Em G (ofFinite Q)) :
    (test q e).pull p = test (q.comp p) e := rfl

lemma pull_tap (p : R →+ S) (q : S →+ Q) (t : ℝ) :
    (tap G q t).pull p = tap G (q.comp p) t := rfl

@[simp] lemma pull_id (P : Echo G R) : P.pull (.id _) = P := rfl

lemma pull_comp (q : S →+ T) (p : R →+ S) (P : Echo G T) :
    P.pull (q.comp p) = (P.pull q).pull p := rfl

lemma pull_mono (p : R →+ S) : Monotone (pull (G := G) p) :=
  fun _ _ h _ _ _ r => h r

lemma pull_le_iff {p : R →+ S} (hp : Function.Surjective p) {P P' : Echo G S} :
    P.pull p ≤ P'.pull p ↔ P ≤ P' := by
  refine ⟨?_, fun h => pull_mono p h⟩
  intro h A x f
  choose g hg using fun a => hp (f a)
  rw [← funext hg, ← reads_pull, ← reads_pull]
  exact fun r => h r

/-! ## Presentations -/

/-- Exact presentation: a nonnegative emitter on a quotient. -/
structure Rep (P : Echo G R) (p : R →+ Q) (e : Em G (ofFinite Q)) : Prop where
  surj : Function.Surjective p
  pos : Em.c G _ 0 ≤ e
  eqn : test p e = P

/-- p suffices to represent P exactly. -/
def Fits (P : Echo G R) (p : R →+ Q) : Prop := ∃ e, P.Rep p e

/-- Canonical representative on p (unspecified if none). -/
def view (P : Echo G R) (p : R →+ Q) : Em G (ofFinite Q) :=
  Classical.epsilon (P.Rep p)

variable {P : Echo G R} {p : R →+ Q} {e : Em G (ofFinite Q)}

lemma Rep.fits (r : P.Rep p e) : P.Fits p := ⟨_, r⟩
lemma Fits.rep (h : P.Fits p) : P.Rep p (P.view p) := Classical.epsilon_spec h

lemma Rep.reads_iff (r : P.Rep p e) (hx : LowAll x 0) :
    P.Reads x f ↔ Emit (ofFinite Q) ⟨fun a => p (f a), trivial⟩ x e.state := by
  rw [← r.eqn, reads_test, imp_iff_right hx]

lemma rep_tap (hp : Function.Surjective p) {t : ℝ} (ht : 0 ≤ t) :
    (tap G p t).Rep p (Em.c G _ t) := ⟨hp, Em.c_le_c G _ ht, rfl⟩

lemma rep_bot (hp : Function.Surjective p) :
    Rep ⊥ p (Em.c G _ 0) :=
  tap_zero (G := G) p ▸ rep_tap hp le_rfl

lemma Rep.pull (r : P.Rep p e) {q : S →+ R} (hq : Function.Surjective q) :
    (P.pull q).Rep (p.comp q) e :=
  ⟨r.surj.comp hq, r.pos, congrArg (Echo.pull q) r.eqn⟩

/-- Data of a presentation. -/
structure Display (G : Geo finiteKit) (R : Type) [AddCommGroup R] where
  carrier : Type
  [group : AddCommGroup carrier]
  [finite : Finite carrier]
  map : R →+ carrier
  e : Em G (ofFinite carrier)
attribute [instance] Display.group Display.finite

instance : Nonempty (Display G R) :=
  ⟨{ carrier := Unit
     map := 0
     e := .c G _ 0 }⟩

/-- Chosen exact presentation. -/
def display (P : Echo G R) : Display G R :=
  Classical.epsilon fun d => P.Rep d.map d.e

lemma display_rep_of (r : P.Rep p e) : P.Rep P.display.map P.display.e :=
  Classical.epsilon_spec (p := fun d : Display G R => P.Rep d.map d.e)
    ⟨{ carrier := Q, map := p, e := e }, r⟩

/-- Emitter length. -/
def len (P : Echo G R) : ℝ := lon P.display.e.state
/-- Emitter squared norm. -/
def sq (P : Echo G R) : ℝ := dist P.display.e.state 0 ^ 2

/-! ## Vertical cuts -/

/-- P is bounded above by temperature t (and t≥0). -/
def Bound (P : Echo G R) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ ⦃A⦄ ⦃x : State G A⦄ ⦃f⦄, LowAll x t → P.Reads x f

lemma bound_tap (p : R →+ Q) {t : ℝ} (ht : 0 ≤ t) : (tap G p t).Bound t :=
  ⟨ht, fun _ _ _ h _ => h _ _⟩

lemma bound_bot {t : ℝ} (ht : 0 ≤ t) : Bound (⊥ : Echo G R) t :=
  ⟨ht, fun _ _ _ _ => reads_bot⟩

lemma Bound.mono {P' : Echo G R} {t : ℝ} (h : P.Bound t) (le : P' ≤ P) : P'.Bound t :=
  ⟨h.1, fun _ _ _ l => le (h.2 l)⟩

lemma Bound.sup {P' : Echo G R} {t : ℝ} (h : P.Bound t) (h' : P'.Bound t) :
    (P ⊔ P').Bound t :=
  ⟨h.1, fun _ _ _ l => ⟨h.2 l,h'.2 l⟩⟩

lemma Bound.pull {t : ℝ} (h : P.Bound t) (p : S →+ R) : (P.pull p).Bound t :=
  ⟨h.1, fun _ _ _ l => h.2 l⟩

lemma bound_zero : P.Bound 0 ↔ P = ⊥ :=
  ⟨fun h => bot_unique (le_of_reads fun _ _ l _ => h.2 l), (· ▸ bound_bot le_rfl)⟩

/-- Trim to lower part of width t≥0. -/
def trim (t : ℝ) (P : Echo G R) : Echo G R :=
  Classical.epsilon (IsGreatest {P' | P' ≤ P ∧ P'.Bound (max 0 t)})

/-- Upper part after discarding width t≥0. -/
def drop (t : ℝ) (P : Echo G R) : Echo G R :=
  Classical.epsilon fun P' => ∀ A (x : State G A) f, LowAll x 0 →
    (P'.Reads x f ↔ P.Reads (warm x (max 0 t)) f)

end Echo
end OAI.NumberTheory.Langlands.WeightMonodromy
