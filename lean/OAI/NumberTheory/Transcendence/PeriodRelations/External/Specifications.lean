module

public import OAI.NumberTheory.Transcendence.PeriodRelations.External.Basic

/-!
# External specification extraction

Tactic `externalize`: reduces a Solver/Meter theorem to a call of
`CanPT` (`does` becomes task arrow; Meter also adds a cap input).

`externalize_bound`: over Solver, extract additionally one static ℕ bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.External

open Polytime

namespace Bridge

/-- Treat an arrow realizer as a total word function. -/
def app (r : R (wₚ ⇒ₚ wₚ)) (x : PWord) : PWord :=
  ULift.down ((show _ → _ from r) (ULift.up x))

def convert (r : R (wₚ ⇒ₚ wₚ)) (h : Plot _ (fun _ => r)) : Solver where
  run := app r
  quick := h id .identity (fun x => ULift.up x) Quick.identity

def ByPT (G : Solver → Prop) (A : PTask (wₚ ⇒ₚ wₚ)) : Prop :=
  ∀ r h, A.solves r → G (convert r h)

theorem extract {G : Solver → Prop} {A} (h : ByPT G A) (t : CanPT A) : ∃ f, G f := by
  obtain ⟨r, hr, hs⟩ := t
  exact ⟨_, h r hr hs⟩

theorem extractMeter {G : Meter → Prop} {A}
    (h : ByPT (fun s => G ⟨s⟩) A) (t : CanPT A) : ∃ f, G f :=
  (extract h t).elim (fun _ hs => ⟨_, hs⟩)

theorem all {ι : Sort*} {G : Solver → ι → Prop} {A : ι → PTask (wₚ ⇒ₚ wₚ)}
    (h : ∀ i, ByPT (fun s => G s i) (A i)) :
    ByPT (fun s => ∀ i, G s i) (ALLP i, A i) :=
  fun r p hs i => h i r p (hs i)

theorem does (a b : Token) :
    ByPT (fun s => s.does a b) (a ⟶ₚ b) :=
  fun _ _ hs x ha => hs (ULift.up x) ha

-- Need match Meter.does unfolded; use specific lemma.
theorem doesMeter (n : ℕ) (a b : Token) :
    ByPT (fun s => (Meter.mk s).does n a b)
      (ALLP cap, unary cap ⊞ₜ a ⟶ₚ capped cap n b) :=
  all (fun _ => does _ _)

end Bridge

open Bridge

/-- Extract external solver with a successful `CanPT`. -/
scoped macro "externalize" : tactic => `(tactic|
  (
    first | apply extract | apply extractMeter
    · with_reducible repeat first | apply does | apply doesMeter | apply Bridge.all; intro _
  ))

/-- Gives a static lower bound n alongside an output valid for every N ≥ n. -/
def uniformOutput (b : ℕ → Token) : PTask (sₚ ⊗ₚ wₚ) :=
  SOMEP n : ℕ, Static n ∧ₚ (ALLP N, ALLP _ : n ≤ N, b N)

namespace Bridge

abbrev Arr := wₚ ⇒ₚ sₚ ⊗ₚ wₚ

def pairApp (r : R Arr) (x : PWord) : Key × PWord :=
  let (k, y) := (show _ → _ from r) (ULift.up x)
  (k, ULift.down y)

def right (r : R Arr) (h : Plot _ (fun _ => r)) : Solver where
  run x := (pairApp r x).2
  quick := (h id .identity (fun x => ULift.up x) Quick.identity).2

def Upper (r : R Arr) (N : ℕ) : Prop :=
  ∀ (x : PWord) (n : ℕ), (Static n).solves (pairApp r x).1 → n ≤ N

theorem upper (r : R Arr) (h : Plot _ (fun _ => r)) : ∃ N, Upper r N := by
  have hfin : (Set.range (fun x => (pairApp r x).1)).Finite :=
    (h id .identity (fun x => ULift.up x) Quick.identity).1.1
  let key (n : ℕ) : Key := ⟨ULift ℕ, ULift.up n⟩
  have inj : Function.Injective key := by
    intro a b hab
    cases hab
    rfl
  obtain ⟨N, hN⟩ := (hfin.preimage inj.injOn).bddAbove
  exact ⟨N, fun x n hn => hN ⟨x, hn⟩⟩

def ByBound (G : ℕ → Solver → Prop) (A : PTask Arr) : Prop :=
  ∀ r h N, Upper r N → A.solves r → G N (right r h)

theorem extractBound {G : ℕ → Solver → Prop} {A}
    (h : ByBound G A) (t : CanPT A) : ∃ n f, G n f := by
  obtain ⟨r, hr, hs⟩ := t
  obtain ⟨N, hN⟩ := upper r hr
  exact ⟨N, _, h r hr N hN hs⟩

theorem allBound {ι : Sort*} {G : ℕ → Solver → ι → Prop} {A : ι → PTask Arr}
    (h : ∀ i, ByBound (fun n s => G n s i) (A i)) :
    ByBound (fun n s => ∀ i, G n s i) (ALLP i, A i) :=
  fun r p N hN hs i => h i r p N hN (hs i)

theorem doesBound (a : Token) (b : ℕ → Token) :
    ByBound (fun n s => s.does a (b n)) (a ⟶ₚ uniformOutput b) := by
  intro r h N hN hs x ha
  obtain ⟨n, hn, hy⟩ := hs (ULift.up x) ha
  exact hy N (hN x n hn)

end Bridge

/-- For `∃ B : ℕ, ∃ s : Solver, ∀ ..., s.does a (b B)`.
Output a static lower threshold for B + word valid for all larger/equal B. -/
scoped macro "externalize_bound" : tactic => `(tactic|
  (
    apply extractBound
    · with_reducible repeat first | apply doesBound | apply allBound; intro _
  ))

end OAI.NumberTheory.Transcendence.PeriodRelations.External
