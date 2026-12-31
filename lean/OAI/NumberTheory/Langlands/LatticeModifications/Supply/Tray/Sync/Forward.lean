module

public import OAI.NumberTheory.Langlands.Settlement
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Excess

/-!
# Passing tests across sync
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tray.Sync
open Vacuum

open Finset Filter Dust
open scoped Topology


variable {T T' : Tray} (s : T.Sync T') {N : Ac.{0}} [Tensor N]
include s

lemma lookup_draft (l : ℕ) : (T.lookup l).draft = (T'.lookup l).draft := by
  by_cases h : T.lane l
  · have h' := s.lane.mp h
    trans (T.eraseZoom.lookup l).draft
    · obtain ⟨p,m,rfl⟩ := h
      rw [s.names.lookup m,lookup_eraseZoom s.names m]; rfl
    · rw [s.erase]
      obtain ⟨p,m,rfl⟩ := h'
      rw [lookup_eraseZoom s.names' m,s.names'.lookup m]; rfl
  have h' := s.lane.not.mp h
  have g : (fun t => t ∈ T ∧ t.name = l) = (fun t => t ∈ T' ∧ t.name = l) :=
    funext fun t => propext (iff_of_false (fun e => h ⟨t,e⟩) (fun e => h' ⟨t,e⟩))
  unfold Tray.lookup; rw [g]

lemma base : T.base = T'.base := by
  funext A
  simp only [Tray.base,s.lookup_draft]

lemma dust : T.dust = T'.dust := by
  funext A
  simp only [Tray.dust,s.lookup_draft]

lemma cell : T.cell = T'.cell := by unfold Tray.cell; rw [s.base,s.dust]

lemma col (b : Book N Badge) (r : Book N Badges) :
    T.colBook b r = T'.colBook b r := by
  simp only [Tray.colBook,s.base,s.dust]

lemma book (w : Weave N Badge) :
    T.weaveBook w = T'.weaveBook w := by
  let mk (B : Tokens → Badges) (G : Tokens → Finset Badges)
      (e : B ∅ = ∅) (f : G ∅ = ∅) : Book N Token :=
    let z := ((w.b.pull B e).tensor (w.r.book.pull G f)).copies G
    let d : Tokens → Cell Badge := fun A => ⟨B A,G A⟩
    ⟨fun A => w.v (d A),z.unit.seq (w.retract (d ∅)),fun A C D => w.mult (d A) (d C) (d D)⟩
  change mk T.base T.dust T.base_empty T.dust_empty =
    mk T'.base T'.dust T'.base_empty T'.dust_empty
  simp only [s.base,s.dust]

variable {σ : Scale} {F : Face} {c : Cost N} {R M ε d η : ℝ} {n : ℕ}

lemma slim {w : Weave N Badge} (h : Slim T F σ c w R M ε) :
    Slim T' F σ c w R M ε := by
  intro _ _ a
  simpa only [s.cell] using h _ _ (s.symm.testWord a)

lemma bank {b : Bank} {A m} (a : TestWord F T.kit R A m) (k : b.Fits T.kit A m) :
    b.Fits T'.kit A m :=
  ⟨k.1,k.2.1,s.before (k.2.1.trans a.valid) (a.marked.subset.trans a.valid) k.2.2⟩

lemma checks {v} {b : Book N Token} (h : Checks T.kit F σ b c v R ε d η n) :
    Checks T'.kit F σ b c v R ε d η n where
  rank a := h.rank (s.symm.testWord a)
  insert a x u e := by
    intro _ _
    exact h.insert (s.symm.testWord a) (s.symm.box x) u
      (s.symm.before x.valid (a.marked.subset.trans a.valid) e)
  trim a x u e := h.trim (s.symm.testWord a) (s.symm.testWord x) u
      (s.symm.before x.valid (a.marked.subset.trans a.valid) e)
  bank a x p u m b f e := h.bank (s.symm.box a) (s.symm.testWord x) p u m b
    (s.symm.bank x f) (s.symm.before a.valid (f.2.1.trans x.valid) e)
  ratio a m b f := h.ratio (s.symm.testWord a) m b (s.symm.bank a f)

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Tray.Sync

