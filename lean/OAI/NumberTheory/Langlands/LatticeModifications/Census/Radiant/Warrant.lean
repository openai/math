module

public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Hot

/-!
# Lighting a warrant
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant

open Campaign Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {B : Type} [Fintype B] [DecidableEq B] {g : Rise l B}
  {D : Diadem g} {k : Crown D} {y : ℕ → S.QuakeShape} {Z : Finset ℕ}
  {I : Type*} {U : UFrame I} {r : Station I l y}
  {a : Badges} {P : Reserve} {v : Viewport U}
  {A : Type*} [Lattice A] [Ranked A] [Lowers A] [OrderBot A]
  {E : Surface (U.Sky (r.poses a)) A}
  {c : Census} (h : c.Radiant) (hk : c.accept k)
  (X : D.Rig) (hx : k.on X) (G : g.Guard y Z) (hv : G.view.Views a.slots)
  (fit : D.Fits (G.tags r.v0))

include h hk fit

lemma warrant (hot : r.Hot U a P v E) :
    (k.lamp X (G.tags r.v0)).Warrant r a v E (G.watcher r.v) hv
      (k.price X hx (g.split (G.fresco r.s0 r.x P a))) := by
  refine ⟨h.proper hk fit X, ?_⟩
  obtain ⟨f, pass, match_⟩ := h.lens hk X hx G r.v0 r.s0 r.x P a fit
    (fun i => hot.valid.legal _ (hv.mem i))
  exact ⟨f,pass,hot.vital (G.sees _) match_⟩

lemma longWarrant (hot : r.Uncapped U a P v E)
    (unary : a.slots.card = 1) :
    (k.lamp X (G.tags r.v0)).LongWarrant r a v E (G.watcher r.v) hv
      (k.price X hx (g.split (G.fresco r.s0 r.x P a))) := by
  refine ⟨h.proper hk fit X, h.long hk fit X, ?_⟩
  obtain ⟨f, pass, match_⟩ := h.lens hk X hx G r.v0 r.s0 r.x P a fit
    (fun i => hot.valid.legal _ (hv.mem i))
  exact ⟨f,pass,hot.vital (G.sees _) match_ unary⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant
