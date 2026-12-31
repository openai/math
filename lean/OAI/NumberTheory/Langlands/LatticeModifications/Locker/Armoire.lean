module

public import OAI.NumberTheory.Langlands.LatticeModifications.Locker.Plain
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Parade

/-!
# Locker armoire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Locker

open Filigree Wall Supply KH Filter Moray AG AG.Space
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {c : (g.shape g.base).Center}

variable
  [ChowBM (l.roster Unit).k] [Biv (Space (l.roster Unit).k)]
  [Good (pt (l.roster Unit).k)] [AG.Orientation (l.roster Unit).k]
  [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [ChainOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [TileOrientation (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
  [WTProgram (l.roster Unit)] [ChartChow (l.roster Unit).k]

def Request.Valid : Request c → Prop
  | .bare _ => True
  | .marker z s q => z.Fits s ∧ s.Proper ∧ c.Spec z q

/-- Assumptions for a salon buyer. See also `Parade` for supplied charts and
valid graph expressions. At any given bare mosaic, choose an independent
unmarked treasury (`box`) available even with auxiliary panels.
-/
structure Armoire (g : Rise l Unit) (r : Reservoir) : Prop where
  parade : (g.shape g.base).Parade r
  menu : Menu g
  plain (c : (g.shape g.base).Center) :
    ∃ (k : c.Chronicle), ∃ Y, (box k Y).Valid r ∧ k.Blue

lemma Armoire.salon {r} (h : Armoire g r) (o : Request c) (v : o.Valid) :
    ∃ b X, (o.salon b X).Stock r ∧ (o.salon b X).flare.Festival r := by
  cases o with
  | bare a =>
    let := a
    obtain ⟨k,_,_,f⟩ := h.parade.bare c
    obtain ⟨X,t⟩ := h.menu.bare c
    exact ⟨k,X,t k f.tour f.ready,f⟩
  | marker z s q =>
    obtain ⟨j,f⟩ := h.parade.marker c z s q v.1 v.2.1 v.2.2
    obtain ⟨X,t⟩ := h.menu.marker c s v.2.1
    exact ⟨j,X,t j f.tour f.ready,f⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Locker
