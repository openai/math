module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen

/-!
# Sleeve for a holder

Operational consequences of valid holders, stock and lumen.
Also: strengthened raise interface.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Mirror
open scoped Ac

/-- Receipt control. This bare condition won't require a lamp. -/
def Command {g : Gear} (L : Shelf g.c) {Y : g.N} (x y : Spigot Y) : Prop :=
  ∃ F T, Tenant L F T x ∧ g.c.Dives F T y

/-- Strengthening of `EpisodeKit` (over which this does not have to be iterated). -/
class RaiseKit : Prop where
  raise {I : Type} {U : UFrame I} {g : I → Gear} {L : Shelves g} {X : Wire g}
    {σ : Type} {O : Pillar.Orchard σ} {p : Register U g O.S X} {x b b' w} :
    Weather U O L → p.Promising O L x →
    p.Authorized O L x b w → b ≤ b' → p.crate.Room b' →
      ∃ w', (∀ᶠ i in U.f, Command (L i) (w i) (w' i)) ∧ p.Authorized O L x b' w'

variable {B : Bench} {p : Lamp B}

def ClosedRect (h : Holder p) : Prop :=
  ∀ {X Y : B.N} {A : h.c.Cut X} {D : h.c.Cut Y},
    h.sal A → h.sal D → h.sal (h.g.rectangle A D)

/-- Interface of alignment results. -/
structure Sleeve (h : Holder p) : Prop where
  valid : h.Valid
  stock : Stock (g := h.gear) h.shelf
  alpha : h.alpha h.width = p.τ
  closed : ClosedRect h
  rectangle {X Y : B.N} {A : h.c.Cut X} {D : h.c.Cut Y} :
    h.sal A → h.sal D →
      h.showCut (h.g.rectangle A D) = p.rectangle (h.showCut A) (h.showCut D)
  beats (l : p.Lit) {Y : B.N} {x y : Spigot Y} :
    Command (g := h.gear) h.shelf x y → l.palet.Beats x y
  free {X : B.N} {A : h.c.Cut X} :
    h.sal A → p.Free (h.showCut A)

class SleeveKit : Prop where
  make {B : Bench} {p : Lamp B} {l : p.Lit} {h : Holder p} :
    Lamp.Lumen l → h.Valid → Stock (g := h.gear) h.shelf →
    h.alpha h.width = p.τ → ClosedRect h → Sleeve h

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
