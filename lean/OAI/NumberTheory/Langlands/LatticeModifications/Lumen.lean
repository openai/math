
module

public import OAI.NumberTheory.Langlands.LatticeModifications.CubeIssue
public import OAI.NumberTheory.Langlands.LatticeModifications.WageCore
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Blend
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Rotor receipts on a lamp

A voucher (`Rated`) for reading an exact trim on a palet, allowing an
additional cylinder. Used to transport primitive dominance hypotheses.
This is possessed by:

* any reading through a passive column (for the column's range)
* any mirror receipt (the extra color and ink conditions will not matter here).

`PIT.LumenKit` includes

* dominance at a lamp for all inputs, even outside a chosen market
* freeness criterion for cuts
* calculation of rectangle through passive covers

under richness and powering.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Palet

variable {N C : Ac} [Tensor N] [Abel C] [Measured C]
variable (G : Palet N C) {X Y Z E F P : N}

/-- Voucher through a single passive column. -/
def Checked (E : N) (S : G.Cut (Y ⊗ₒ E)) (x : Spigot Y) :=
  ∃ P, ∃ p : Mor P (Y ⊗ₒ E), G.map p ⊤ = S ∧ G.Reads E p x

/-- Voucher through a passive column (possibly after another battery). -/
def Rated (E : N) (S : G.Cut (Y ⊗ₒ E)) (x : Spigot Y) :=
  G.rank E = 1 ∧ (G.Checked E S x ∨
    ∃ F, G.rank F = 1 ∧ G.Checked (E ⊗ₒ F) (G.swell S F) x)

/-- Freeness criterion. -/
def Wrapped (S : G.Cut Y) :=
  ∃ E P, G.rank E = 1 ∧ ∃ p : Mor P (Y ⊗ₒ E), G.map p ⊤ = G.wr S E

variable {G} {S : G.Cut (Y ⊗ₒ E)} {x : Spigot Y}

theorem Reads.rated {p : Mor P (Y ⊗ₒ E)} (h : G.Reads E p x) (he : G.rank E = 1) :
    G.Rated E (G.map p ⊤) x :=
  ⟨he, .inl ⟨_, _, rfl, h⟩⟩

theorem Checked.dives (h : G.Checked E S x) : G.Dives E S x := by
  obtain ⟨_, _, rfl, h⟩ := h
  exact h.dives

theorem Rated.dives (h : G.Rated E S x) : G.Dives E S x := by
  rcases h.2 with h'|⟨_, hf, h'⟩
  · exact h'.dives
  · exact h'.dives.drop hf

end Palet

namespace Mirror

variable {N C : Ac} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {L : Shop G} {Y E : N} {S : G.Cut (Y ⊗ₒ E)}
variable {x : Spigot Y}

theorem Shop.Receipt.rated (h : L.Receipt E S x) :
    G.Rated E S x := by
  obtain ⟨_, _, hf, _, _, e, t⟩ := h.voucher
  exact ⟨h.rank, .inr ⟨_, hf, _, _, by rw [G.map_seq, e]; rfl, t⟩⟩

theorem Shop.wrapped (r : L.Ready) {A : G.Cut Y} (ha : L.sal A) : G.Wrapped A := by
  obtain ⟨E, P, h, p, _, hp⟩ := r.covers ha
  exact ⟨E, P, h, p, hp⟩

end Mirror
namespace Mirror.Depot

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable {G : Palet N C} {D : Depot G}
variable {Y P E : N} {S : G.Cut (Y ⊗ₒ E)} {x : Spigot Y}

theorem Receipt.rated (h : D.Receipt E S x) :
    G.Rated E S x := by
  obtain ⟨F, P, hf, p, _, e, w, hw, T, ht, i, j, t⟩ := h.ink.voucher
  let q := p ≫ₐ (tAssoc ..).hom
  let u := D.ink.incl.map w.val
  let x' : Spigot (D.ink.incl P) := ⟨D.ink.incl w.carrier, u⟩
  refine ⟨h.ink.rank, .inr ⟨D.ink.incl F, hf, D.ink.incl P, D.ink.incl.map q, ?_,
    ⟨x', ⟨?_, hw.rank⟩, D.ink.incl T, ht,
      D.ink.incl.iso i, D.ink.incl.iso j, ?_⟩⟩⟩
  · change D.g.map (p ≫ₐ _) ⊤ = _
    erw [D.g.map_seq, e]; rfl
  · dsimp only [x']
    rw [← Mor.seq_aid u]
    exact hw.hot.map D.ink.inclT.toSTFun
  · exact congrArg (D.ink.incl.map ·) t

theorem wrapped (r : D.Ready) {A : G.Cut Y} (ha : D.sal A) : G.Wrapped A := by
  obtain ⟨E, P, h, p, hp⟩ := Shop.wrapped (Y := D.ink.of Y) r ha
  exact ⟨_, _, h, D.ink.incl.map p, hp⟩
end Mirror.Depot

namespace PIT

namespace Lamp

variable {B : Bench} {p : Lamp B} (l : p.Lit)

/-- Dominance and freeness for a lamp. -/
structure Lumen : Prop where
  beats {Y E : B.N} {S : l.palet.Cut (Y ⊗ₒ E)} {x x' : Spigot Y} :
    l.palet.Rated E S x → l.palet.Dives E S x' → l.palet.Beats x x'
  free {Y : B.N} {A : l.palet.Cut Y} : l.palet.Wrapped A → p.Free A
  rectangle {X Y E P : B.N} {A : l.palet.Cut X} {B' : l.palet.Cut Y} (f : Mor P (Y ⊗ₒ E)) :
    l.palet.Wrapped A →
    l.palet.map f ⊤ = l.palet.wr B' E →
    l.palet.map (tAssoc X Y E).hom (l.palet.wr (p.rectangle A B') E) =
      l.palet.map (X ◁ₐ f) (l.palet.wr A P)

end Lamp

class LumenKit : Prop where
  lumen {B : Bench} {p : Lamp B} (l : p.Lit) :
    p.eye.Rich → p.eye.Power → Lamp.Lumen l

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
