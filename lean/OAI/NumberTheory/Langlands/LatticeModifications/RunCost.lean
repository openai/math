module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Salary
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Single- and multi-edge cube tests

Passive routing costs through a mixer.

* Single edge: exactly price of original spigot.
* Differential: a board test. In particular dominated under price
  dominance on original spigots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Mirror Cube
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {X Y Z : N}

namespace Palet
open RotorSet
variable (G : Palet N C) (A : G.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : G.Cut Z)

lemma fee_carry (x y : Spigot Y) (e : IsoA x.carrier y.carrier)
    (h : Carries e.hom x.val y.val) : G.fee x A f B = G.fee y A f B := by
  apply (G.wl_wr A e.hom_isIso).cost (G.wl_wr B e.hom_isIso)
  simp only [plug]
  rw [← raₐ% wl_seq, h]
  strings

def burst (x : Spigot Y) (D : N) : Spigot Y := ⟨_, Mixer.last x.val D⟩

lemma fee_burst (x : Spigot Y) (D : N) :
    G.fee (burst x D) A f B = G.fee x A f B * G.rank D := by
  symm
  rw [fee, ← cost_wr]
  have e := (tBraid x.carrier D).hom_isIso
  apply ((G.assoc_wr_wr A x.carrier D).seq (G.wl_wr A e)).cost
    ((G.assoc_wr_wr B x.carrier D).seq (G.wl_wr B e))
  simp only [plug,burst,Mixer.last,carry,pad]
  strings

end Palet

namespace Mirror.Mixer
open Palet

variable {G : Palet N C}

lemma Runs.cost {α : Type} {P : α → N} {r : Mixer P} {x : ∀ j, Spigot (P j)}
    (h : r.Runs G.rank x) (j) (A : G.Cut X) (f : Mor (X ⊗ₒ P j) Z) (B : G.Cut Z) :
    G.cost (G.wr A _) (plug (r.send j) f) (G.wr B _) = G.fee (x j) A f B := by
  obtain ⟨D,e,he,-⟩ := h.split j
  have a : G.rank D = 1 := by
    have := h.one
    rwa [G.isRank.iso e,G.isRank.tensor,h.single,mul_one] at this
  change G.fee ⟨_,r.send j⟩ A f B = _
  rw [G.fee_carry _ _ _ _ (burst (x j) D) e he, fee_burst, a,mul_one]

end Mirror.Mixer

namespace Mirror

variable {n : ℕ} {P : Fin n → N} {W : Vtx n → N}

variable (f : ∀ s t j, Step s t j → Mor (W s ⊗ₒ P j) (W t))

def clipEdge (r : Mixer P) (s t) (e : Edge s t) : Mor (W s ⊗ₒ r.C) (W t ⊗ₒ r.C) :=
  Palet.plug (r.send _) (f s t _ e.step.choose_spec)

open Classical in
def clip (s t) : BTrace P (W s) (W t) :=
  if e : Edge s t then
    let a := BTrace.step (Y := P) _ (f s t _ e.step.choose_spec)
    if sign s t = 1 then a else .sub .zero a
  else .zero

lemma slot {s t : Vtx n} {j k} (h : Step s t j) (g : Step s t k) : j = k :=
  by_contradiction fun n => h.ne (g.same j n)

lemma clip_step (r : Mixer P) {s t j} (h : Step s t j) :
    clipEdge f r s t h.edge = Palet.plug (r.send j) (f s t j h) := by
  have e := slot h h.edge.step.choose_spec
  -- uniqueness dependent on edge proof
  generalize h.edge = g at *
  subst j
  rfl

lemma eval_clip (r : Mixer P) (s t) :
    (clip f s t).eval r = inc s t (clipEdge f r s t) := by
  by_cases e : Edge s t
  · rw [clip,dite_eq_left e, inc_edge e]
    have x : sign s t = 1 ∨ sign s t = -1 := sq_eq_one_iff.mp ((sq _).trans e.sign_sq)
    rcases x with h|h
    · simp [h,clipEdge,BTrace.eval]
    · simp [h,clipEdge,BTrace.eval]
  · rw [clip,dite_eq_right e,inc_zero e,BTrace.eval]

lemma fits_clip (j : Fin n) (s t) : (clip f s t).Fits j (s j) (t j) := by
  by_cases e : Edge s t
  · rw [clip,dite_eq_left e]
    have h := e.step.choose_spec
    have h' : (BTrace.step (Y := P) _ (f s t _ h)).Fits j (s j) (t j) := by
      rw [BTrace.Fits]
      by_cases he : j = e.step.choose
      · subst j; exact .inl ⟨rfl,h.src,h.tgt⟩
      · exact .inr ⟨Ne.symm he,h.same _ he⟩
    dsimp only
    split
    · exact h'
    · rw [BTrace.Fits,BTrace.Fits]; exact ⟨trivial,h'⟩
  · simp [clip,e,BTrace.Fits]

def clipBoard (k : ℕ) :
    Board P (fun s : Layer n k => W s) (fun t : Layer n (k+1) => W t) :=
  ⟨fun t s => clip f s t⟩

lemma valid_clipBoard (k) : (clipBoard f k).Valid :=
  fun j => ⟨fun s => s.val j,fun t => t.val j,fun t s => fits_clip f j s t⟩

end Mirror

namespace Pillar.Session

variable {I : Type} {Y : Yard} {H : I → Studio} {n : ℕ} {T : Tile Y n}
variable (A : Session H T)

def fields (i : I) s t j h := A.f s t j h i

lemma edge_step (r : A.Mixing) (i : I) {s t j} (h : Step s t j) :
    A.edge r i s t h.edge = Palet.plug ((r i).send j) (A.f s t j h i) :=
  clip_step (A.fields i) _ h

lemma price_board (r : A.Mixing) (k) (p q : Vtx n → Y.Fee) (i : I) :
    A.price r k p q i =
      (clipBoard (A.fields i) k).test (H i).g
        (fun s => A.S s (p s) i) (fun t => A.S t (q t) i) (r i) := by
  unfold clipBoard Board.test
  simp_rw [eval_clip]
  rfl

lemma price_le [BoardKit] (k) (p q : Vtx n → Y.Fee) (i : I)
    {r r' : A.Mixing}
    {x x' : ∀ j, Spigot (A.P j i)}
    (h : (r i).Runs (H i).g.rank x)
    (h' : (r' i).Runs (H i).g.rank x')
    (b : ∀ j, (H i).g.Beats (x j) (x' j)) :
    A.price r' k p q i ≤ A.price r k p q i := by
  rw [price_board,price_board]
  exact BoardKit.test_le (valid_clipBoard _ _) h h' b ..

end Pillar.Session
end OAI.NumberTheory.Langlands.LatticeModifications
