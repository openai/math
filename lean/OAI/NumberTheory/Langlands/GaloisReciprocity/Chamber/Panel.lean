module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Deck
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tray
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid

/-!
# Marker velocity algebra on row modules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Tray Table

/-! Same fibers imply also the same write orbits if one port is performed via the other. -/

lemma Thermal.tag_sub {A B C : Alphabet} {S : Static} (T : Thermal S)
    (r : Port A B) (q : Port B C)
    (h : ∀ x y, (r.trans q).get x = (r.trans q).get y → q.get x = q.get y)
    (t) : T.tag (r.trans q) t = T.tag q t := by
  have put (x y) : (r.trans q).put x ((r.trans q).get y) = q.put x (q.get y) := by
    have e := h _ _ ((r.trans q).get_put x ((r.trans q).get y))
    rw [Port.put_trans, q.get_put] at e
    rw [Port.put_trans, e]
  rcases le_total 0 t with ht|ht
  · exact T.tag_fibers _ _ ht (fun x y => ⟨h x y, congrArg r.get⟩)
  exact T.tag_orbits _ _ ht (fun x y => by rw [put])

section

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]
  {b : Rig U R ι}

lemma Rig.Pick.Sub.tag {p q : b.Pick} (e : p.Sub q)
    (h : ∀ i s x y, p.Same i s x y → q.Same i s x y) (t) :
    p.tag t = q.tag t := by
  funext i s
  obtain ⟨r,f⟩ := e i s
  simp only [Pick.tag, f]
  apply Thermal.tag_sub
  simpa only [Pick.Same, f] using h i s

end

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite R] [Fintype ι]
  (b : Rig U R ι)

local notation "RowSeg" => Submodule R (ι → R)

namespace Rig

def panel (A : RowSeg) := b.deck (port A)

lemma panel_sub {A : RowSeg} {s} (h : A ≤ zone s) :
    (b.panel A).Sub (b.axes s) :=
  b.sub_deck_axes (inside h)

lemma tag_panel_zone (s) (t) : (b.panel (zone s)).tag t = (b.axes s).tag t := by
  apply (b.panel_sub le_rfl).tag
  intro i j x y h
  have e (l) := (read_zone_iff s).mp ((b.same_deck _ _ _ _ _).mp h l)
  change ((b i).g.axes s).get x.2 = ((b i).g.axes s).get y.2
  funext k
  rw [DigitPack.axes, Port.get_slots, Port.get_slots]
  exact (b i).g.enc.injective (funext fun l => e l k k.2)

omit [Finite R] in
lemma tag_axes_singleton [DecidableEq ι] (j : ι) (t) :
    (b.axes {j}).tag t = (b.coord j).tag t := by
  have s : (b.coord j).Sub (b.axes {j}) := by
    intro i _
    obtain ⟨p,h⟩ := Port.inside_coord (a:=fun _ => (b i).g.Solo) (Set.mem_singleton j)
    exact ⟨p, by simp [coord, axes, front, DigitPack.coord_eq, h, DigitPack.axes, Port.trans_assoc]⟩
  symm
  apply s.tag
  intro i _ x y h
  change x.2 j = y.2 j at h
  change ((b i).g.axes _).get x.2 = ((b i).g.axes _).get y.2
  funext k
  rw [DigitPack.axes, Port.get_slots, Port.get_slots, Set.mem_singleton_iff.mp k.2, h]

lemma apart_panel {A B : RowSeg} (s) (a : A ≤ zone s) (c : B ≤ zone sᶜ) :
    (b.panel A).Apart (b.panel B) :=
  b.apart_deck ((inside a).apart (inside c) disjoint_compl_right)

end Rig

namespace Voice

variable {b}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

lemma read_panel_zone (V : Voice b L) (s) (t) :
    V.read (b.panel (zone s)) t = V.read (b.axes s) t := by
  unfold read; rw [b.tag_panel_zone]

omit [Finite R] in
lemma read_axes_singleton [DecidableEq ι] (V : Voice b L) (j) (t) :
    V.read (b.axes {j}) t = V.read (b.coord j) t := by
  unfold read; rw [b.tag_axes_singleton]

namespace Tuned

variable {r : ℝ} (h : V.Tuned r)
include h

lemma key_axes_singleton [DecidableEq ι] (j : ι) :
    (h.axes {j}).key = (h.coord j).key :=
  Biscore.ext (V.read_axes_singleton ..) (V.read_axes_singleton ..)

variable [Nontrivial R]

lemma panel (A : RowSeg) : V.Sworn (b.panel A) (nlen R A) := by
  unfold nlen
  rw [← quot_card h.dual]
  exact h.deck (port A)

lemma key_panel_zone (s) :
    (h.panel (zone s)).key = (h.axes s).key :=
  Biscore.ext (V.read_panel_zone ..) (V.read_panel_zone ..)

/-- Uncross the row modules, via splitting off a residual score. -/
lemma modular (A B : RowSeg) :
    V.read (b.panel A) 1 + V.read (b.panel B) 1 =
    V.read (b.panel (A ⊔ B)) 1 + V.read (b.panel (A ⊓ B)) 1 := by
  obtain ⟨Y,p,hB,hI,eA,eS⟩ := exists_residual h.dual A B
  have a := (h.deck p).respects_off (h.panel (A ⊓ B)) (b.off_deck hI)
  have c := (h.deck p).respects_off (h.panel B) (b.off_deck hB)
  have g {C E : RowSeg} (o : (port C).Off p)
      (j : ∀ x y, Tray.read E x = Tray.read E y ↔
        Tray.read C x = Tray.read C y ∧ p.get x = p.get y) :
      V.read (b.panel E) 1 = V.read (b.panel C) 1 + V.read (b.deck p) 1 := by
    apply (h.deck p).joint (h.panel C) (b.off_deck o)
    intro i s x y
    simp only [Rig.panel, b.same_deck, ← forall_and]
    exact forall_congr' fun _ => j ..
  rw [g hI eA, g hB eS]
  exact (a.transfer c).trans (by rw [add_comm (h.deck p).key.pos, add_comm, Sworn.pos])

end Tuned
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
