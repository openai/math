module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Scores

/-!
# Panel readout
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

variable {A : I → Heart} {X Y : Month U A}

/-- Eventual isos with specified label at years satisfying a condition. -/
structure Sequence (X Y : Month U A) where
  ok : I → Prop
  often : ∀ᶠ i in U.f, ok i
  val (i) : ok i → IsoA (X.val i) (Y.val i)

namespace Sequence

variable (s : Sequence X Y)

private lemma has_iso : ∃ e : X ≅ Y, ∀ᶠ i in U.f,
    ∃ h : s.ok i, ink e.hom i = (s.val i h).hom := by
  classical
  let f i := if h : s.ok i then (s.val i h).hom else 0
  let g i := if h : s.ok i then (s.val i h).inv else 0
  refine ⟨⟨jot _ _ f,jot _ _ g,?_,?_⟩,?_⟩
  rotate_left 2
  · filter_upwards [s.often,ink_jot X Y f] with i h e
    exact ⟨h,e.trans (dite_eq_left h)⟩
  · apply Month.ext
    filter_upwards [ink_comp (jot X Y f) (jot Y X g),ink_jot X Y f,ink_jot Y X g,
      s.often,ink_id X] with i a b c h d
    rw [a,b,c,d]
    simp [f,g,h]
  · apply Month.ext
    filter_upwards [ink_comp (jot Y X g) (jot X Y f),ink_jot Y X g,ink_jot X Y f,
      s.often,ink_id Y] with i a b c h d
    rw [a,b,c,d]
    simp [f,g,h]

@[no_expose] def clasp := s.has_iso.choose

theorem bind : ∀ᶠ i in U.f,
    ∃ h : s.ok i, ink s.clasp.hom i = (s.val i h).hom :=
  s.has_iso.choose_spec

theorem square {X' Y'} (t : Sequence X' Y') {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : ∀ᶠ i in U.f, ∀ p q, ink f i ≫ₐ (t.val i q).hom = (s.val i p).hom ≫ₐ ink g i) :
    f ≫ t.clasp.hom = s.clasp.hom ≫ g := by
  apply Month.ext
  filter_upwards [ink_comp f t.clasp.hom,ink_comp s.clasp.hom g,s.bind,t.bind,h]
    with i a b c d e
  obtain ⟨p,c⟩ := c
  obtain ⟨q,d⟩ := d
  rw [a,b,c,d]; exact e _ _

end Sequence

lemma ink_fire {x y} (f : Link v x y) :
    ∀ᶠ i in U.f, ink (fire U f) i = (f i).eval := ink_jot ..

namespace Link
variable {p q : Post M}

abbrev wl (f : Link v p q) (x : Post M) : Link v (x.mul p) (x.mul q) :=
  fun i => (f i).wl (x i)
abbrev wr (f : Link v p q) (x : Post M) : Link v (p.mul x) (q.mul x) :=
  fun i => (f i).wr (x i)
end Link

namespace Album

variable (a : Album U v) {p q x y : Post M}

def panel (h : a.Staked x) (p : Post M) :
    Sequence ((read (a.look x)).obj (a.page p)) (peek U v (p.mul x)) where
  ok i := (a.s i).Funded (x i)
  often := h.funded
  val i u := frame (a.s i) (a.t i) u (p i)

abbrev drift (f : Link v p q) : Link v p q :=
  fun i => surf (v.lamp i).eye.store (a.move i) (f i)

theorem panel_slot (h : a.Staked x) (f : Link v p q) :
    (read (a.look x)).map (a.draw f) ≫ (a.panel h q).clasp.hom =
    (a.panel h p).clasp.hom ≫ fire U ((a.drift f).wr x) := by
  apply Sequence.square
  filter_upwards [ink_read (a.look x) (a.draw f),a.ink_draw f,
    ink_fire (U := U) ((a.drift f).wr x)] with i b c d
  rw [b,c,d]
  intro u _
  exact frame_nat (a.s i) (a.t i) u (f i)

def Tack (f : Link v x y) : Prop :=
  ∀ᶠ i in U.f, Slides (a.move i) (f i)

variable [GenerationAPI]

abbrev hit (f : Link v x y) : Cue (a.look x) (a.look y) :=
  fun i => slide (a.s i) (a.t i) (f i)

theorem panel_scene (h : a.Staked x) (k : a.Staked y)
    {f : Link v x y} (t : a.Tack f) (p) :
    (wave (a.hit f)).app (a.page p) ≫ (a.panel k p).clasp.hom =
    (a.panel h p).clasp.hom ≫ fire U (f.wl p) := by
  apply Sequence.square
  filter_upwards [ink_wave (a.hit f) (a.page p),t,
    ink_fire (U := U) (f.wl p)] with i b c d
  rw [b,d]
  intro m n
  exact slide_spec (t := a.t i) m n c (p i)

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
