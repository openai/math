module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Leaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Reaping

/-!
# Yard labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

section
variable {N C : Ac.{0}} [Tensor N] {F : AF N C}
variable {A : Active F}
variable {G : Type} [AddCommGroup G] {R : Graded N G}
variable {x y : Atom N G} {p q : Pkt N G}

def speck (f : Ent R A x y) : Mat R A (.single x) (.single y) :=
  fun _ _ => f

lemma speck_id : speck (Ent.id R A x) = .id _ _ _ := by
  apply Mat.ext
  rintro ⟨⟩ ⟨⟩
  rw [Mat.id_same]; rfl

lemma speck_seq {z} (f : Ent R A x y) (g : Ent R A y z) :
    speck (f.seq g) = (speck f).seq (speck g) := by
  apply Mat.ext
  intro i j
  rw [Mat.seq_at]
  exact (Fintype.sum_unique (ι := Unit) (fun _ => f.seq g)).symm

lemma speck_bij : Function.Bijective (speck (R := R) (A := A) (x := x) (y := y)) :=
  ⟨fun _ _ h => congrArg (fun f : Mat R A (.single x) (.single y) => f.at () ()) h,fun f =>
    ⟨f.at () (), Mat.ext (by rintro ⟨⟩ ⟨⟩; rfl)⟩⟩

end

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

variable {p : Grain M.N → Prop} {r : Region M}

abbrev slot (M : Machine I) (x : Grain M.N) : Post M :=
  fun i => Pkt.single (x.atom i)

def quill (U : UFrame I) (v : Viewer M) (r : Region M) (p : Grain M.N → Prop) :
    Letter U v (Yard U v r p) where
  tile x := slot M x.grain
  link f i := speck (Yard.year f i)
  id x := (Yard.year_id x).mono fun _ e => (congrArg speck e).trans speck_id
  comp f g := (Yard.year_comp f g).mono fun _ e => (congrArg speck e).trans (speck_seq _ _)
  add f g := (Yard.year_add f g).mono fun _ e => congrArg speck e

lemma quill_banked {x y : Yard U v r p} (f : x ⟶ y) :
    ∀ᶠ i in U.f, Banked (v.lamp i).eye.store (r i) ((quill _ _ _ _).link f i) :=
  (Yard.safe f).mono fun _ h _ _ => h.room

namespace Album

variable (a : Album U v)

abbrev notes (r p) := a.letter (quill U v r p)

def Free (x : Post M) :=
  ∀ᶠ i in U.f, ∃ g, (a.s i).allowed g ∧ x i = Pkt.atom (-g) (tUnit _)

lemma solid {x} (h : a.Free x) : Solid (a.page x) := by
  filter_upwards [h] with i e
  obtain ⟨g,p,k⟩ := e
  change DG.Db.Lifts ((a.s i).j (x i))
  rw [k]
  exact fun _ q e => ((a.s i).socket g p).lifts q e _

def jotStream (x y : Grain M.N) (i) (f : Stream v x y i) :
    Mor ((a.page (slot M x)).val i) ((a.page (slot M y)).val i) :=
  (a.s i).j.map (speck f)

lemma bij_post {x : Post M} (h : a.Free x) (y : Post M) :
    ∀ᶠ i in U.f, Function.Bijective ((a.s i).j.map (X := x i) (Y := y i)) := by
  filter_upwards [h] with i e
  obtain ⟨g,p,k⟩ := e
  rw [k]; exact ((a.s i).socket g p).full _

variable {x y : Yard U v ⊤ p}

lemma ink_notes (f : x ⟶ y) :
    ∀ᶠ i in U.f, ink ((a.notes ⊤ p).map f) i =
      a.jotStream _ _ _ (Yard.year f i) :=
  a.ink_draw _

lemma notes_bij (h : a.Free (slot M x.grain)) (k : x.Forward y) :
    BijHom (a.notes ⊤ p) x y := by
  have u : ∀ᶠ i in U.f, Function.Bijective (a.jotStream x.grain y.grain i) :=
    (a.bij_post h (slot M y.grain)).mono fun _ e => e.comp speck_bij
  constructor
  · intro f g e
    exact Yard.year_ext (by
      filter_upwards [u,a.ink_notes f,a.ink_notes g] with i b c d
      exact b.1 (by rw [← c,← d,e]))
  · intro f
    classical
    let F i := a.jotStream x.grain y.grain i
    let g i := if e : Function.Surjective (F i) then (e (ink f i)).choose else 0
    let l : x ⟶ y := Yard.hom x y g
      (k.mono (fun _ z => ⟨Stored.supports_top .., fun h => (h z).elim⟩))
    exact ⟨l,Month.ext (by
      have w : ∀ᶠ i in U.f, Yard.year l i = g i := Yard.year_hom ..
      filter_upwards [u,a.ink_notes l,w] with i b c d
      rw [c,d]
      unfold g
      rw [dite_eq_left b.2]
      exact (b.2 (ink f i)).choose_spec)⟩

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
