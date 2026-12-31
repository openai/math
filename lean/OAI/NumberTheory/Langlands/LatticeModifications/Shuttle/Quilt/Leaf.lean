module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt.Staff

/-!
# Labels and leaves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt



open scoped Ac

open Filter Topology Supply PIT Matches Month _root_.CategoryTheory

variable {I : Type} {M : Machine I} {U : UFrame I} {v : Viewer M}

structure Letter (U : UFrame I) (v : Viewer M) (C : Type) [Category.{0} C] [Preadditive C] where
  tile : C → Post M
  link {x y} : (x ⟶ y) → Link v (tile x) (tile y)
  id x : ∀ᶠ i in U.f, link (𝟙 x) i = .id _ _ _
  comp {x y z} (f : x ⟶ y) (g : y ⟶ z) : ∀ᶠ i in U.f,
    link (f ≫ g) i = (link f i).seq (link g i)
  add {x y} (f g : x ⟶ y) : ∀ᶠ i in U.f,
    link (f + g) i = link f i + link g i

variable {C : Type} [Category.{0} C] [Preadditive C]

def Letter.wr (l : Letter U v C) (p : Post M) : Letter U v C where
  tile x := (l.tile x).mul p
  link f := (l.link f).wr p
  id x := (l.id x).mono fun i e =>
    (congrArg (Mat.wr · (p i)) e).trans (Mat.wr_id ..)
  comp f g := (l.comp f g).mono fun i e =>
    (congrArg (Mat.wr · (p i)) e).trans (Mat.wr_seq ..)
  add f g := (l.add f g).mono fun i e =>
    (congrArg (Mat.wr · (p i)) e).trans (Mat.wr_add ..)

namespace Album
variable (a : Album U v) {x y z : Post M}

lemma draw_id (f : Link v x x) (h : ∀ᶠ i in U.f, f i = .id _ _ _) :
    a.draw f = 𝟙 _ := by
  apply Month.ext
  filter_upwards [a.ink_draw f,h,ink_id (a.page x)] with i b c d
  rw [b,c,d]; exact (a.s i).j.map_aid _

lemma draw_seq (f : Link v x y) (g : Link v y z) (k : Link v x z)
    (h : ∀ᶠ i in U.f, k i = (f i).seq (g i)) :
    a.draw k = a.draw f ≫ a.draw g := by
  apply Month.ext
  filter_upwards [a.ink_draw f,a.ink_draw g,a.ink_draw k,ink_comp (a.draw f) (a.draw g),h]
    with i b c d e u
  rw [d,e,b,c,u]
  exact (a.s i).j.map_seq _ _

lemma draw_square {z'} (f : Link v x y) (g : Link v y z)
    (k : Link v x z') (l : Link v z' z)
    (h : ∀ᶠ i in U.f, (f i).seq (g i) = (k i).seq (l i)) :
    a.draw f ≫ a.draw g = a.draw k ≫ a.draw l :=
  (a.draw_seq f g _ (.of_forall fun _ => rfl)).symm.trans
    (a.draw_seq k l _ h)

variable (l : Letter U v C)

@[instance_reducible] def letter : C ⥤ Month U a.Hearts where
  obj x := a.page (l.tile x)
  map f := a.draw (l.link f)
  map_id x := a.draw_id _ (l.id x)
  map_comp f g := a.draw_seq _ _ _ (l.comp f g)

instance : (a.letter l).Additive where
  map_add {x y f g} := Month.ext (by
    filter_upwards [a.ink_draw (l.link (f+g)),l.add f g,
      ink_add (a.draw (l.link f)) (a.draw (l.link g)),
      a.ink_draw (l.link f),a.ink_draw (l.link g)] with i b c d e h
    change ink (a.draw (l.link (f+g))) i =
      ink (a.draw (l.link f) + a.draw (l.link g)) i
    rw [b,c,d,e,h]; exact (a.s i).j.map_add _ _)

open DG Probe

variable {ι : Type} {d : ι → ℕ} {s : Set (ι → ℚ)}

variable (w : Staff U v d s)

def leaf_step (p q) (m : Monom d p.level q.level) :
    a.letter (l.wr (w.tile p)) ⟶ a.letter (l.wr (w.tile q)) where
  app x := a.draw ((w.line p q m).wl (l.tile x))
  naturality {x y} f :=
    a.draw_square ((l.link f).wr (w.tile p)) ((w.line p q m).wl (l.tile y))
      ((w.line p q m).wl (l.tile x)) ((l.link f).wr (w.tile q))
      ((w.clear p q m).mono (fun i e =>
        Mat.Commute.interchange (f := l.link f i) (g := w.line p q m i)
          (fun _ _ u t => ((e u t).commute_all _).symm)))

@[instance_reducible] def leaves : SubLine d s ⥤ C ⥤ Month U a.Hearts :=
  SubLine.lift _ (a.leaf_step l w)
    (fun p => by
      ext x
      exact a.draw_id ((w.line p p (.id d _)).wl (l.tile x))
        ((w.id p).mono fun i e =>
          (congrArg (Mat.wl (l.tile x i)) e).trans (Mat.wl_id ..)))
    (fun p q r m n => by
      ext x
      exact a.draw_seq ((w.line p q m).wl (l.tile x)) ((w.line q r n).wl _)
        ((w.line p r (m.comp n)).wl _)
        ((w.comp p q r m n).mono fun i e =>
          (congrArg (Mat.wl (l.tile x i)) e).trans (Mat.wl_seq ..)))

instance : (a.leaves l w).Additive := by unfold leaves; infer_instance

abbrev leaf := (a.leaves l w).flip

instance : (a.leaf l w).Additive where
  map_add {x y f g} := by
    ext p
    exact (a.letter (l.wr (w.tile p))).map_add

instance (x) : ((a.leaf l w).obj x).Additive :=
  inferInstanceAs ((a.leaves l w ⋙ (evaluation ..).obj x).Additive)

lemma leaf_edge (x p q m) :
    ((a.leaf l w).obj x).map (SubLine.edge p q m) =
      a.draw ((w.line p q m).wl (l.tile x)) :=
  congr_app (show (a.leaves l w).map (SubLine.edge p q m) =
    a.leaf_step l w p q m from SubLine.lift_edge ..) x

end Album
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Quilt
