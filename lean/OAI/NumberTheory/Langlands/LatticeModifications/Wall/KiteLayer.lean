module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.KiteCargo

/-! # Moving an action across models into an equivariant stage -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space QC

open GD

section

variable {k : Type} [Field k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {I : GD Z} {f : X ⟶ Y} {g : Y ⟶ Z}

lemma liftArrow (u : G.Map H f) [IsIso f] [IsIso u.arr]
    {h : X ⟶ Z} (v : G.Map I h) (w : f ≫ g = h) :
    ∃ m : H.Map I g, u.arr ≫ m.arr = v.arr := by
  subst h
  let a := inv u.arr ≫ v.arr
  have ea : u.arr ≫ a = v.arr := IsIso.hom_inv_id_assoc ..
  have e {A} (x : G.arr A) : a.app (u.arr.app x) = v.arr.app x := congrArg (·.app x) ea
  have s := (Space.isIso_iff_bijective u.arr).mp inferInstance
  refine ⟨⟨a, ?_, ?_, ?_⟩, ea⟩
  · intro A b
    obtain ⟨x, rfl⟩ := (s A).2 b
    rw [e, u.src, v.src]; rfl
  · intro A b
    obtain ⟨x, rfl⟩ := (s A).2 b
    rw [e, u.tgt, v.tgt]; rfl
  · intro A b c h
    obtain ⟨x, rfl⟩ := (s A).2 b
    obtain ⟨y, rfl⟩ := (s A).2 c
    have j := ((Space.isIso_iff_bijective f).mp inferInstance A).1
    have hi := j ((u.tgt x).symm.trans (h.trans (u.src y)))
    rw [← u.comp x y hi, e, v.comp]
    exact I.comp_congr (e x).symm (e y).symm

lemma carryAir (u : G.Map H f) [IsIso f] [IsIso u.arr] (h : G.Airy) : H.Airy := by
  have w : u.arr ≫ H.src = G.src ≫ f := Space.hom_ext fun _ => u.src
  have s : IsPullback (inv u.arr) H.src G.src (inv f) :=
    .of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, ← Category.assoc, w]; simp⟩
  exact ⟨fun t => h.base (t.paste_horiz s)⟩

end

namespace Reframe
open Shape

variable {R : Roster} {S : Shape R} {l : ℕ∞}
  {X B Y : Space R.k} {G : GD B} {q : X ⟶ S.inputs} {P : Reframe l q}
  {i : X ⟶ B} {f : Y ⟶ X} {g : Y ⟶ B}

/-- Data to put a stage structure on an action via an isomorphism of bases. -/
structure Sling (P : Reframe l q) (G : GD B) (i : X ⟶ B) (f : Y ⟶ X) (g : Y ⟶ B) where
  map : P.gd.Map G i
  w : f ≫ i = g
  action : G.Action g

namespace Sling

variable (s : Sling P G i f g)

def arrow {A} (a : S.Actor l A) (x : Y A)
    (h : a.Fits ((f ≫ q).app x)) : G.arr A :=
  s.map.arr.app ⟨f.app x, a, h⟩

lemma arrow_src {A} (a : S.Actor l A) (x : Y A) (h) :
    G.src.app (s.arrow a x h) = g.app x :=
  (s.map.src _).trans (congrArg (·.app x) s.w)

def move {A} (a : S.Actor l A) (x : Y A) (h : a.Fits ((f ≫ q).app x)) : Y A :=
  s.action.act _ x (s.arrow_src a x h)

variable [IsIso i]

lemma moves {A} (a : S.Actor l A) (x : Y A) (h) :
    f.app (s.move a x h) = P.act a (f.app x) h :=
  ((Space.isIso_iff_bijective i).mp inferInstance A).1
    ((congrArg (·.app (s.move a x h)) s.w).trans
      ((s.action.app_act ..).trans (s.map.tgt _)))

/-- Slide the action across the groupoid isomorphism. -/
def slide : Reframe l (f ≫ q) where
  act := s.move
  app_act a x h := (congrArg q.app (s.moves a x h)).trans (P.app_act ..)
  map_act φ _ x _ := (s.action.act_map ..).symm.trans
    (s.action.act_congr ((s.map.arr.naturality ..).symm.trans
      (congrArg _ (Arrow.ext (f.naturality φ x).symm rfl))) rfl)
  act_one x := by
    have e := s.map.map_id (f.app x)
    exact (s.action.act_congr e rfl).trans (s.action.act_id _ _ (by rw [G.src_id]; exact congrArg (·.app x) s.w))
  act_mul a b x ha hb := by
    let b₀ : P.gd.arr _ := ⟨f.app x, b, hb⟩
    let y := s.move b x hb
    have ha' : a.Fits ((f ≫ q).app y) := by simp [y, s.moves]; exact ha
    let a₀ : P.gd.arr _ := ⟨f.app y, a, ha'⟩
    have e := s.map.comp b₀ a₀ (s.moves ..).symm
    exact (s.action.act_congr e rfl).trans (s.action.act_comp _ _ _ _ (s.arrow_src ..))


def hold : P.Hold f where
  input := _
  act := s.slide
  eqv := equivariant_mk (fun _ => rfl) s.moves

def through : s.slide.gd.Map s.action.gd (𝟙 Y) where
  arr := {
    app a := ⟨(s.arrow _ _ a.fits, a.src), s.arrow_src ..⟩
    naturality φ a := Subtype.ext (Prod.ext
      (by
        refine Eq.trans ?_ (s.map.arr.naturality φ ⟨_, _, a.fits⟩)
        exact congrArg s.map.arr.app (Arrow.ext (f.naturality φ a.src) rfl)) rfl) }
  src _ := rfl
  tgt _ := rfl
  comp a b h := by
    have e := (s.moves _ _ a.fits).symm.trans (congrArg f.app h)
    exact Subtype.ext (Prod.ext
      (s.map.comp ⟨_, _, a.fits⟩ ⟨_, _, b.fits⟩ e) rfl)

lemma through_iso [IsIso s.map.arr] : IsIso s.through.arr := by
  rw [Space.isIso_iff_bijective]
  intro A
  have a := (Space.isIso_iff_bijective s.map.arr).mp inferInstance A
  refine ⟨fun x y e => Arrow.ext (congrArg (fun t => t.val.2) e) ?_, ?_⟩
  · have h := congrArg Arrow.actor (a.1 (congrArg (fun t => t.val.1) e))
    exact h
  · rintro ⟨⟨b, x⟩, h⟩
    obtain ⟨⟨y, t, w⟩, rfl⟩ := a.2 b
    obtain rfl : y = f.app x := ((Space.isIso_iff_bijective i).mp inferInstance A).1
      ((s.map.src ⟨_, _, w⟩).symm.trans (h.trans (congrArg (·.app x) s.w.symm)))
    exact ⟨⟨x, t, w⟩, rfl⟩

variable {X' B' Y' : Space R.k} {G' : GD B'} {q' : X' ⟶ S.inputs} {l' : ℕ∞} {P' : Reframe l' q'}
  {i' : X' ⟶ B'} {f' : Y' ⟶ X'} {g' : Y' ⟶ B'} [IsIso i']
  {b : X ⟶ X'} {c : B ⟶ B'} {d : Y ⟶ Y'}

lemma slide_eqv (t : Sling P' G' i' f' g') (m : G.Map G' c) (e : b ≫ i' = i ≫ c)
    (p : P.Equivariant P' b) (a : s.map.arr ≫ m.arr = p.arrowMap ≫ t.map.arr)
    (h : s.action.Equivariant t.action m d) :
    s.slide.Equivariant t.slide d := by
  have w : d ≫ f' = f ≫ b := by
    rw [← cancel_mono i', Category.assoc, Category.assoc, e, ← Category.assoc f, s.w, t.w]
    exact Space.hom_ext fun _ => h.over
  have wo {A} (x : Y A) : f'.app (d.app x) = b.app (f.app x) := congrArg (·.app x) w
  refine ⟨p.le, fun x => (congrArg _ (wo x)).trans (p.inputs _), ?_⟩
  intro A j x hj
  refine (h.act (s.arrow j x hj) x (s.arrow_src ..)).trans (t.action.act_congr ?_ rfl)
  refine (congrArg (·.app ⟨_, _, hj⟩) a).trans ?_
  exact congrArg t.map.arr.app (Arrow.ext (wo x).symm rfl)


lemma slide_inner {r : Y' ⟶ X} {j : Y' ⟶ B} (t : Sling P G i r j) (w : s.map = t.map)
    (h : s.action.Equivariant t.action (GD.refl G) d) :
    s.slide.Equivariant t.slide d := by
  refine s.slide_eqv t (GD.refl _) rfl P.equivariant_id ?_ h
  rw [w]
  exact Space.hom_ext fun _ x => congrArg t.map.arr.app (Arrow.ext rfl (Actor.lower_refl _).symm)

end Sling
end Reframe
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
