module

public import OAI.NumberTheory.Langlands.DG.Lax
public import OAI.NumberTheory.Langlands.DG.Brand.BrandAcross

/-!
# Carrying arrows across a lax comma
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seal

open CategoryTheory DG DG.Brand

set_option backward.isDefEq.lazyProjDelta false

variable {D E : DGCat.{0}} {p : Enh D E} (H : Lax p E.eta) {K : Shape}

structure Frame (X : Diag K H.cat) (a : Brand (Diag K D)) (b : Brand (Diag K E))
    {F : Diag K D} {G : Diag K E} (v : p.comp F ⟶ G) : Prop where
  left : a.Fits (H.p.comp X) F
  right : b.Fits (H.q.comp X) G
  square : Across (post p a) b (H.link K X) v

structure Face {X Y : Diag K H.cat} (a a' : Brand (Diag K D)) (b b' : Brand (Diag K E))
    (h : X ⟶ Y)
    {F F' : Diag K D} {G G' : Diag K E}
    (f : F ⟶ F') (g : G ⟶ G') : Prop where
  left : Across a a' (postMap H.p h) f
  right : Across b b' (postMap H.q h) g

lemma exists_frame {F : Diag K D} {G : Diag K E} (v : p.comp F ⟶ G) :
    ∃ X a b, Frame H X a b v := by
  let e : G = E.eta.comp G := (DGCat.Obj.eta_comp G).symm
  let w : p.comp F ⟶ E.eta.comp G := Aligned.adjust v rfl e
  obtain ⟨X,i,j,h⟩ := (H.post K).essSurj (x := F) (y := G) w
  refine ⟨X,sig i,sig j,fits i,fits j,?_⟩
  have t : Across (post p (sig i)) (post E.eta (sig j)) (H.link K X) w := by
    rw [← sig_post, ← sig_post, across]
    exact h
  rw [post_eta] at t
  exact t.adapt .refl (Aligned.adj v rfl e)

section
variable {H} {X Y : Diag K H.cat} {a a' : Brand (Diag K D)} {b b' : Brand (Diag K E)}
    {F F' : Diag K D} {G G' : Diag K E}
    {v : p.comp F ⟶ G} {w : p.comp F' ⟶ G'}
    {h : X ⟶ Y} {f : F ⟶ F'} {g : G ⟶ G'}

lemma Frame.face (x : Frame H X a b v) (y : Frame H Y a' b' w) (h : X ⟶ Y) :
    ∃ (f : F ⟶ F') (g : G ⟶ G'), Face H a a' b b' h f g := by
  obtain ⟨f,i⟩ := x.left.reach y.left (postMap H.p h)
  obtain ⟨g,j⟩ := x.right.reach y.right (postMap H.q h)
  exact ⟨f,g,i,j⟩

private lemma commute (x : Frame H X a b v) (y : Frame H Y a' b' w)
    {i : H.p.comp X ⟶ H.p.comp Y} {j : H.q.comp X ⟶ H.q.comp Y}
    (l : Across a a' i f) (r : Across b b' j g) :
    v ≫ g = postMap p f ≫ w ↔ H.link _ X ≫ postMap E.eta j = postMap p i ≫ H.link _ Y := by
  have t := r.post E.eta
  rw [post_eta,post_eta] at t
  have e := x.square.comp (t.adapt .refl (postMap_eta g))
  have d := (l.post p).comp y.square
  constructor
  · intro eq
    rw [eq] at e
    exact e.symm.unique d.symm
  · intro eq
    rw [eq] at e
    exact e.unique d

lemma Face.comm (z : Face H a a' b b' h f g)
    (x : Frame H X a b v) (y : Frame H Y a' b' w) :
    v ≫ g = postMap p f ≫ w := by
  exact (commute x y z.left z.right).mpr ((H.post K).natural h)

lemma Frame.full (x : Frame H X a b v) (y : Frame H Y a' b' w)
    (e : v ≫ g = postMap p f ≫ w) :
    ∃ h : X ⟶ Y, Face H a a' b b' h f g := by
  obtain ⟨i,l⟩ := x.left.source y.left f
  obtain ⟨j,r⟩ := x.right.source y.right g
  have t := (commute x y l r).mp e
  obtain ⟨h,ih,jh⟩ := (H.post K).full (X := X) (Y := Y) i j t
  subst i
  subst j
  exact ⟨h,l,r⟩

end

section
variable {S : DGCat.{0}}
    {H} {X Y : Enh S H.cat} {a a' : Brand (Enh S D)} {b b' : Brand (Enh S E)}
    {F F' : Enh S D} {G G' : Enh S E}
    {v : p.comp F ⟶ G}

lemma Frame.pre (x : Frame H X a b v) (R : Diag K S)
    {M : Diag K E} (e : G.comp R = M) {u : p.comp (F.comp R) ⟶ M}
    (al : Aligned (preMap R v) u) :
    Frame H (X.comp R) (pre R a) (pre R b) u where
  left := (x.left.pre R).adjust (H.p.comp_assoc X R) rfl
  right := (x.right.pre R).adjust (H.q.comp_assoc X R) e
  square := by
    rw [← pre_post]
    exact (x.square.pre R).adapt (H.pre R X).symm al

lemma Face.pre {h : X ⟶ Y} {f : F ⟶ F'} {g : G ⟶ G'}
    (z : Face H a a' b b' h f g) (R : Diag K S) :
    Face H (pre R a) (pre R a') (pre R b) (pre R b')
      (preMap R h) (preMap R f) (preMap R g) :=
  ⟨(z.left.pre R).adapt (preMap_postMap H.p R h) .refl,
    (z.right.pre R).adapt (preMap_postMap H.q R h) .refl⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Seal
