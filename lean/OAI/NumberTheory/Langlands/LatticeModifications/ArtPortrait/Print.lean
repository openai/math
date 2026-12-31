module

public import OAI.NumberTheory.Langlands.AG.GD.Discrete
public import OAI.NumberTheory.Langlands.AG.Space.Sheafify
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal

import OAI.NumberTheory.Langlands.AG.ZarEquiv
import OAI.NumberTheory.Langlands.AG.CoreAffine
import OAI.NumberTheory.Langlands.SpacePullback
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! Taking quotients after defining the framed piece on perfect tests.
The underlying framed space does not have to be a sheaf. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open Langlands

open Langlands.AG Space _root_.CategoryTheory

section

/-! Sheaf quotient of a groupoid. -/

variable {k : Type} [CommRing k] {A : CommAlgCat.{0} k}
variable {X Y : Space k} (G : GD X)

def setoid (A : CommAlgCat.{0} k) : Setoid (X A) where
  r x y := ∃ a, G.Edge a x y
  iseqv := {
    refl x := ⟨_, G.edge_id x⟩
    symm := fun ⟨_,h⟩ ↦ ⟨_,h.inv⟩
    trans := fun ⟨_,h⟩ ⟨_,i⟩ ↦ ⟨_,h.comp i⟩ }

def Orbits : Space k where
  obj A := Quotient (setoid G A)
  map φ := Quotient.map (X.map φ) (fun _ _ ⟨_,h⟩ ↦ ⟨_, h.map φ⟩)
  map_id := Quotient.ind fun x ↦ congrArg (Quotient.mk _) (X.map_id x)
  map_comp φ ψ := Quotient.ind fun x ↦ congrArg (Quotient.mk _) (X.map_comp φ ψ x)

def ink : X ⟶ Orbits G where
  app := Quotient.mk _
  naturality _ _ := rfl

lemma ink_surjective : Function.Surjective ((ink G).app (A := A)) := Quotient.mk_surjective

lemma ink_eq {x y : X A} : (ink G).app x = (ink G).app y ↔ ∃ a, G.Edge a x y :=
  ⟨Quotient.exact, @Quotient.sound _ (setoid G A) x y⟩

structure Fixed (f : X ⟶ Y) : Prop where
  inv {A : CommAlgCat.{0} k} {x y : X A} {a} : G.Edge a x y → f.app x = f.app y

def Fixed.desc {G} {f : X ⟶ Y} (h : Fixed G f) : Orbits G ⟶ Y where
  app := Quotient.lift f.app (fun _ _ ⟨_,ha⟩ ↦ h.inv ha)
  naturality φ := Quotient.ind fun x ↦ f.naturality φ x

lemma Fixed.desc_ink {G} {f : X ⟶ Y} (h : Fixed G f) (x : X A) :
    h.desc.app ((ink G).app x) = f.app x := rfl

abbrev Print := (Orbits G).sheafify

def publish : X ⟶ Print G := ink G ≫ (Orbits G).toSheafify

lemma publish_edge :
    ∀ {A} {x y : X A} {a}, G.Edge a x y → (publish G).app x = (publish G).app y :=
  fun h ↦ congrArg (Orbits G).toSheafify.app ((ink_eq G).2 ⟨_,h⟩)

def relay : GD.Map G (GD.discrete _) (publish G) where
  arr := G.src ≫ publish G
  src _ := rfl
  tgt a := publish_edge G (a := a) ⟨rfl,rfl⟩
  comp a b h := congrArg (publish G).app (G.src_comp a b h)

lemma publish_zarSurj : ZarSurj (publish G) := by
  intro A x
  refine ZLocal.mono ((Orbits G).zarEquiv_toSheafify.surj x) ?_
  rintro B φ ⟨y,e⟩
  obtain ⟨v,rfl⟩ := ink_surjective G y
  exact ⟨v,e⟩

end

section

/-! Transporting a pullback across Zariski sheafification. -/

variable {k : Type} [CommRing k]

variable {W X Y Z W' X' Y' Z' : Space k}
  {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {x : X ⟶ X'} {y : Y ⟶ Y'} {z : Z ⟶ Z'}

lemma sheafPullback_aux (h : IsPullback a b f g)
    (hx : ZarEquiv x) (hy : ZarEquiv y) (hz : ZarEquiv z)
    (fx : x ≫ f' = f ≫ z) (gy : y ≫ g' = g ≫ z)
    (w : (a ≫ x) ≫ f' = (b ≫ y) ≫ g') :
    ZarEquiv (pb.lift _ _ w) := by
  constructor
  · intro A u v e
    have h₁ : LocEq (a.app u) (a.app v) := hx.inj (congrArg (pb.fst f' g').app e)
    have h₂ : LocEq (b.app u) (b.app v) := hy.inj (congrArg (pb.snd f' g').app e)
    exact (ZLocal.and h₁ h₂).mono fun φ hh =>
      h.app_ext (by simp [hh.1]) (by simp [hh.2])
  · rintro A ⟨⟨u,v⟩,e⟩
    refine Subsp.LocalMem.of_local ((ZLocal.and (hx.surj u) (hy.surj v)).mono ?_)
    rintro B φ ⟨⟨u',hu⟩,⟨v',hv⟩⟩
    have p : LocEq (f.app u') (g.app v') := hz.inj (by
      change (f ≫ z).app _ = (g ≫ z).app _
      rw [← fx, ← gy]
      simp [hu,hv]
      exact congrArg _ e)
    refine ZLocal.mono p fun ψ eq => ?_
    obtain ⟨t,ht,ht'⟩ := h.exists_app (X.map ψ u') (Y.map ψ v') (by simpa)
    refine ⟨t, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change x.app (a.app t) = X'.map ψ (X'.map φ u)
      simp [ht,hu]
    · change y.app (b.app t) = Y'.map ψ (Y'.map φ v)
      simp [ht',hv]

lemma sheafPullback (h : IsPullback a b f g) {e : W ⟶ W'}
    [Zariski W'] [Zariski X'] [Zariski Y'] [Zariski Z']
    (he : ZarEquiv e) (hx : ZarEquiv x) (hy : ZarEquiv y) (hz : ZarEquiv z)
    (fx : x ≫ f' = f ≫ z) (gy : y ≫ g' = g ≫ z) :
    ∃ i : W' ≅ pb f' g',
      (e ≫ i.hom) ≫ pb.fst f' g' = a ≫ x ∧ (e ≫ i.hom) ≫ pb.snd f' g' = b ≫ y := by
  have w : (a ≫ x) ≫ f' = (b ≫ y) ≫ g' := by
    rw [Category.assoc,Category.assoc,fx,gy,← Category.assoc,h.w,Category.assoc]
  have ht : IsIso (he.desc (pb.lift _ _ w)) := by
    apply ZarEquiv.isIso
    apply ZarEquiv.of_comp_zar he.surj
    rw [he.comp_desc]
    exact sheafPullback_aux h hx hy hz fx gy w
  exact ⟨asIso (he.desc (pb.lift _ _ w)), by rw [asIso_hom,he.comp_desc,pb.lift_fst],
    by rw [asIso_hom,he.comp_desc,pb.lift_snd]⟩

end

section

/-! Charts for a quotient built on perfect tests. -/

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {S C X W : Space k} {A : CommAlgCat.{0} k} {G : GD S}

variable {pole : S ⟶ C.onCore p}

/-- A chart over X in the pole base C, identifying the piece with W, given literally
on the presheaf quotient when restricting all spaces to perfect tests. -/
structure Sitter (h : Fixed G pole) (u : X ⟶ C) (a : W ⟶ X) where
  seat : W.onCore p ⟶ S
  pullback : IsPullback (seat ≫ ink G) (a.onCore p) h.desc (u.onCore p)

lemma sit {h : Fixed G pole} {u : X ⟶ C} {a : W ⟶ X}
    (seat : W.onCore p ⟶ S)
    (comm : seat ≫ pole = a.onCore p ≫ u.onCore p)
    (ext : ∀ {A} {w w' : W (core p A)}, a.app w = a.app w' →
      ∀ {r}, G.Edge r (seat.app w) (seat.app w') → w = w')
    (lift : ∀ {A} (s : S A) (x : X (core p A)), pole.app s = u.app x →
      ∃ w, a.app w = x ∧ ∃ r, G.Edge r s (seat.app w)) :
    IsPullback (seat ≫ ink G) (a.onCore p) h.desc (u.onCore p) := by
  apply isPullback_of_app
  · exact comm
  · intro A w w' e e'
    obtain ⟨_,i⟩ := (ink_eq G).1 e
    exact ext e' i
  · intro A s x e
    obtain ⟨s,rfl⟩ := ink_surjective G s
    obtain ⟨w,t,i⟩ := lift s x e
    exact ⟨w, ((ink_eq G).2 i).symm, t⟩

variable [Zariski C]

def Fixed.folio (h : Fixed G pole) : Print G ⟶ C :=
  (Orbits G).zarEquiv_toSheafify.desc (h.desc ≫ C.coreProj p)

lemma Fixed.folio_publish (h : Fixed G pole) (s : S A) :
    h.folio.app ((publish G).app s) = C.map (core.proj p A) (pole.app s) :=
  (Orbits G).zarEquiv_toSheafify.desc_app (h.desc ≫ C.coreProj p) ((ink G).app s)

variable {h : Fixed G pole} {u : X ⟶ C} {a : W ⟶ X}
section
variable [Zariski X] [Zariski W] [PerfectLocal p C] [PerfectLocal p X] [PerfectLocal p W]

lemma Sitter.chart (s : Sitter h u a) :
    ∃ e : W ≅ pb h.folio u,
      W.coreProj p ≫ (e.hom ≫ pb.fst _ _) = s.seat ≫ publish G ∧
      e.hom ≫ pb.snd _ _ = a := by
  obtain ⟨e,i,j⟩ := sheafPullback s.pullback
    (PerfectLocal.zarEquiv (p := p)) (Orbits G).zarEquiv_toSheafify
    PerfectLocal.zarEquiv PerfectLocal.zarEquiv
    (f' := h.folio) (ZarEquiv.comp_desc ..) ((u.onCore_coreProj p).symm)
  refine ⟨e, (Category.assoc ..).symm.trans i, ?_⟩
  apply (PerfectLocal.zarEquiv (p := p)).surj.hom_ext
  rw [← Category.assoc,j]
  exact a.onCore_coreProj p

end

lemma Sitter.reflect (s : Sitter h u a) [PerfectRing A p] {v v' : S A}
    (sep : ∀ y z : W A, LocEq y z → a.app y = a.app z → y = z)
    (x : X (core p A)) (hv : pole.app v = u.app x)
    (eq : (publish G).app v = (publish G).app v') :
    ∃ r, G.Edge r v v' := by
  have ic (X : Space k) : Function.Injective (X.map (core.proj p A)) := by
    intro y z e
    simpa only [← X.map_comp, IsIso.hom_inv_id, X.map_id] using
      congrArg (X.map (inv (core.proj p A))) e
  have eq' := congrArg h.folio.app eq
  rw [h.folio_publish, h.folio_publish] at eq'
  obtain ⟨w,i,j⟩ := s.pullback.exists_app ((ink G).app v) x hv
  obtain ⟨w',i',j'⟩ := s.pullback.exists_app ((ink G).app v') x ((ic C eq').symm.trans hv)
  have jj : a.app w = a.app w' := j.trans j'.symm
  have local_ink : LocEq ((ink G).app v) ((ink G).app v') :=
    (Orbits G).zarEquiv_toSheafify.inj eq
  have local_w : LocEq (X := W.onCore p) w w' := by
    refine ZLocal.mono local_ink fun φ i₀ => s.pullback.app_ext ?_ ?_
    · rw [Hom.naturality, Hom.naturality, i, i']; exact i₀
    · rw [Hom.naturality, Hom.naturality, j, j']
  have t : w = w' := ic W <| sep _ _ (local_w.app (W.coreProj p))
    (by erw [a.naturality, a.naturality, jj])
  subst w'
  exact (ink_eq G).1 (i.symm.trans i')

end

end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
