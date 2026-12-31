module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Sibling
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # Reconciling bonus arrows -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus
open _root_.CategoryTheory

section
variable {C D E N : Type} [Category C] [Category D] [Category E]
    {X : N → C} {Y : N → D} {F : C ⥤ E} {G : D ⥤ E}
    {u : ∀ i, F.obj (X i) ≅ G.obj (Y i)} {i j k : N}
    {a : X i ⟶ X j} {b b' : Y i ⟶ Y j}
    {c : X j ⟶ X k} {d : Y j ⟶ Y k}
    {m : X i ⟶ X k} {n : Y i ⟶ Y k}

def Cross (u : ∀ i, F.obj (X i) ≅ G.obj (Y i)) (a : X i ⟶ X j) (b : Y i ⟶ Y j) : Prop :=
  F.map a ≫ (u j).hom = (u i).hom ≫ G.map b

theorem Cross.comp (p : Cross u a b) (q : Cross u c d) :
    Cross u (a ≫ c) (b ≫ d) := by
  unfold Cross at *
  rw [F.map_comp,G.map_comp,Category.assoc,q,← Category.assoc,p,Category.assoc]

theorem Cross.frac (p : Cross u m n) (q : Cross u c d) (_ : IsIso d)
    (f : a ≫ c = m) (g : b ≫ d = n) :
    Cross u a b := by
  unfold Cross at *
  rw [← cancel_mono (G.map d), Category.assoc, Category.assoc, ← G.map_comp,g]
  rw [← q,← Category.assoc,← F.map_comp,f,p]


theorem Cross.iso (p : Cross u a b) (_ : IsIso a) (_ : G.ReflectsIsomorphisms) :
    IsIso b := by
  have : G.map b = (u i).inv ≫ F.map a ≫ (u j).hom := by
    unfold Cross at p; rw [p,Iso.inv_hom_id_assoc]
  have : IsIso (G.map b) := by rw [this]; infer_instance
  exact isIso_of_reflects_iso b G

theorem Cross.uniq (p : Cross u a b) (q : Cross u a b')
    (det : Function.Injective (G.map (X := Y i) (Y := Y j))) : b = b' := by
  unfold Cross at *
  exact det ((cancel_epi (u i).hom).mp (p.symm.trans q))

theorem Cross.supply (p : Cross u m n) (q : Cross u c d) (z : IsIso d)
    (f : a ≫ c = m) :
    ∃ b, Cross u a b :=
  ⟨n ≫ inv d,p.frac q z f (by simp)⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {m : Seal.Mode} {e : P.Extension}

section
variable {E : Type} [Category E] {F : P.D.C.Obj ⥤ E}
  {G : (P.A.sec m).C.Obj ⥤ E}

abbrev Treaty (F : P.D.C.Obj ⥤ E) (G : (P.A.sec m).C.Obj ⥤ E) :=
  P.G.post F ≅ (P.A.gen m).post G

abbrev link (t : Treaty F G) (i : P.V) : F.obj (P.bond i) ≅ G.obj (P.earned m i) :=
  Graph.Rep.isoAt t (P.key i)

theorem links (t : Treaty F G) {i j} (f : P.Old i j) :
    Cross (link t) (P.old f) (P.due m f) :=
  t.hom.naturality (P.horizon f)


theorem links_arrow (t : Treaty F G) (h : e.Accounted)
    (s : P.Sibling m e) {i j} (f : P.Edge i j) :
    Cross (link t) (e.bonus f) (s.arrow f) := by
  obtain ⟨_,d,n,a,_,b⟩ := h.denom f
  obtain ⟨x,y⟩ := s.aligned f d n a b
  exact (links t n).frac (links t d) x b y

def extendTreaty (t : Treaty F G) (h : e.Accounted) (s : P.Sibling m e) :
    e.seeds.post F ≅ s.seeds.post G :=
  Graph.Rep.isoMk (link t) (fun f => links_arrow t h s f)

end

structure Family (P : Port K T) (m : Seal.Mode) : Prop where
  ready : P.A.Ready
  tiny : P.A.Tiny m
  tube : P.F.cone.tube.Nonempty

variable [SealLaw]

namespace Family

variable (v : P.Family m)
include v

abbrev TreatySee (P : Port K T) (m : Seal.Mode) :=
  Treaty (P.A.see .direct).h (P.A.see m).h

def home : TreatySee P m :=
  (v.ready.comp_see .direct).some ≪≫ (v.ready.comp_see m).some.symm

abbrev Runs {i j} := Cross (i := i) (j := j) (link v.home)

theorem unique {i j} {a : P.bond i ⟶ P.bond j} {x y}
    (p : v.Runs a x) (q : v.Runs a y) : x = y :=
  p.uniq q (v.tiny.faithful (v.ready.see m).runs (P.key i) (P.key j))


theorem iso {i j} (f : P.Old i j) (a : IsIso (P.old f)) : IsIso (P.due m f) :=
  (links v.home f).iso a
    ((v.ready.see m).shows v.tube.choose_spec).reflectsIsomorphisms

theorem exists_sibling (h : e.Accounted) : Nonempty (P.Sibling m e) := by
  have fit {i j} (f : P.Edge i j) : ∃ b, v.Runs (e.bonus f) b := by
    obtain ⟨_,d,n,a,_,b⟩ := h.denom f
    exact (links v.home n).supply (links v.home d) (v.iso d a) b
  choose g r using @fit
  refine ⟨g,?_⟩
  intro i j k f d n a b
  refine ⟨v.iso d a,v.unique ((r f).comp (links v.home d)) ?_⟩
  rw [b]; exact links v.home n

variable (s : P.Sibling m e) (h : e.Accounted)
include h

theorem old {i j} (f : P.Old i j) (g : P.Edge i j)
    (a : g.shoot = f.shoot) :
    s.arrow g = P.due m f := by
  refine v.unique (links_arrow v.home h s g) ?_
  rw [h.old f g a]
  exact links v.home f

/-- In particular, pruning duplicate / zero edges persists in all modes. -/
theorem agree {i j} {f g : P.Edge i j}
    (a : e.bonus f = e.bonus g) :
    s.arrow f = s.arrow g := by
  refine v.unique (links_arrow v.home h s f) ?_
  rw [a]; exact links_arrow v.home h s g


theorem zero {i j} {f : P.Edge i j}
    (a : e.bonus f = 0) :
    s.arrow f = 0 := by
  refine v.unique (links_arrow v.home h s f) ?_
  rw [a]
  unfold Runs Cross
  simp

end Family
end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
