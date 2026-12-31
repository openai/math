module

public import OAI.NumberTheory.Langlands.DG.Strict.Fib.DiamondLift
public import OAI.NumberTheory.Langlands.DG.Shape.TensorUnitDiag
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.Morita
public import OAI.NumberTheory.Langlands.DG.Shape.Marks.Refine

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section Endpoint

open Shape

variable {K : Shape} {A B : DGCat.{0}} {p : Strict A B}

lemma point_mono (i : K.Obj) : (one.atVertex i).Mono := by
  refine ⟨fun {_ _} _ => rfl, fun m n x y h => ?_⟩
  have := congrArg K.eps h
  rw [PreShape.Hom.map_eps,PreShape.Hom.map_eps] at this
  rw [← one.expand x, this, one.expand]

lemma point_atV {x y : Diag one A} {f g : x ⟶ y}
    (e : atV f one.v = atV g one.v) : f = g := by
  have eq :
      ∀ (F : Strict (one ⤇ A) (one ⤇ A)), F = .id _ →
      F.h.map f = F.h.map g → f = g := by
    rintro _ rfl
    rw [Strict.id_h_map,Strict.id_h_map]
    exact id
  refine eq _ (one.constant_projection _) ?_
  rw [Strict.comp_h_map,Strict.comp_h_map]
  exact congrArg _ e

lemma atV_eq {x y : Diag K A} (e : x = y) (i : K.Obj) :
    atV (eqToHom e) i = eqToHom (congrArg (fun f => f.ob i) e) := by
  cases e
  simp

/-- Strict lift at a fixed endpoint suffices up to iso over that endpoint. -/
lemma endpoint_lift (hp : p.Fib) (x : Diag K A) (y : Diag K B) (i : K.Obj)
    (e : p.obj (x.ob i) = y.ob i)
    (j : (p.post K).obj x ≅ y)
    (h : atV j.hom i = eqToHom e) :
    ∃ z : Diag K A, z.ob i = x.ob i ∧ (p.post K).obj z = y := by
  let r := one.atVertex i
  obtain ⟨z,w,v⟩ := hp.rlp r (point_mono i)
    ((r.pull A).obj x) y (one.ext e) x (.refl _) j (by
      rw [Iso.refl_hom,(p.post one).h.map_id,Category.id_comp]
      refine point_atV ?_
      rw [atV_eq,atV_comp,atV_eq,atV_pull]
      change eqToHom e = 𝟙 _ ≫ atV j.hom i
      rw [Category.id_comp,h])
  exact ⟨z,congrArg (fun f => f.ob one.v) w,v⟩

lemma post_arr (p : Strict A B) (x : Diag arrow A) :
    ((p.post arrow).obj x).arr = p.h.map x.arr :=
  p.post_arm x _

lemma source_lift (hp : p.Fib) {X Z : A.Obj} {y : Diag arrow B} (e : p.obj X = y.ob false)
    (f : X ⟶ Z) (j : p.obj Z ≅ y.ob true) (h : p.h.map f ≫ j.hom = eqToHom e ≫ y.arr) :
    ∃ z : Diag arrow A, z.ob false = X ∧ (p.post arrow).obj z = y := by
  obtain ⟨i,w,_⟩ := arrow.full_iso ((p.post arrow).obj (arrow.mk f)) y (eqToIso e) j
    (by rw [post_arr,arrow.mk_arr]; exact h)
  exact endpoint_lift hp _ y false e i w

lemma target_lift (hp : p.Fib) {X Z : A.Obj} {y : Diag arrow B} (e : p.obj Z = y.ob true)
    (f : X ⟶ Z) (j : p.obj X ≅ y.ob false) (h : p.h.map f ≫ eqToHom e = j.hom ≫ y.arr) :
    ∃ z : Diag arrow A, z.ob true = Z ∧ (p.post arrow).obj z = y := by
  obtain ⟨i,_,w⟩ := arrow.full_iso ((p.post arrow).obj (arrow.mk f)) y j (eqToIso e)
    (by rw [post_arr,arrow.mk_arr]; exact h)
  exact endpoint_lift hp _ y true e i w

end Endpoint

section BaseChange

section

variable {D E : Type} [Category D] [Category E] {X Y : E}

/-- Can lift the arrow given any lift of its source. -/
def Source (p : D ⥤ E) (f : X ⟶ Y) : Prop :=
  ∀ x (i : p.obj x ≅ X), ∃ (y : D) (g : x ⟶ y) (j : p.obj y ≅ Y),
    p.map g ≫ j.hom = i.hom ≫ f

/-- Can lift the arrow given any lift of its target. -/
def Target (p : D ⥤ E) (f : X ⟶ Y) : Prop :=
  ∀ y (j : p.obj y ≅ Y), ∃ (x : D) (g : x ⟶ y) (i : p.obj x ≅ X),
    p.map g ≫ j.hom = i.hom ≫ f

variable {p p' : D ⥤ E} {f : X ⟶ Y}

lemma Source.iso (e : p ≅ p') (h : Source p f) : Source p' f := by
  intro x i
  obtain ⟨y,g,j,w⟩ := h x (e.app x ≪≫ i)
  refine ⟨y,g,(e.app y).symm ≪≫ j,?_⟩
  simp [e.inv.naturality_assoc,w]

lemma Target.iso (e : p ≅ p') (h : Target p f) : Target p' f := by
  intro y j
  obtain ⟨x,g,i,w⟩ := h y (e.app y ≪≫ j)
  refine ⟨x,g,(e.app x).symm ≪≫ i,?_⟩
  rw [← cancel_epi (e.hom.app x), ← e.hom.naturality_assoc]
  simpa using w

variable {R : Type} [Category R] {u : R ⥤ D} {q : R ⥤ E}
    (hu : u.IsEquivalence) (e : Nonempty (u ⋙ p ≅ q))

include hu e

lemma Source.change (h : Source p f) : Source q f := by
  apply Source.iso e.some
  change ∀ x (i : p.obj (u.obj x) ≅ X), ∃ (y : R) (v : x ⟶ y) (j : p.obj (u.obj y) ≅ Y),
    p.map (u.map v) ≫ j.hom = i.hom ≫ f
  intro x i
  obtain ⟨y,g,j,w⟩ := h (u.obj x) i
  obtain ⟨z,⟨c⟩⟩ := hu.essSurj.mem_essImage y
  obtain ⟨v,hv⟩ := u.map_surjective (g ≫ c.inv)
  exact ⟨z,v,p.mapIso c ≪≫ j, by simp [hv,w]⟩

lemma Target.change (h : Target p f) : Target q f := by
  apply Target.iso e.some
  change ∀ y (j : p.obj (u.obj y) ≅ Y), ∃ (x : R) (v : x ⟶ y) (i : p.obj (u.obj x) ≅ X),
    p.map (u.map v) ≫ j.hom = i.hom ≫ f
  intro y j
  obtain ⟨x,g,i,w⟩ := h (u.obj y) j
  obtain ⟨z,⟨c⟩⟩ := hu.essSurj.mem_essImage x
  obtain ⟨v,hv⟩ := u.map_surjective (c.hom ≫ g)
  exact ⟨z,v,p.mapIso c ≪≫ i, by simp [hv,w]⟩

end

variable {D E : DGCat.{0}} {q : Strict D E} {x : Diag arrow E}

lemma Source.strict (s : Source q.h x.arr) (h : q.Fib) (A : D.Obj) (e : q.obj A = x.ob false) :
    ∃ y, y.ob false = A ∧ (q.post arrow).obj y = x := by
  obtain ⟨_,g,j,w⟩ := s A (eqToIso e)
  exact source_lift h e g j w

lemma Target.strict (s : Target q.h x.arr) (h : q.Fib) (A : D.Obj) (e : q.obj A = x.ob true) :
    ∃ y, y.ob true = A ∧ (q.post arrow).obj y = x := by
  obtain ⟨_,g,i,w⟩ := s A (eqToIso e)
  exact target_lift h e g i w

end BaseChange

section RLP

variable {K L : Shape} {A B : DGCat.{0}} {p : Strict A B}

/-- Relative filling at a diagram. -/
def Raise (p : Strict A B) (r : K.Hom L) (y : Diag L B) : Prop :=
  ∀ a, (p.post K).obj a = (r.pull B).obj y →
    ∃ x, (r.pull A).obj x = a ∧ (p.post L).obj x = y

lemma raise_morita [Stable A] [Stable B] (hp : p.Fib) (r : K.Hom L)
    (m : r.Mono) (h : r.Morita) (y : Diag L B) : Raise p r y := by
  intro a e
  obtain ⟨x,rfl⟩ := Strict.TrivFib.obj_surjective ⟨r.pull_fib m A,h A⟩ a
  have := (h B).isEquivalence
  have w : (p.post K).obj ((r.pull A).obj x) = (r.pull B).obj ((p.post L).obj x) :=
    congrArg (fun F => Strict.obj F x) (p.post_pull r)
  refine hp.rlp r m _ y e x (.refl _) ((r.pull B).h.preimageIso (eqToIso (w.symm.trans e))) ?_
  rw [Iso.refl_hom,(p.post _).h.map_id,Category.id_comp]
  simp

lemma marks_mono (M : K.Marks) : M.incl.Mono :=
  ⟨fun _ _ h => h, fun _ _ _ _ h => h⟩

lemma raise_marks (cons : ∀ ⦃X Y : A.Obj⦄ (f : X ⟶ Y), IsIso (p.h.map f) → IsIso f)
    (M : K.Marks) (y : Diag M.add B) : Raise p M.incl y := by
  intro a e
  have h : M.Holds a := by
    intro i j b k
    apply cons
    rw [← p.post_arm]
    have g : M.Holds ((p.post K).obj a) := by rw [e]; exact M.holds y
    exact g b k
  refine ⟨_, M.pull_promote a h, M.injective ?_⟩
  rw [← Strict.comp_obj, ← p.post_pull, Strict.comp_obj,M.pull_promote,e]

end RLP

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
