module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesView
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique

/-!
# Universality across dense presentations and base field relabelings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace


variable {k l : Type} [CommRing k] [CommRing l] {D : Display k} {E : Display l}
  {e : Retag k l} {G : Type} [Group G] [TopologicalSpace G]

@[simp] theorem View.locMap_map (F : View e D E) {X Y} (f : X ⟶ Y) :
    locMap (F.map f) = locMap f := by
  unfold locMap
  rw [F.base_map]
  rfl

/-- Restrict framed torsor. -/
def TransLaw.view (T : TransLaw E G) (F : View e D E) : TransLaw D G where
  trans f := T.trans (F.map f)
  trans_id _ _ := by rw [F.map_id, T.trans_id]
  trans_comp _ _ _ := by rw [F.map_comp, T.trans_comp, F.locMap_map]

namespace View

variable (F : View e D E) [IsSite D] [IsSite E] [IsDenseView F]

theorem section_ext {P : E.Psh} (s : Presheaf.IsSheaf E.J P) {Y : E.Test}
    {a b : P.obj (op Y)}
    (h : ∀ {X} (f : F.obj X ⟶ Y), P.map f.op a = P.map f.op b) :
    a = b := by
  apply yonedaEquiv.symm.injective
  apply (F.whiskerLeft_bijective _ _ s).1
  ext X f
  exact h f

theorem extend_section {P : E.Psh} (s : Presheaf.IsSheaf E.J P) {Y : E.Test}
    (a : ∀ {X}, (F.obj X ⟶ Y) → P.obj (op (F.obj X)))
    (h : ∀ {X X'} (f : X ⟶ X') (g : F.obj X' ⟶ Y),
      a (F.map f ≫ g) = P.map (F.map f).op (a g)) :
    ∃ b, ∀ {X} (g : F.obj X ⟶ Y), P.map g.op b = a g := by
  obtain ⟨α, eq⟩ := (F.whiskerLeft_bijective (yoneda.obj Y) P s).2
    ⟨fun _ => ↾fun g => a g, fun _ _ f => by ext g; exact h _ _⟩
  refine ⟨yonedaEquiv α, fun {X} g => ?_⟩
  change (yonedaEquiv.symm (yonedaEquiv α)).app _ g = _
  rw [Equiv.symm_apply_apply]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app eq (op X)) g

section
omit [Group G]

theorem map_ext {Y : E.Test} {a b : C(Y.base.space, G)}
    (h : ∀ {X} (f : F.obj X ⟶ Y), a.comp (locMap f) = b.comp (locMap f)) : a = b :=
  congrArg ULift.down (F.section_ext (isSheaf_bracket E G) (Y := Y)
    (a := ⟨a⟩) (b := ⟨b⟩) (fun f => ULift.ext _ _ (h f)))

theorem extend_map {Y : E.Test}
    (a : ∀ {X}, (F.obj X ⟶ Y) → C(X.base.space, G))
    (h : ∀ {X X'} (f : X ⟶ X') (g : F.obj X' ⟶ Y),
      a (F.map f ≫ g) = (a g).comp (locMap f)) :
    ∃ b : C(Y.base.space, G), ∀ {X} (g : F.obj X ⟶ Y), b.comp (locMap g) = a g := by
  obtain ⟨b,hb⟩ := F.extend_section (Y := Y) (isSheaf_bracket E G) (fun g => ⟨a g⟩)
    (fun f g => by
      refine ULift.ext _ _ ?_
      change a (F.map f ≫ g) = (a g).comp (locMap (D := E) (F.map f))
      rw [F.locMap_map]
      exact h f g)
  exact ⟨b.down, fun g => congrArg ULift.down (hb g)⟩

end

variable [IsTopologicalGroup G]

/-- Every torsor on D comes from one on E. -/
theorem torsor_descent (P : Torsor D G) :
    ∃ (Q : Torsor E G) (t : ∀ X, Q.obj (F.obj X) ≃ P.obj X),
      (∀ {X} p g, t X (Q.act p g) = P.act (t X p) g) ∧
      ∀ {X Y} (f : X ⟶ Y) p, t X (Q.res (F.map f) p) = P.res f (t Y p) := by
  obtain ⟨S, sh, ⟨i⟩⟩ : ∃ S : E.Psh, Presheaf.IsSheaf E.J S ∧
      Nonempty (F.functor.op ⋙ S ≅ P.presheaf) := by
    have := F.restrictSheaf_isEquivalence (Type 1)
    let S := (F.restrictSheaf (Type 1)).objPreimage ⟨P.presheaf, P.isSheaf⟩
    exact ⟨S.obj, S.property, ⟨(sheafToPresheaf _ _).mapIso
      ((F.restrictSheaf (Type 1)).objObjPreimageIso ⟨P.presheaf, P.isSheaf⟩)⟩⟩
  let t (X) : S.obj (op (F.obj X)) ≃ P.obj X := (i.app (op X)).toEquiv
  have n {X Y} (f : X ⟶ Y) p : t X (S.map (F.map f).op p) = P.res f (t Y p) :=
    ConcreteCategory.congr_hom (i.hom.naturality f.op) p
  let d {Y X} (g : F.obj X ⟶ Y) p := t X (S.map g.op p)
  have dc {X Y Z} (g : F.obj X ⟶ Y) (h : Y ⟶ Z) p : d (g ≫ h) p = d g (S.map h.op p) := by
    simp [d]
  have dn {X X' Y} (f : X ⟶ X') (g : F.obj X' ⟶ Y) p :
      d (F.map f ≫ g) p = P.res f (d g p) := (dc ..).trans (n ..)
  have ext {Y} {a b : S.obj (op Y)}
      (h : ∀ {X} (g : F.obj X ⟶ Y), d g a = d g b) : a = b :=
    F.section_ext sh fun g => (t _).injective (h g)
  have aux (Y) (p) (a : C(Y.base.space, G)) :
      ∃ q : S.obj (op Y), ∀ {X} (g : F.obj X ⟶ Y),
        d g q = P.act (d g p) (a.comp (locMap g)) := by
    obtain ⟨q,h⟩ := F.extend_section sh (Y := Y)
      (fun {X} g => (t X).symm (P.act (d g p) (a.comp (locMap g)))) (fun f g => by
        apply (t _).injective
        rw [Equiv.apply_symm_apply, n, Equiv.apply_symm_apply, dn, P.res_act, locMap_comp, F.locMap_map]
        rfl)
    exact ⟨q, fun {X} g => (t X).eq_symm_apply.mp (h g)⟩
  choose act hx using aux
  let Q : Torsor E G := {
    presheaf := S
    isSheaf := sh
    act := act _
    natural f _ _ := ext fun g => by rw [← dc, hx, hx, dc, locMap_comp]; rfl
    act_one _ := ext fun g => by rw [hx]; exact P.act_one _
    act_mul _ _ _ := ext fun g => by rw [hx, hx, hx]; rw [← P.act_mul]; rfl
    regular {Y} p := by
      constructor
      · intro a b h
        apply F.map_ext
        intro X g
        apply (P.regular (d g p)).1
        rw [← hx, ← hx]
        exact congrArg _ h
      · intro q
        obtain ⟨a,h⟩ := F.extend_map (Y := Y) (fun g => P.coord (d g p) (d g q)) (fun f g => by
          rw [dn, dn, P.coord_res])
        exact ⟨a, ext fun g => by rw [hx, h, P.act_coord]⟩
    inhabit Y := by
      refine (F.hit Y).bind ?_
      rintro Z f ⟨X,g,_,_⟩
      have loc : Locally (F.obj X) (fun W _ => Nonempty (S.obj (op W))) :=
        F.mapLocally (P.inhabit X) fun {X'} _ ⟨p⟩ _ k => ⟨S.map k.op ((t X').symm p)⟩
      exact loc.pull g
  }
  refine ⟨Q,t, fun {X} p a => ?_, n⟩
  simpa [d] using hx _ p a (𝟙 _)

end View

variable [IsTopologicalGroup G] [IsSite D] [IsSite E]

/-- A universally classifying transport remains such after pulling back along a
dense view, even across a base relabeling. -/
theorem Universal.view {T : TransLaw E G} (U : Universal T) (F : View e D E)
    [IsDenseView F] : Universal (T.view F) where
  versal P := by
    obtain ⟨Q,t,a,n⟩ := F.torsor_descent P
    obtain ⟨φ,⟨s⟩⟩ := U.versal Q
    refine ⟨φ, ⟨⟨fun X => t X (s.val _), fun f => ?_⟩⟩⟩
    rw [← n, s.natural, a]
    rfl
  fixed {M} _ _ A s := by
    let ss : (F.functor.op ⋙ T.assoc A).sections := ⟨fun X => ⟨s.val X.unop⟩, by
      intro X Y f
      refine ULift.ext _ _ (ContinuousMap.ext fun x => ?_)
      change A.ap (T.trans (F.map f.unop) x)
        (s.val _ (locMap (D := E) (F.map f.unop) x)) = s.val _ x
      rw [F.locMap_map]
      exact s.natural _ _⟩
    obtain ⟨r,hr⟩ := (F.sections_bijective (T.assoc A) (T.isSheaf_assoc A)).2 ss
    let t : T.Section A := ⟨fun Y => (r.1 (op Y)).down,
      fun f x => congrArg (fun z => z.down x) (r.2 f.op)⟩
    obtain ⟨m, ⟨fixed,eq⟩,_⟩ := U.fixed A t
    have e (X : D.Test) : t.val (F.obj X) = s.val X :=
      congrArg (fun z => (z.1 (op X)).down) hr
    have e' (X) (x) : s.val X x = m := by rw [← e, eq]
    refine ⟨m, ⟨fixed, e'⟩, fun m' h => ?_⟩
    obtain ⟨Y,⟨y⟩⟩ := U.hasTest
    have : ContinuousMap.const Y.base.space m' = .const _ m :=
      F.map_ext (fun {X} _ => ContinuousMap.ext fun x => (h.2 X x).symm.trans (e' X x))
    exact congrArg (fun z => z y) this

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
