module

public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeF
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Tactic.Abel

/-!
# Acyclic models

A natural chain homotopy construction for diagrams of complexes. We
formulate the source condition as a lifting property for natural
transformations. In a key case terms are corepresented by models (or sums
of such); only corepresentability up to retract is needed.
-/

public section
noncomputable section

open CategoryTheory

universe u
namespace OAI.NumberTheory.Transcendence.Cx.AcyclicModels

variable {C : Type*} [Category* C] {I : Type*}

/-- The term T has a lifting property along d, relative to tests on M. -/
@[expose]
def Lifts (M : I → C) (T : C ⥤ AddCommGrpCat.{u})
    {U V : C ⥤ AddCommGrpCat.{u}} (d : U ⟶ V) : Prop :=
  ∀ a : T ⟶ V,
    (∀ i x, ∃ y, d.app (M i) y = a.app (M i) x) →
    ∃ b : T ⟶ U, ∀ A x, d.app A (b.app A x) = a.app A x

variable {M : I → C} {T U V : C ⥤ AddCommGrpCat.{u}} {d : U ⟶ V}

lemma Lifts.of_corep [Preadditive C] [U.Additive] (i : I)
    (x : T.obj (M i)) (r : ∀ A, T.obj A →+ (M i ⟶ A))
    (nat : ∀ {A B} (f : A ⟶ B) z, r B (T.map f z) = r A z ≫ f)
    (ret : ∀ A z, T.map (r A z) x = z) :
    Lifts M T d := by
  intro a h
  obtain ⟨y,hy⟩ := h i x
  refine ⟨{
    app A := AddCommGrpCat.ofHom {
      toFun z := U.map (r A z) y
      map_zero' := by simp
      map_add' _ _ := by simp
    }
    naturality A B f := by ext z; simp [nat]
  }, ?_⟩
  intro A z
  change d.app A (U.map _ y) = _
  rw [NatTrans.naturality_apply, hy, ← NatTrans.naturality_apply, ret]

lemma Lifts.of_zero (h : ∀ A, Subsingleton (T.obj A)) :
    Lifts M T d :=
  fun _ _ => ⟨0, fun A x => by rw [(h A).allEq x 0]; simp⟩

@[expose, implicit_reducible]
def term (P : C ⥤ Cx) (i : ℤ) : C ⥤ AddCommGrpCat where
  obj A := (P.obj A).E i
  map f := AddCommGrpCat.ofHom ((P.map f).f i)
  map_id _ := by rw [P.map_id]; rfl
  map_comp _ _ := by rw [P.map_comp]; rfl

instance [Preadditive C] (P : C ⥤ Cx) [P.Additive] (i : ℤ) : (term P i).Additive where
  map_add := by intro _ _ _ _; simp [term]; rfl

@[expose]
def differential (P : C ⥤ Cx) (i : ℤ) : term P (i-1) ⟶ term P i where
  app A := AddCommGrpCat.ofHom ((P.obj A).d (by omega))
  naturality _ _ f := ConcreteCategory.hom_ext _ _ ((P.map f).comm _)

variable {P Q : C ⥤ Cx.{u}} (n : ℤ) (f g : P ⟶ Q)

private def error (i : ℤ) (t : term P (i+1) ⟶ term Q (i+1-1)) :
    term P i ⟶ term Q i where
  app A := AddCommGrpCat.ofHom <|
    (f.app A).f i - (g.app A).f i -
      ((Q.obj A).reindex (by omega)).comp ((t.app A).hom.comp ((P.obj A).d rfl))
  naturality A B l := by
    ext x
    have h (y) : t.app B ((P.map l).f (i+1) y) = (Q.map l).f (i+1-1) (t.app A y) :=
      NatTrans.naturality_apply t l y
    simp only [term, AddCommGrpCat.coe_comp, Function.comp_apply, AddCommGrpCat.hom_ofHom,
      AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, Hom.comm, h, map_sub,
      naturality_apply, Hom.f_reindex]

private def step (i : ℤ) : term P i ⟶ term Q (i-1) :=
  if _ : i ≤ n then
    Classical.epsilon (fun s => ∀ A x, (differential Q i).app A (s.app A x) =
      (error f g i (step (i+1))).app A x)
  else 0
termination_by (n+1-i).toNat
decreasing_by omega

/-- Homotopy by acyclic models. P is concentrated in degrees ≤ n; higher
(= cochain degree < n) homology of Q vanishes on models, and f,g agree
on degree n homology on models. -/
theorem homotopic (M : I → C)
    (bound : ∀ A, (P.obj A).IsLE n)
    (lifts : ∀ i ≤ n, Lifts M (term P i) (differential Q i))
    (acyc : ∀ m i, i < n → Subsingleton ((Q.obj (M m)).H i))
    (agree : ∀ m, (f.app (M m)).H n = (g.app (M m)).H n) :
    Nonempty (HomotopyF f g) := by
  let S (i : ℤ) (A : C) : (P.obj A).E i →+ (Q.obj A).E (i-1) :=
    ((step n f g i).app A).hom
  have main (i : ℤ) (A : C) (x : (P.obj A).E i) :
      (Q.obj A).d (sub_add_cancel _ _) (S i A x) =
        (f.app A).f i x - (g.app A).f i x -
          (Q.obj A).reindex (by omega) (S (i+1) A ((P.obj A).d rfl x)) := by
    induction i using step.induct n generalizing A with
    | case1 i hi ih =>
      suffices ∀ A x, (differential Q i).app A ((step n f g i).app A x) =
          (error f g i (step n f g (i+1))).app A x from this A x
      rw [step, dite_eq_left hi]
      refine Classical.epsilon_spec (lifts i hi (error f g i (step n f g (i+1))) ?_)
      intro m z
      change (P.obj (M m)).E i at z
      change ∃ y, (Q.obj (M m)).d (sub_add_cancel _ _) y =
        (f.app (M m)).f i z - (g.app (M m)).f i z -
          (Q.obj (M m)).reindex (by omega) (S (i+1) _ ((P.obj (M m)).d rfl z))
      rw [← bdry_iff]
      rcases hi.eq_or_lt with rfl|lt
      · have hz : (P.obj (M m)).Cycle z := (bound _ _ (by omega)).allEq _ _
        rw [hz.d_zero, map_zero, map_zero, sub_zero, ← cl_eq_cl (hz.map _) (hz.map _),
          ← Hom.H_cl _ hz, ← Hom.H_cl _ hz, agree]
      · rw [← cl_eq_zero]
        · exact (acyc _ _ lt).allEq _ _
        · rw [cycle_iff rfl, map_sub, map_sub, Hom.comm, Hom.comm, d_reindex, ih, Cx.d_d,
            map_zero, map_zero, sub_zero, sub_self]
    | case2 i hi =>
      rw [(bound A i (by omega)).allEq x 0]
      simp
  refine ⟨{
    app A := {
      s i := S i A
      s_d := ?_
    }
    naturality := fun l _ x => NatTrans.naturality_apply (step n f g _) l x
  }⟩
  intro i j h x
  subst j
  have e := congrArg ((Q.obj A).reindex (show i = i+1-1 by omega)) (main i A x)
  rw [map_sub, reindex_reindex, reindex_refl, reindex_d] at e
  rw [e]
  abel

end OAI.NumberTheory.Transcendence.Cx.AcyclicModels
