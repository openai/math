module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed
public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RecoverWet
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Diagonal of inflation -/
namespace OAI.NumberTheory.Langlands.AG

open Langlands
open _root_.CategoryTheory Space

variable {k : Type} [Field k] {X Y Z : Space k}

lemma open_when_inherited (f : X ⟶ Y) [Mono f] {j : Z ⟶ Y}
    (hj : IsClosedMap (ptMap j))
    (hopen : IsOpen (ptMap j ⁻¹' Set.range (ptMap f)))
    (lift : ∀ {A} (y : Y A),
      (∀ {B} (φ : A ⟶ B) (z : Z B), j.app z = Y.map φ y →
          ∀ t, point z t ∈ ptMap j ⁻¹' Set.range (ptMap f)) →
      ∃ x, f.app x = y) : OpenImm f := by
  let bad := (ptMap j ⁻¹' Set.range (ptMap f))ᶜ
  let U := (ptMap j '' bad)ᶜ
  have inU : Set.range (ptMap f) ⊆ U := by
    rintro _ h ⟨q,hq,rfl⟩
    exact hq h
  have step {A} (y : Y A) (h : ∀ t, point y t ∈ U) : ∃ x, f.app x = y := by
    apply lift
    intro B φ z e t
    by_contra hf
    exact h (primeMap φ t) ⟨_,hf,by rw [ptMap_point,e,point_map]⟩


  have eq : Set.range (ptMap f) = U := by
    apply Set.Subset.antisymm inU
    rw [← range_ptMap_onSet (X:=Y) U]
    rintro _ ⟨p,rfl⟩
    cases p with
    | point A y q =>
      obtain ⟨x,e⟩ := step y.1 y.2
      exact ⟨point x q,by rw [ptMap_point,e]; rfl⟩
  exact ⟨inferInstance,eq.symm ▸ (hj bad hopen.isClosed_compl).isOpen_compl,
    fun y hy => step y (fun t => inU (hy t))⟩

lemma diag_window {f : X ⟶ Y} {W : Space k} {j : Z ⟶ X} {base : Z ⟶ W}
    (hj : ClosedImm j) (dw : OpenImm (diagonal base))
    (over : ∀ {A} (x y : Z A),
      base.app x = base.app y ↔ f.app (j.app x) = f.app (j.app y))
    (full : ∀ {A} (x : Z A) (y : X A), f.app (j.app x) = f.app y →
      ∃ v, j.app v = y)
    (ext : ∀ {A} (x y : X A), f.app x = f.app y →
      (∀ {B} (φ : A ⟶ B) (u v : Z B), j.app u = X.map φ x → j.app v = X.map φ y →
        u = v) → x = y) :
    OpenImm (diagonal f) := by
  let body : pb base base ⟶ pb f f :=
    pb.lift (pb.fst _ _ ≫ j) (pb.snd _ _ ≫ j)
      (by ext A z : 2; exact (over ..).mp z.property)


  have := hj.mono
  have sq : IsPullback (pb.fst base base) body j (pb.fst f f) := by
    refine isPullback_of_app rfl
      (fun _ _ _ he hg => Subtype.ext (Prod.ext he
        (app_injective j (congrArg (·.val.2) hg)))) ?_
    intro A x z e
    obtain ⟨y,h⟩ := full x z.val.2 ((congrArg f.app e).trans z.property)
    exact ⟨⟨(x,y),(over ..).mpr (by rw [h,e];exact z.property)⟩,
      rfl,Subtype.ext (Prod.ext e h)⟩
  have dd : IsPullback j (diagonal base) (diagonal f) body := by
    refine isPullback_of_app rfl (fun _ _ _ he _ => app_injective j he) ?_
    intro A x z e
    have h₁ : j.app z.val.1 = x := congrArg (·.val.1) e.symm
    have h₂ : j.app z.val.2 = x := congrArg (·.val.2) e.symm
    exact ⟨_,h₁,Subtype.ext (Prod.ext rfl (app_injective j (h₁.trans h₂.symm)))⟩
  have : Mono (diagonal f) :=
    (Space.mono_iff_injective _).mpr fun _ _ _ h => congrArg (·.val.1) h
  refine open_when_inherited _ (hj.base sq).universallyClosed.isClosedMap
    (dd.flip.range_ptMap ▸ dw.isOpen) ?_
  rintro A ⟨⟨x,y⟩,e⟩ hz
  suffices x = y by subst y; exact ⟨x,rfl⟩
  apply ext x y e
  intro B φ u v eu ev
  have he : base.app u = base.app v := by
    rw [over,eu,ev,f.naturality,f.naturality,e]
  let z : pb base base B := ⟨(u,v),he⟩
  obtain ⟨w,hw⟩ := dw.exists_lift_point z (dd.flip.range_ptMap.symm ▸
    hz φ z (Subtype.ext (Prod.ext eu ev)))
  exact (congrArg (·.val.1) hw.symm).trans (congrArg (·.val.2) hw)


end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory Space

variable {R : Roster} {S : Shape R}

public lemma Reed.diagonal (r : Reed S) (h : ClosedImm r.layer.spIncl)
    (hd : OpenImm (Space.diagonal r.base)) :
    OpenImm (Space.diagonal r.layer.forget) := by
  let O := r.layer
  let i := (asIso r.openDry).symm
  let j := i.hom ≫ O.spIncl
  have hj : ClosedImm j := (ClosedImm.of_isIso _).comp h
  have wipe {A} (x : r.Y A) : O.forget.app (j.app x) = ((0 : R.Coord _),r.base.app x) := by
    have hy : r.dry (i.hom.app x) = x := congrArg (fun f => f.app x) i.hom_inv_id
    exact Prod.ext (i.hom.app x).property
      ((r.dry_over _).symm.trans (congrArg _ hy))
  have back {A} (y : O.space A) (e : O.t.app y = (0 : R.Coord _)) :
      ∃ u, j.app u = y :=
    ⟨i.inv.app ⟨y,e⟩,congrArg (fun f => (f.app ⟨y,e⟩).val) i.inv_hom_id⟩
  apply diag_window hj hd
  · intro A x y; rw [wipe,wipe]
    exact ⟨fun e => Prod.ext rfl e,congrArg Prod.snd⟩
  · intro A x y e; exact back y (congrArg Prod.fst (e.symm.trans (wipe x)))
  · intro A x y h ext
    have ht : O.t.app x = O.t.app y := congrArg Prod.fst h
    refine r.eq_of_wet h ?_
    intro B φ e
    obtain ⟨u,eu⟩ := back (O.space.map φ x) ((O.t.naturality ..).trans e)
    obtain ⟨v,ev⟩ := back (O.space.map φ y) (by rw [O.t.naturality,← ht];exact e)
    exact eu.symm.trans ((congrArg _ (ext _ u v eu ev)).trans ev)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall

