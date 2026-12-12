module

public import OAI.NumberTheory.Transcendence.Deep.Et.Square
public import OAI.NumberTheory.Transcendence.Geo.Topos.OverSliceBC
import OAI.NumberTheory.Transcendence.Geo.Topos.ProductShape

/-!
# Étale slice

Each étale morphism presents its site as a slice. Consequences:
étale base change, pullback of Godement, surjectivity to opens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory AlgebraicGeometry
open Function (Bijective)

variable {X Y X' Y' : Scheme.{0}}

namespace EtSite

lemma injective_map (f : X ⟶ Y) [Mono f] :
    Function.Injective (map f) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  obtain rfl : i = j := congrArg OverPoint.idx e
  exact congrArg _ ((cancel_mono f).mp (eq_of_heq (OverPoint.mk.inj e).2))

/-- Piece tautological for an étale arrow. -/
abbrev tautPiece (f : X ⟶ Y) [Etale f] :
    Sh.Piece (map f) ((EtSite Y).yon (Scheme.EtChart.of f)) (Sh.const _ Unit) :=
  OverSite.tautPiece EtField.sp (Scheme.EtChart.of f)

lemma isSlice (f : X ⟶ Y) [Etale f]
    {U : Sh (EtSite Y)} {V : Sh (EtSite X)} {k : Sh.Piece (map f) U V}
    (hk : Bijective k.total) :
    k.IsSlice :=
  OverSite.isSlice (by infer_instance) hk

lemma isSlice_tautPiece (f : X ⟶ Y) [Etale f] :
    (tautPiece f).IsSlice :=
  OverSite.isSlice_tautPiece EtField.sp (Scheme.EtChart.of f)

variable {j : X' ⟶ X} {g : X' ⟶ Y'} {f : X ⟶ Y} {i : Y' ⟶ Y} [Etale i]
    (sq : IsPullback j g f i) (A : CxSh (EtSite X))

lemma push_bc_etale : Geom.PushBaseChange (cart sq) A :=
  OverSite.push_bc_chart @Etale EtField.sp sq inferInstance A

lemma isPull_bc_etale : (Geom.bcArrow (cart sq) A).IsPull :=
  OverSite.isPull_bc_chart @Etale EtField.sp sq inferInstance A

lemma bc_etale : Geom.BaseChange (cart sq) A :=
  OverSite.bc_chart @Etale EtField.sp sq inferInstance A

end EtSite

namespace CxSh.Arrow

variable {A : CxSh (EtSite Y)} {B : CxSh (EtSite X)} {u : A.Arrow B}

private lemma slice_aux (f : X ⟶ Y) [Etale f] (e : u.base = EtSite.map f) :
    ∃ k : Sh.Piece u.base ((EtSite Y).yon (Scheme.EtChart.of f)) (Sh.const _ Unit),
      k.IsSlice := by
  rw [e]
  exact ⟨_, EtSite.isSlice_tautPiece f⟩

namespace IsPull

variable (h : u.IsPull) (f : X ⟶ Y)
include h

lemma god_etale [Etale f] (e : u.base = EtSite.map f) : u.god.IsPull := by
  obtain ⟨_,hk⟩ := slice_aux f e
  exact fun p => u.bijective_god_of_slice hk (fun q _ => h q) p ()

lemma dataMap_etale [Etale f] (e : u.base = EtSite.map f) (p i) :
    Bijective (u.dataMap p i) := by
  obtain ⟨_,hk⟩ := slice_aux f e
  exact h.dataMap_of_slice hk p () i

lemma rg_surjective_open [IsOpenImmersion f] (e : u.base = EtSite.map f) (i) :
    Function.Surjective (u.rg.f i) :=
  Cx.ProductShape.surjective (fun p => match_rg p (h.dataMap_etale f e p))
    (by rw [e]; exact EtSite.injective_map f) i

end IsPull
end CxSh.Arrow
end OAI.NumberTheory.Transcendence
