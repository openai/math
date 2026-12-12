module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WDiag
public import OAI.NumberTheory.Transcendence.Geo.Topos.Subquot
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG
import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact

/-!
# Weight-filtered RΓ

Given an increasing filtration by subcomplexes on a CxSh, form
the filtered complex of global cochains with graded pieces the
global cochains of the graded pieces. Similarly on diagrams.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open Deligne CategoryTheory

universe u v

namespace CxSh

variable {S : Site.{u}}

abbrev WFil (X : CxSh S) := ℤ →o X.Subcomplex

@[implicit_reducible]
def Rfil {X : CxSh S} (W : X.WFil) : WObj where
  tot := X.Rsections
  W m := (W m).cx.Rsections
  gr m := ((W m).subquot (W (m-1))).Rsections
  inc m := (W m).ι.rg
  up m := (Subcomplex.inclusion (W.monotone (show m-1 ≤ m by omega))).rg
  π m := ((W m).πsq (W (m-1))).rg
  inj m := (W m).shortExact.rg.inj
  up_inc m := by
    change Cx.Hom.comp _ _ = _
    rw [← Hom.rg_comp, Subcomplex.ι_inclusion]
  exact m := (Subcomplex.shortExact_subquot _).rg

variable {T : Site.{u}} {X : CxSh.{u,v} S}

@[implicit_reducible]
def Arrow.Rfil {Y : CxSh.{u,v} T} (f : X.Arrow Y) {W : X.WFil} {V : Y.WFil}
    (h : ∀ m, f.MapsTo (W m) (V m)) : Rfil W ⟶ Rfil V where
  tot := f.rg
  W m := (f.restrict (h m)).rg
  gr m := (f.subquot (h m) (h (m-1))).rg
  inc_comm m := by
    change f.rg.comp (W m).ι.rg = (V m).ι.rg.comp _
    rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, Arrow.ι_restrict]
  π_comm m := by
    change Cx.Hom.comp _ ((W m).πsq _).rg = ((V m).πsq _).rg.comp _
    rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, Arrow.subquot_πsq]

@[implicit_reducible]
def Hom.Rfil {Y : CxSh.{u,v} S} (f : X.Hom Y) {W : X.WFil} {V : Y.WFil}
    (h : ∀ m, f.MapsTo (W m) (V m)) : Rfil W ⟶ Rfil V where
  tot := f.rg
  W m := (f.restrict (h m)).rg
  gr m := (f.subquot (h m) (h (m-1))).rg
  inc_comm m := by
    change f.rg.comp (W m).ι.rg = (V m).ι.rg.comp _
    rw [← Hom.rg_comp, ← Hom.rg_comp, Hom.ι_restrict]
  π_comm m := by
    change Cx.Hom.comp _ ((W m).πsq _).rg = ((V m).πsq _).rg.comp _
    rw [← Hom.rg_comp, ← Hom.rg_comp, Hom.subquot_πsq]

namespace WFil

@[implicit_reducible]
def trunc (X : CxSh S) : X.WFil :=
  ⟨X.truncLE, fun _ _ => truncLE.mono⟩

structure Positive (W : X.WFil) : Prop where
  nonneg : X.IsGE 0
  bot (m) (h : m < 0) (p : S.pt) (n : ℤ) : (W m) p n = ⊥
  top (m n : ℤ) (h : n < m) (p : S.pt) : (W m) p n = ⊤

lemma Positive.Rfil {W : X.WFil} (h : Positive W) : (Rfil W).Positive where
  nonneg := h.nonneg.Rsections
  bot m hm n := by
    have g : (W m).cx.IsGE (n+1) :=
      fun p i _ => ((W m) p).cx_zero_iff.mpr (h.bot m hm p i)
    exact g.Rsections n (by omega)
  top m n hn x := by
    have g : (W m).quot.IsGE m :=
      fun p i hi => ((W m) p).quot_zero_iff.mpr (h.top _ _ hi p)
    exact ((W m).shortExact.rg.exact n x).mp
      (@Subsingleton.elim _ (g.Rsections _ hn) _ _)

lemma positive_trunc (h : X.IsGE 0) : Positive (trunc X) where
  nonneg := h
  bot m hm p n := by
    apply ((X.truncLE m) p).cx_zero_iff.mp
    by_cases hn : n < 0
    · exact (X.truncLE m).isGE_cx h p _ hn
    · exact truncLE.isLE p n (by omega)
  top m n hn p := by
    change (X.truncLE m) p n = ⊤
    rw [truncLE.stalk, Cx.truncLE.obj_of_lt hn]

end WFil
end CxSh

namespace Coeffs

variable {I : Type*} {J : Type*} [Category* I] [Category* J]
  {S : Sites.{u} J}

abbrev WFil (X : Coeffs S) := ℤ →o X.Subcomplex

namespace WFil

@[implicit_reducible]
def obj {X : Coeffs S} (W : X.WFil) (i) : (X.obj i).WFil :=
  ⟨fun m => W m i, fun _ _ h => W.monotone h i⟩

@[implicit_reducible]
def pre {X : Coeffs S} (W : X.WFil) (F : I ⥤ J) : (X.pre F).WFil :=
  ⟨fun m => (W m).pre F, fun _ _ h i => W.monotone h (F.obj i)⟩

@[implicit_reducible]
def trunc (X : Coeffs S) : X.WFil :=
  ⟨X.truncLE, fun _ _ => truncLE.mono⟩

end WFil

@[implicit_reducible]
def Rfil {X : Coeffs S} (W : X.WFil) : WDiag Jᵒᵖ where
  tot := X.Rsections
  W m := (W m).cx.Rsections
  gr m := ((W m).subquot (W (m-1))).Rsections
  inc m := (W m).ι.rg
  up m := (Subcomplex.inclusion (W.monotone (show m-1 ≤ m by omega))).rg
  π m := ((W m).πsq (W (m-1))).rg
  inj m i := (CxSh.Rfil (W.obj i.unop)).inj m
  inc_up m := by rw [← Hom.rg_comp, Subcomplex.ι_inclusion]
  exact m i := (CxSh.Rfil (W.obj i.unop)).exact m

variable {T : Sites.{u} J} {X : Coeffs.{u,v} S}

lemma Rfil_obj (W : X.WFil) (i) :
    (Rfil W).obj i = CxSh.Rfil (W.obj i.unop) := rfl

@[implicit_reducible]
def Arrow.Rfil {Y : Coeffs.{u,v} T} (f : X.Arrow Y) {W : X.WFil} {V : Y.WFil}
    (h : ∀ m, f.MapsTo (W m) (V m)) : Rfil W ⟶ Rfil V where
  tot := f.rg
  W m := (f.restrict (h m)).rg
  gr m := (f.subquot (h m) (h (m-1))).rg
  inc_comm m := by
    change f.rg.comp (W m).ι.rg = (V m).ι.rg.comp _
    rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, Arrow.ι_restrict]
  π_comm m := by
    change Cx.NatX.comp _ ((W m).πsq _).rg = ((V m).πsq _).rg.comp _
    rw [← Hom.rg_arrow, ← Hom.rg_arrow, ← Arrow.rg_comp, ← Arrow.rg_comp, Arrow.subquot_πsq]

@[implicit_reducible]
def Hom.Rfil {Y : Coeffs.{u,v} S} (f : X.Hom Y) {W : X.WFil} {V : Y.WFil}
    (h : ∀ m, f.MapsTo (W m) (V m)) : Rfil W ⟶ Rfil V where
  tot := f.rg
  W m := (f.restrict (h m)).rg
  gr m := (f.subquot (h m) (h (m-1))).rg
  inc_comm m := by
    change f.rg.comp (W m).ι.rg = (V m).ι.rg.comp _
    rw [← Hom.rg_comp, ← Hom.rg_comp, Hom.ι_restrict]
  π_comm m := by
    change Cx.NatX.comp _ ((W m).πsq _).rg = ((V m).πsq _).rg.comp _
    rw [← Hom.rg_comp, ← Hom.rg_comp, Hom.subquot_πsq]

lemma Rfil_positive {W : X.WFil} (h : ∀ i, (W.obj i).Positive) :
    (Rfil W).Positive := fun i => by
  rw [Rfil_obj]
  exact (h _).Rfil

end Coeffs
end OAI.NumberTheory.Transcendence
