module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge.Crossing
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Lens
import OAI.NumberTheory.Langlands.Active.ActiveBasic

/-!
# The bridge lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac
open Filter

namespace Lineup

variable {I : Type} {U : UFrame I} (R : Lineup U)
variable [Serre.Available.{0}]

lemma map_wl (X Y Z) (f : R.Arr X Y) :
    R.map (Z ⊗ₒ X) (Z ⊗ₒ Y) (fun i => (R.B i).A.wl _ (f i)) =
      R.port.active.wl Z (R.map X Y f) := by
  change R.map (Z ⊗ₒ X) (Z ⊗ₒ Y)
    (fun i => R.passive _ _ (tBraid Z X).hom i ≫ₐ (R.B i).A.wr (f i) _ ≫ₐ
      R.passive _ _ (tBraid Z Y).inv i) = _
  erw [R.map_seq _ (X ⊗ₒ Z), R.map_seq _ (Y ⊗ₒ Z), map_passive, map_passive,
    R.map_wr X Y Z]
  rfl

end Lineup

namespace Bridge
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {l : Bridge U}
  (M : l.Mount) {X Y Z : l.B.N} {X' Y' Z' : l.Seq}
  (x : l.Cross X X') (y : l.Cross Y Y') (z : l.Cross Z Z')

lemma map_wl (f : l.B.Arr X Y) (Z) :
    l.e.map (l.B.A.wl Z f) = l.p.active.wl Z (l.e.map f) := by
  rw [Active.wl, Bench.Eye.map_seq, Bench.Eye.map_seq, (l.A.socket l.v).fit.map_wr]
  rfl

namespace Mount

def blueprint : Lens.Blueprint l.e U l.R.e where
  E := M.E
  r := 1
  r_pos := zero_lt_one
  scales := M.scales
  Cross := l.Cross
  clasp := M.clasp
  unit := l.unit
  tensor := Cross.tensor

lemma pas0 (f : Mor X Y) (g : Mor x.thread y.thread)
    (hf : M.lift x y (l.e.eval.map f) = l.R.eval.map g) :
    M.blueprint.pas0 x y f (fun i => (Bench.fiber U l.R.B i).map g) :=
  (l.R.map_passive _ _ g).trans hf.symm

def Fraction {X Y} (a : Mor (l.R.eval X) (l.R.eval Y))
    (b : Mor (l.R.eval X) (l.R.eval X))
    (c : Mor (l.R.eval X) (l.R.eval Y)) : Prop :=
  b.IsIso ∧ b ≫ₐ a = c

lemma Fraction.wr {X Y} {a b c} (h : Fraction (l := l) (X := X) (Y := Y) a b c) (Z) :
    Fraction (l.R.port.active.wr a Z) (l.R.port.active.wr b Z)
      (l.R.port.active.wr c Z) :=
  ⟨(l.R.port.active.wrIso h.1.iso Z).hom_isIso, by rw [← Active.wr_seq, h.2]⟩

lemma Fraction.wl {X Y} {a b c} (h : Fraction (l := l) (X := X) (Y := Y) a b c) (Z) :
    Fraction (l.R.port.active.wl Z a) (l.R.port.active.wl Z b)
      (l.R.port.active.wl Z c) :=
  ⟨(l.R.port.active.wlIso Z h.1.iso).hom_isIso, by rw [← Active.wl_seq, h.2]⟩

lemma sail0 (f) (p) (g) : M.blueprint.sail0 x y f p g ↔
    Fraction (M.lift x y (l.e.map f))
      (l.R.map x.thread x.thread p) (l.R.map x.thread y.thread g) :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

lemma sound : M.blueprint.Sound where
  wr {X Y Z X' Y' Z' x y f p g} z h := by
    change l.Cross X X' at x
    change l.Cross Y Y' at y
    change l.Cross Z Z' at z
    apply (M.sail0 (x.tensor z) (y.tensor z) ..).mpr
    erw [(l.A.socket l.v).fit.map_wr, M.lift_wr, l.R.map_wr x.thread x.thread z.thread p,
      l.R.map_wr x.thread y.thread z.thread g]
    exact ((M.sail0 x y f p g).mp h).wr z.thread
  wl {Z X Y Z' X' Y' x y f p g} z h := by
    change l.Cross X X' at x
    change l.Cross Y Y' at y
    change l.Cross Z Z' at z
    apply (M.sail0 (z.tensor x) (z.tensor y) ..).mpr
    erw [map_wl, M.lift_wl, l.R.map_wl x.thread x.thread z.thread p,
      l.R.map_wl x.thread y.thread z.thread g]
    exact ((M.sail0 x y f p g).mp h).wl z.thread
  assoc x y z := M.pas0 _ _ _ _ (M.lift_assoc x y z)
  braid x y := M.pas0 _ _ _ _ (M.lift_braid x y)
  lunit x := M.pas0 _ _ _ _ (M.lift_lunit x)
  runit x := M.pas0 _ _ _ _ (M.lift_runit x)

def lens : Lens l.e U l.R.e := ⟨M.blueprint, M.sound⟩

lemma pas (f : Mor X Y) (g : Mor x.thread y.thread)
    (hf : M.lift x y (l.e.eval.map f) = l.R.eval.map g) :
    M.lens.Pas x y f (fun i => (Bench.fiber U l.R.B i).map g) :=
  M.pas0 x y f g hf

end Mount
end Bridge
end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
