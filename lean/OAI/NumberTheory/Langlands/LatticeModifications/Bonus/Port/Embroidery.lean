module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flame
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.United.LightUp

/-! # Agreement across the whole pencil -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
open _root_.CategoryTheory DG Emission PIT Supply Licence FullTest
open Probe
open Pair.Illum

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable {P : Port K T} {s : ℕ → ℕ} {Y : Mint P.heart} {π : (I → Tokens) → Prop}
  {m : Seal.Mode} {e : P.Extension} {z : P.Sibling m e}

-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

/-- Comparing the whole pencil. -/
def Embroidery
    (x : P.bill.studio.Sightline P.F.cone m Y) (w : P.Monitor s Y π z)
    {σ : Type} [Fintype σ] {d : σ → ℕ} {c : Lab.Stencil σ P.F}
    {l : (small P).test.Pencil d c} {r : (studio P π).test.Pencil d c}
    (mch : ((small P).film l).Match ((studio P π).film r)) : Prop :=
  let f := P.bill.studio.look Y P.F.cone m
  ∃ b : P.bill.studio.sight P.F.cone m Y ⋙ (Functor.whiskeringLeft ..).obj l.f ≅
      (w.view.h ⋙ (studio P π).test.observe Y.metal.C) ⋙ (Functor.whiskeringLeft ..).obj r.f,
    (∀ t,
      let α : P.bill.studio.seen P.F.cone m Y (l.f.obj t) ≅ w.seen (r.f.obj t) :=
        Functor.isoWhiskerRight b ((evaluation ..).obj t)
      (Gear.studio P.bill.studio P.F.cone m Y (l.f.obj t)).Gel (w.gear (r.f.obj t)) α ∧
        ∀ j h, α.hom.app (P.earned m j) ≫ (w.iso j (r.f.obj t) h).hom =
          (x.iso (P.key j) (l.f.obj t) (mch.live h)).hom ≫ Y.up.map (mch.iso j t h).hom) ∧
    (∀ [CanvasLaw], ∃ i : (f ≫ l.light Y.metal).h ≅ (w.flame r).h,
      (Gear.ofMap (f ≫ l.light Y.metal)).Gel (Gear.ofMap (w.flame r)) i ∧
        b = (Watch.lightIso f l).symm ≪≫
          Functor.isoWhiskerRight i (Y.metal.portrait d).view ≪≫ w.sightIso r)

def Embroidered (P : Port K T) (s : ℕ → ℕ) :=
  ∀ (Y : Mint P.heart), Y.Good 1 →
    ∀ {π}, (stock P π).Arsenal s →
      ∀ {m : Seal.Mode} {e : P.Extension}, e.Certified →
        ∀ {z : P.Sibling m e}
          (x : P.bill.studio.Sightline P.F.cone m Y) (w : P.Monitor s Y π z)
          {σ : Type} [Fintype σ] {d : σ → ℕ} {c : Lab.Stencil σ P.F}
          {l : (small P).test.Pencil d c} {r : (studio P π).test.Pencil d c}
          (mch : ((small P).film l).Match ((studio P π).film r)),
          (studio P π).High r → c.Covers P.F.cone → Embroidery x w mch

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
