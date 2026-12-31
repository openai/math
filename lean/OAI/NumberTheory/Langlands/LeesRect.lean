module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.WireInk.Lees
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera.InkThread
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Rectangle
public import OAI.NumberTheory.Langlands.ULPlan.TotalSub
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Passive wire: rectangle product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Stock

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)

theorem cell_eq {X Y : K} (p : Sb (W.F Y)) :
    W.cell X p = (W.F.map (tBraid Y X).hom).push (W.cage X p) := by
  unfold cell
  rw [← tBraid_inv X Y]
  exact (W.F.iso (tBraid X Y)).pull_eq_push _

private theorem push_rect {X X' Y Y' : K} (f : IsoA X X') (g : IsoA Y Y')
    (p : Sb (W.F X)) (q : Sb (W.F Y)) :
    (W.F.map (f.hom ⊗ₐ g.hom)).push (W.rect p q) =
      W.rect ((W.F.map f.hom).push p) ((W.F.map g.hom).push q) := by
  rw [rect, rect, cell_eq, cell_eq, Mor.push_sup]
  exact congrArg₂ _ (W.port.ten.map_cyl f.hom g p) (W.port.ten.map_lcyl f g.hom q)

theorem pull_rect {X X' Y Y' : K} {f : Mor X X'} {g : Mor Y Y'}
    (hf : f.IsIso) (hg : g.IsIso)
    (p : Sb (W.F X')) (q : Sb (W.F Y')) :
    (W.F.map (f ⊗ₐ g)).pull (W.rect p q) =
      W.rect ((W.F.map f).pull p) ((W.F.map g).pull q) := by
  let i := (W.F.iso (hf.iso.tensor hg.iso))
  apply i.hom_monic.push_injective
  erw [i.hom_epic.push_pull, W.push_rect hf.iso hg.iso,
    (W.F.map_isIso hf).epic.push_pull, (W.F.map_isIso hg).epic.push_pull]

end Stock
end OAI.NumberTheory.Langlands
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open Filter LatticeModifications PIT Supply Cuisine Galley
open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {x : Brine K S U}

namespace WireInk

variable {z : Bow x} {a b : Batch z.M.N} {X Y : x.Spool}

variable (θ : WireInk z a X) (η : WireInk z b Y)

/-- Product warranty. -/
def mul (h : ∀ᶠ i in U.f, (z.M.mult i (a i) (b i)).IsIso) :
    WireInk z (a.mul b) (X ⊗ₒ Y) where
  annual i := (θ.annual i ⊗ₐ η.annual i) ≫ₐ z.M.mult i (a i) (b i)
  iso_ae := by
    filter_upwards [θ.iso_ae, η.iso_ae, h] with i p q s
    exact (p.iso.tensor q.iso).hom_isIso.seq s

abbrev vote (p : Sides z.v.lamp a) : Sb (meal U z.v.lamp a) :=
  (plank U z.v.lamp).totalSub _ p

theorem cut_vote (p : Sides z.v.lamp a) :
    θ.cut (vote p) = dip x X (fun i => ((x.salt i).Ws.F.map (θ.annual i)).pull (p i)) := by
  erw [cut, vote, x.deck.totalSub_eq _ θ.ok, ← IsoA.pull_eq_push, ← Mor.seq_pull, iso_through]
  exact (x.deck.sub_pull _ _ _ _).symm

theorem rect_vote (p : Sides z.v.lamp a) (q : Sides z.v.lamp b) (h) :
    (θ.mul η h).cut (vote (rect _ a b p q)) =
      x.Ws.rect (θ.cut (vote p)) (η.cut (vote q)) := by
  rw [cut_vote, cut_vote, cut_vote, ← dip_rect]
  apply x.deck.sub_congr_ae
  filter_upwards [θ.iso_ae, η.iso_ae, h] with i f g k
  let W := (x.salt i).Ws
  have e : rect z.v.lamp a b p q i =
      (W.F.map (z.M.mult i _ _)).push (W.rect (p i) (q i)) := by
    rw [Stock.rect, W.cell_eq]
    have cw {X : (x.salt i).N} (p : Sb (W.F X)) (Y) :
        (z.v.lamp i).wr p Y = W.cage Y p := by
      obtain ⟨_,f,_,rfl⟩ := W.has_ker p
      rw [W.cage_ker]
      exact ((x.salt i).armor.lamp_good ()).bright.wr_ker f Y
    unfold rect
    erw [cw, cw]
    rfl
  rw [e]
  change (W.F.map ((_ ⊗ₐ _) ≫ₐ _)).pull _ = _
  rw [W.F.map_seq, Mor.seq_pull, (W.F.map_isIso k).monic.pull_push, W.pull_rect f g]
