module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Etch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.SightWire
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WovenMap
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Etching passive product operations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

abbrev pairCut (x : L.Cut X i) (y : L.Cut X j) :=
  (L.base.slot X).push (.left i j) x ⊓ (L.base.slot X).push (.right i j) y

abbrev lMot (j : Alphabet) (m : Mot T b i) : Mot T b (i.prod j) :=
  (m.map id ((duo T).ten.cyl (b.spark j))).map id ((duo T).map (b.joiner i j).hom)

abbrev rMot (i : Alphabet) (n : Mot T b j) : Mot T b (i.prod j) :=
  (n.map id ((duo T).ten.lcyl (b.spark i))).map id ((duo T).map (b.joiner i j).hom)

namespace Etch

variable {L} {D : Profile T.K} {x : L.Cut X i} {m : Mot T b i}

theorem inf {y : L.Cut X i} {n : Mot T b i} (h : L.Etch D x m) (k : L.Etch D y n) :
    L.Etch D (x ⊓ y) (m.join n) where
  native := h.native
  covers := h.covers
  permitted := ⟨h.permitted,k.permitted⟩
  extent := sup_le h.extent k.extent
  facet := by rw [pan_join,h.facet,k.facet,facet_inf]

theorem left (h : L.Etch D x m) (j : Alphabet) :
    L.Etch D ((L.base.slot X).push (.left i j) x) (lMot j m) where
  native := h.native
  covers := h.covers
  permitted := by
    rw [Permitted,lMot,Stencil.all_map,Stencil.all_map]
    exact Stencil.All.mono h.permitted
      (fun _ _ k => ⟨k.1,(board c).map _ ((board c).cyl _ k.2)⟩)
  extent := by
    rw [lMot,Stencil.extent_le,Stencil.all_map,Stencil.all_map]
    exact (m.extent_le D).mp h.extent
  facet := by rw [lMot,pan_iso,pan_cyl,h.facet,facet_left]

theorem right (h : L.Etch D x m) (j : Alphabet) :
    L.Etch D ((L.base.slot X).push (.right j i) x) (rMot j m) where
  native := h.native
  covers := h.covers
  permitted := by
    rw [Permitted,rMot,Stencil.all_map,Stencil.all_map]
    exact Stencil.All.mono h.permitted
      (fun _ _ k => ⟨k.1,(board c).map _ ((board c).lcyl _ k.2)⟩)
  extent := by
    rw [rMot,Stencil.extent_le,Stencil.all_map,Stencil.all_map]
    exact (m.extent_le D).mp h.extent
  facet := by rw [rMot,pan_iso,pan_lcyl,h.facet,facet_right]

open TimeGroup _root_.MeasureTheory in
theorem mix_occ {y : L.Cut X j} {n : Mot T b j} (h : L.Etch D x m) (k : L.Etch D y n) :
    ∀ᵐ z ∂kappa T.K,
      L.base.occ (L.pairCut x y) (map c.q.proj z) =
        D z - rk ((L.pen.diag z (D z)).ten.cyl (b.spark j) (L.pen.sight z (D z) m) ⊔
          (L.pen.diag z (D z)).ten.lcyl (b.spark i) (L.pen.sight z (D z) n)) := by
  filter_upwards [((h.left j).inf (k.right i)).occ] with z hz
  rw [sight_join,lMot,rMot,sight_iso,sight_iso,sight_cyl,sight_lcyl,
    ← PP.map_sup,RankPP.rk_map_hom] at hz
  exact hz

open TimeGroup _root_.MeasureTheory in
theorem early_occ (h : L.Etch D x m) (f : Y.Starts X) (le : Y.thick ≤ X.thick) :
    ∀ᵐ z ∂kappa T.K,
      L.base.occ (x ⊓ L.base.into f ⊤) (map c.q.proj z) =
        D z - rk (L.pen.sight z (D z) m ⊔
          (L.pen.diag z (D z)).mark (Y.thick (map c.q.proj z)) _) := by
  have k : L.Etch D (L.base.into f (A := i) ⊤) (.red (inflate c.q Y.thick) ⊥) :=
    { native := h.native
      covers := h.covers
      permitted := ⟨Fabric.native _ _, (board c).bot⟩
      extent := le_trans ((inflate_le _).mpr le) h.covers
      facet := by rw [pan_red,red_bot,facet_into,facet_top]; rfl }
  filter_upwards [(h.inf k).occ] with z hz
  rw [sight_join,sight_mark] at hz
  exact hz

end Etch

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
