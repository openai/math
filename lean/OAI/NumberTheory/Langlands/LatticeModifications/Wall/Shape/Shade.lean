module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ArborCanopy
public import OAI.NumberTheory.Langlands.AG.WeakCut
public import OAI.NumberTheory.Langlands.AG.RedCore
public import OAI.NumberTheory.Langlands.PerfectionPullback
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Further canopy descent lemmas. -/

@[expose] public section

noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.canopy

open Langlands

open Langlands.AG Space

variable {R : Roster} {S : Shape R} {l : ℕ∞}
variable {X Y : Space R.k} {G : GD X} {A : R.Alg}
variable {f : X ⟶ S.atlas l} (F : G.Map (S.gd l) f)

def changeBase (f : X ⟶ S.atlas l) (g : Y ⟶ X) : canopy (g ≫ f) ⟶ canopy f where
  app x := ⟨(g.app x.val.1, x.val.2), x.property⟩
  naturality _ _ := Subtype.ext (Prod.ext (g.naturality ..) rfl)

def changeMap {H : GD Y} {g : Y ⟶ X} (J : H.Map G g) :
    (canopyGd (J.trans F)).Map (canopyGd F) (changeBase f g) where
  arr := {
    app a := ⟨(J.arr.app a.val.1, a.val.2), a.property⟩
    naturality _ _ := Subtype.ext (Prod.ext (J.arr.naturality ..) rfl) }
  src _ := Subtype.ext (Prod.ext (J.src _) rfl)
  tgt _ := Subtype.ext (Prod.ext (J.tgt _) rfl)
  comp _ _ _ := Subtype.ext (Prod.ext (J.comp ..) rfl)

instance perfect [PerfectLocal R.p (S.atlas l)] [PerfectLocal R.p (S.atlas ⊤)]
    [PerfectLocal R.p X] :
    PerfectLocal R.p (canopy f) :=
  (pb.isPullback f _).perfectLocal _

instance perfect_arr [PerfectLocal R.p (S.gd l).arr] [PerfectLocal R.p (S.gd ⊤).arr]
    [PerfectLocal R.p G.arr] :
    PerfectLocal R.p (canopyGd F).arr :=
  (pb.isPullback F.arr (S.forgetMap le_top).arr).perfectLocal _

@[simp] lemma down_up (hl : 0 < l) (x : X.Pt) :
    ptMap (down f) (ptMap (up f hl) x) = x := by
  rw [← ptMap_comp]
  exact ptMap_id _

lemma stable_down (hl : 0 < l) {U : Set X.Pt}
    (h : (canopyGd F).Stable (ptMap (down f) ⁻¹' U)) : G.Stable U := by
  intro a
  induction a using Pt.inductionField with
  | point K a =>
    obtain ⟨b,rfl⟩ := downArrow_surj F hl a
    specialize h (point b ⊥)
    simp only [ptMap_point, Set.mem_preimage] at h
    rw [ptMap_point, ptMap_point]
    exact h

lemma closed_down (hl : 0 < l) {U : Set X.Pt}
    (h : IsClosed (ptMap (down f) ⁻¹' U)) : IsClosed U := by
  have e : ptMap (up f hl) ⁻¹' (ptMap (down f) ⁻¹' U) = U := by ext; simp
  exact e ▸ h.preimage (continuous_ptMap _)

lemma cut_down (hl : 0 < l) [PerfectLocal R.p (canopy f)]
    {u : EPic G} {U : Set X.Pt}
    (h : EPic.Cut (EPic.pull (downMap F) u) (ptMap (down f) ⁻¹' U)) : EPic.Cut u U := by
  rw [← EPic.cls_rep u] at h ⊢
  rw [EPic.pull_cls, EPic.cut_cls] at h
  obtain ⟨s, hi, hs⟩ := h
  obtain ⟨t, it, ht, _⟩ := descend F hl (PerfectLocal.reduced R.p) _ s hi hs
  exact EPic.cut_cls.mpr ⟨t,it,ht⟩

lemma shade_down (hl : 0 < l) [PerfectLocal R.p (canopy f)]
    {c : EPicR G} (hc : RealCoeff.Rational c) {U : Set X.Pt}
    (h : EPicR.Shade (EPicR.pull (downMap F) c) (ptMap (down f) ⁻¹' U)) :
    EPicR.Shade c U := by
  obtain ⟨n, hn, u, hu⟩ := hc
  have hs := (EPicR.Shade.nsmul_iff hn).mpr h
  rw [← map_nsmul, hu] at hs
  rw [EPicR.pull_of] at hs
  rw [← EPicR.Shade.nsmul_iff hn, hu, EPicR.shade_of]
  obtain ⟨m, hm, hcut⟩ := EPicR.shade_of.mp hs
  exact ⟨m,hm,cut_down F hl (by rwa [map_nsmul])⟩

/-- Fiber-constancy of any point label can be tested on perfect fields. -/
lemma coarse (hl : 0 < l) {α : Sort*} (v : (canopy f).Pt → α)
    (h : ∀ (K : Type) [Field K] [Algebra R.k K] [PerfectRing K R.p]
      (x y : canopy f (CommAlgCat.of R.k K)),
      (down f).app x = (down f).app y → v (point x ⊥) = v (point y ⊥))
    (z : (canopy f).Pt) :
    v (ptMap (up f hl) (ptMap (down f) z)) = v z := by
  induction z using Pt.inductionField with
  | point K x =>
    have := ZeroCast.algebra R.k (AlgebraicClosure K) R.p
    have := ZeroCast.charP (R := AlgebraicClosure K) R.p
    let φ : CommAlgCat.of R.k K ⟶ CommAlgCat.of R.k (AlgebraicClosure K) :=
      CommAlgCat.ofHom (IsScalarTower.toAlgHom R.k K _)
    rw [← show point ((canopy f).map φ x) ⊥ = point x ⊥ from
      (point_map ..).trans (congrArg _ (Subsingleton.elim ..)), ptMap_point, ptMap_point]
    exact h _ _ _ rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.canopy
