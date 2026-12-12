module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Peak.Coverage
public import OAI.NumberTheory.Transcendence.MixedTate.AV.NF
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Geom
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.MixedTate.AV.FieldDescent
import OAI.NumberTheory.Transcendence.MixedTate.AV.BasePeriod
import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageDimension

/-!
# Peak geometry from algebraic group theory
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential

open AlgebraicGeometry CategoryTheory AGp

theorem PeakGeometry.assemblyStep [ExpTheory] : PeakGeometry where
  of_good h := {
    isExp := exp_isExp _ _
    exp_surj := h.exp_surjective _
    free := inferInstance
    finite := inferInstance
    division := fun a b h => exists_map_of_division _ Peak.bar_complex a b h
    geom_good := h.baseChange _
    geom_exp := fun v => Cart.pt_exp _ _ v
  }

namespace Peak

variable {G H : AGp (Sp qbar)}

lemma Shape.iso (h : Shape G) (e : H ≅ G) : Shape H := by
  obtain ⟨V, T, A, hV, hT, hA, i, p, hp⟩ := h
  exact ⟨_, _, _, hV, hT, hA, _, _, hp.of_cart
    ((Cart.id _).comm_liftMap (Cart.ofIso e) i)
    ((Cart.ofIso e).comm_liftMap (Cart.id _) p)⟩

lemma Shape.good [GeometryTheory] (h : Shape G) : G.Good := by
  obtain ⟨_, _, _, hV, hT, hA, _, _, hp⟩ := h
  exact hp.good (hV.good.prod hT.good) hA.toGood

end Peak

theorem PeakCoverage.assemblyStep [GeometryTheory] [ExpTheory] [NFTheory] :
    PeakCoverage where
  good h := Cart.desc_good (AGp.cart _ _) h.good
  model G hs _ j hb := by
    obtain ⟨K, hk, h⟩ := NFTheory.desc_marks hs.good j
    refine ⟨K, hk, fun L _ hL => ?_⟩
    obtain ⟨H, b, j', _, e⟩ := h L hL
    exact ⟨H, b, j', e, hs.iso ((H.cart _).iso b),
      (b.bijective_comparison_iff Peak.geom_fiber e).mp hb⟩

end OAI.NumberTheory.Transcendence.Exponential
