module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook.CrookCurve
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.Port.PortGrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.GrowLink

/-!
# Crook in a chamber, via grown lattices

The marker calculation and use of `Port.lat_grow` follow ChamberReplica.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook

open scoped Ac
open ArithmeticIntersections Arith Place

variable [RankQuotients.{0}] {R : Arith} {v : R.Place} (e : v.Eval) {A B : R.Bundle}
  {d p t : ℝ}

variable (A)

omit [RankQuotients.{0}] in
private theorem marker (ht : t ∈ Set.Icc 0 d) :
    v.grow (-d) 0 A (v.redMark (-d) 0 t A.inB) = BT.shift 0 (-t) := by
  change v.grow _ _ A (v.slide (-d) (0 - max t 0) (-d) 0 A.obj).range = _
  rw [max_eq_left ht.1, zero_sub, ← Mor.push_top, grow_prefix_slide _ (neg_le_neg ht.2)
    (neg_nonpos.mpr ht.1), grow_top, Lat.scalarLat_eq]

private theorem rep (hp : p ∈ Set.Icc 0 d)
    (x : (e.chamber (-d) 0).pred A.inB) (hx : e.mark (-d) 0 p _ ≤ x) :
    ∃ u, e.Q (-d) 0 u = x ∧ v.grow (-d) 0 A u ∈ Set.Icc (BT.shift 0 (-p)) 0 := by
  obtain ⟨u,hu⟩ := (e.Q _ _).surj x
  refine ⟨u ⊔ v.redMark (-d) 0 p A.inB, ?_, ?_, ?_⟩
  · rw [(e.Q _ _).app_sup,e.Q_redMark,hu,sup_eq_left.mpr hx]
  · rw [← marker A hp, grow_le_grow]
    exact le_sup_right
  · exact (v.grow_upper (-d) 0 A _).trans (by rw [Lat.scalarLat_eq,BT.shift_zero])

private theorem ink (hd : 0 ≤ d) (a : A.rank = 1) (u : (v.redPP (-d) 0).pred A.inB) :
    -e.value (v.grow (-d) 0 A u) = d - rk (e.Q (-d) 0 u) := by
  have h : e.len (show Sb _ from u).obj = rk (e.Q (-d) 0 u) :=
    ((e.Q _ _).len_app u).symm
  rw [e.value_grow,h,a,min_eq_left (neg_nonpos.mpr hd)]
  ring

private theorem hue (a : A.rank = 1) (u : (v.redPP (-d) 0).pred A.inB)
    (ht : t ∈ Set.Icc 0 d) :
    curve e (v.grow (-d) 0 A u) t = d - rk (e.Q (-d) 0 u ⊔ e.mark (-d) 0 t _) := by
  rw [curve,← marker A ht,← grow_sup, ink e A (ht.1.trans ht.2) a,
    (e.Q _ _).app_sup,e.Q_redMark]

variable (B)

theorem chamber [EvalSimplex] (hp : p ∈ Set.Icc 0 d)
    (a : A.rank = 1) (b : B.rank = 1)
    (x : (e.chamber (-d) 0).pred A.inB) (y : (e.chamber (-d) 0).pred B.inB)
    (hx : e.mark (-d) 0 p _ ≤ x) (hy : e.mark (-d) 0 p _ ≤ y)
    (ht : t ∈ Set.Icc 0 d) :
    Crook p (d - rk x) (d - rk y)
      (d - rk ((e.chamberTensor (-d) 0).cyl B.inB x ⊔
        (e.chamberTensor (-d) 0).lcyl A.inB y))
      (d - rk (x ⊔ e.mark (-d) 0 (p/2) _))
      t (d - rk (x ⊔ e.mark (-d) 0 t _)) := by
  obtain ⟨u,rfl,hu⟩ := rep e A hp x hx
  obtain ⟨w,rfl,hw⟩ := rep e B hp y hy
  have c : (A.tensor B).rank = 1 :=
    (show _ = A.rank * B.rank from R.rank_tensor ..).trans (by rw [a,b,one_mul])
  have k := latent e _ _ a b hu hw t
  have hd := hp.1.trans hp.2
  rw [ink e A hd a, ink e B hd b, hue e A a u ht,
    hue e A a u ⟨div_nonneg hp.1 (by norm_num),(half_le_self hp.1).trans hp.2⟩,
    ← Port.lat_inl, ← Port.lat_inr] at k
  erw [Port.lat_grow (B := A.tensor B), Port.lat_grow (B := A.tensor B),
    ← grow_sup, ink e _ hd c, (e.Q _ _).app_sup, TensorPP.port_inl, TensorPP.port_inr,
    e.Q_cyl,(e.chamberTensor_compat _ _).lcyl] at k
  exact k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook
