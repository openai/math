module
public import OAI.NumberTheory.EllipticRank.HX.Tel
public import OAI.NumberTheory.RankCircuits.HX.DimPi
public import OAI.NumberTheory.RankCircuits.NSA.RAvg

/-!
# Multiplexing subspaces

Dimension formula for a lane sum via a complete system of
orthogonal projectors, with symmetry. Uses the small-index
biproducts and legality calculus of the OAI.NumberTheory.RankCircuits / OAI.NumberTheory.EllipticRank projects.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {I : NSA.Obj.{0}} [G.Small I] {X Y : C.Obj}

def mux (p : I → (X ⟶ₕ X)) (U : I → X.Sub) : X.Sub :=
  ⋁ₕ i, (p i).image (U i)

/-- Forward action on multiplexed subspaces. -/
theorem image_mux_le {p : I → (X ⟶ₕ X)} {q : I → (Y ⟶ₕ Y)}
    {U : I → X.Sub} {V : I → Y.Sub}
    (f : X ⟶ₕ Y) (g : I → I)
    (inter : ∀ i, f.comp (p i) = (q (g i)).comp f)
    (acts : ∀ i, f.image (U i) ≤ V (g i))
    (lp : Legal p := by legal) (lu : Legal U := by legal) :
    f.image (mux p U) ≤ mux q V := by
  rw [mux, mux, f.image_join]
  refine Sub.join_le fun i => ?_
  rw [← Hom.image_comp, inter, Hom.image_comp]
  exact ((q _).image_mono (acts i)).trans <| Sub.le_join (fun i => (q i).image (V i)) (g i)

structure Stereo (p : I → (X ⟶ₕ X)) (g : I → I → (X ⟶ₕ X)) : Prop where
  legal_p : Legal p
  full : (∑ₕ i, p i) = Hom.id X
  square (i) : (p i).comp (p i) = p i
  disj {i j} : i ≠ j → (p i).comp (p j) = 0
  inj (i j) : (g i j).Injective
  move (i j) : (g i j).comp (p i) = (p j).comp (g i j)

structure MonoTrack (p : I → (X ⟶ₕ X)) (g : I → I → (X ⟶ₕ X)) (W : X.Sub) : Prop where
  lane (i) : (p i).image W ≤ W
  stable (i j) : (g i j).image W ≤ W

variable {p : I → (X ⟶ₕ X)} {g : I → I → (X ⟶ₕ X)} {U V : I → X.Sub} {W Z : X.Sub}

omit [G.Small I] in
theorem MonoTrack.sup (h : MonoTrack p g W) (k : MonoTrack p g Z) : MonoTrack p g (W ⊔ Z) where
  lane i := by rw [Hom.image_sup]; exact sup_le_sup (h.lane i) (k.lane i)
  stable i j := by rw [Hom.image_sup]; exact sup_le_sup (h.stable i j) (k.stable i j)

namespace Stereo
variable (h : Stereo p g)
include h

theorem parts_inj : (Hom.pi p).Injective := by
  have full : (Hom.codiag I X).comp (Hom.pi p) = Hom.id _ := h.full
  intro s x y e
  simpa [← Hom.comp_apply, full] using congrArg (fun z => Hom.codiag I X z) e

theorem dim_mux (lu : Legal U := by legal) :
    (mux p U).dim = Scale.sum fun i => ((p i).image (U i)).dim := by
  have lp := h.legal_p
  have sing (i) :
      (Hom.pi p).comp (p i) = (Hom.single (fun _ : I => X) i).comp (p i) := by
    ext x j
    rw [Hom.comp_apply, Hom.comp_apply, Hom.eval_pi, ← Hom.comp_apply]
    by_cases e : j = i
    · subst j; rw [h.square, Hom.eval_single_self]
    · rw [h.disj e, Hom.zero_apply, Hom.eval_single_of_ne e]
  rw [← h.parts_inj.dim_image, mux, (Hom.pi p).image_join, ← Sub.dim_pi (fun i => (p i).image (U i)), Sub.pi_eq_join]
  simp only [← Hom.image_comp, sing]

theorem mux_const (k : MonoTrack p g W) : mux p (fun _ => W) = W := by
  have lp := h.legal_p
  apply le_antisymm (Sub.join_le k.lane)
  rw [Sub.le_iff]
  intro x hx
  rw [← Hom.id_apply x, ← h.full, Hom.sum_apply]
  exact Sub.sum_mem_join fun i => (p i).mem_image_of_mem hx

theorem dim_lanes (k : MonoTrack p g W) (i : I) :
    W.dim = G.res (hcard I) * ((p i).image W).dim := by
  have le i j : ((p i).image W).dim ≤ ((p j).image W).dim := by
    rw [← (h.inj i j).dim_image, ← Hom.image_comp, h.move, Hom.image_comp]
    exact Sub.dim_mono ((p j).image_mono (k.stable i j))
  conv_lhs => rw [← h.mux_const k, h.dim_mux]
  rw [← Scale.sum_const]
  congr 1
  funext j
  exact le_antisymm (le j i) (le i j)

variable [HFinite I] [Nonempty I]

theorem dim_avg (k : ∀ i, MonoTrack p g (U i)) (lu : Legal U := by legal) :
    (mux p U).dim = ravg fun i => (U i).dim := by
  have lp := h.legal_p
  have n : G.res (hcard I) ≠ 0 := by
    intro e
    have t := ravg_const (I:=I) (1:G.R)
    rw [ravg, rexpect_unif (by legal), e, div_zero] at t
    exact zero_ne_one t
  rw [h.dim_mux, ravg, rexpect_unif (by legal), eq_div_iff n, mul_comm, ← Scale.sum_mul _ (by legal)]
  congr 1
  exact funext fun i => (h.dim_lanes (k i) i).symm

theorem dim_inf (k : ∀ i, MonoTrack p g (U i)) (l : ∀ i, MonoTrack p g (V i))
    (lu : Legal U := by legal) (lv : Legal V := by legal) :
    (mux p U ⊓ mux p V).dim = ravg fun i => (U i ⊓ V i).dim := by
  have lp := h.legal_p
  have s : mux p U ⊔ mux p V = mux p (fun i => U i ⊔ V i) := by
    unfold mux; simp only [Hom.image_sup]; rw [Sub.join_sup]
  apply add_right_cancel (b := (mux p U ⊔ mux p V).dim)
  rw [Sub.dim_inf_add_sup, s,
    h.dim_avg k, h.dim_avg l, h.dim_avg (U:=fun i => U i ⊔ V i) (fun i => (k i).sup (l i)),
    ← ravg_add (by legal) (by legal), ← ravg_add (by legal) (by legal)]
  simp only [Sub.dim_inf_add_sup]

end Stereo
end OAI.NumberTheory.ShaFiniteness.Init
