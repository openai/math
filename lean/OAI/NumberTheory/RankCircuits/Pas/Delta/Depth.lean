/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact
public import OAI.NumberTheory.RankCircuits.HX.BarDepth

public section
@[expose] noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Depth
open HX
open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj}

open Hom in
theorem dim_image_eq_leak (f : X ⟶ₕ Y) (u : X.Sub) :
    (f.image u).dim = u.leak f.ker := by
  rw [← Sub.leak_bot, leak_image, preimage_bot]

open Hom in
theorem leak_image_split (f : X ⟶ₕ Y) (u v : X.Sub) :
    (f.image u).leak (f.image v) = (u ⊔ v).leak f.ker - v.leak f.ker := by
  rw [Sub.leak_eq, ← image_sup, dim_image_eq_leak, dim_image_eq_leak]


variable {B m s t : G.R} [C.Rolls]

theorem leak_roll_eq (hx : X.Free B m) (s₀ : 0 ≤ s) (sb : s ≤ B) (u : X.Sub) :
    u.leak (X.rollIm s) = s * m - u.quo.depth s := by
  rw [Sub.depth_quo, Sub.leak_eq, Sub.leak_eq, top_sup_eq, Sub.dim_top,
    hx.dim_rollIm, max_eq_left s₀,max_eq_left (sub_nonneg.mpr sb),hx.dim]
  ring

theorem leak_roll_ratio (hx : X.Free B m) (s₀ : 0 ≤ s) (st : s ≤ t) (tb : t ≤ B)
    (u : X.Sub) :
    t * u.leak (X.rollIm s) ≤ s * u.leak (X.rollIm t) := by
  rw [leak_roll_eq hx s₀ (st.trans tb), leak_roll_eq hx (s₀.trans st) tb]
  linarith only [u.quo.depth_ratio s₀ st]


theorem bar_leak_ratio (hx : X.Free B m) (s₀ : 0 ≤ s) (st : s ≤ t) (tb : t ≤ B)
    {Y' : C.Obj} {f : X ⟶ₕ Y} {g : X ⟶ₕ Y'}
    (hf : f.ker = X.rollIm s) (hg : g.ker = X.rollIm t)
    (u : X.Sub) {v : X.Sub} {n : G.R} (hv : v.Free B n) :
    t * (f.image u).leak (f.image v) ≤ s * (g.image u).leak (g.image v) := by
  rw [leak_image_split,leak_image_split,hf,hg,hv.leak_rollIm hx,hv.leak_rollIm hx,
    max_eq_left s₀,max_eq_left (s₀.trans st),
    min_eq_left (st.trans tb),min_eq_left tb]
  linarith only [leak_roll_ratio hx s₀ st tb (u ⊔ v)]



omit [C.Rolls]

/-- Midpoint convexity within shift-stability defect. -/
theorem dim_convex (f : X ⟶ₕ X) (L M R : X.Sub) (lm : M ≤ L)
    (m : f.image L = M) (r : f.image M = R) (W : X.Sub) :
    (W ⊔ M).dim + (W ⊔ M).dim ≤
    (W ⊔ L).dim + (W ⊔ R).dim + (f.image W).leak (W ⊔ R) := by
  have mr : R ≤ M := calc
    R = _ := r.symm
    _ ≤ f.image L := f.image_mono lm
    _ = _ := m
  have g (A B : X.Sub) (ba : B ≤ A) :
      A.leak (W ⊔ B) = (W ⊔ A).dim - (W ⊔ B).dim := by
    rw [Sub.leak_eq,sup_left_comm,sup_eq_left.mpr ba]
  have t := (f.image L).leak_triangle (f.image (W ⊔ M)) (W ⊔ R)
  have e : (f.image (W ⊔ M)).leak (W ⊔ R) = (f.image W).leak (W ⊔ R) := by
    rw [f.image_sup,r,Sub.leak_eq,Sub.leak_eq,sup_assoc,
      sup_eq_right.mpr (show R ≤ W ⊔ R from le_sup_right)]
  have i := f.leak_image_le L (W ⊔ M)
  rw [g _ _ lm,m] at i
  rw [m,g _ _ mr,e] at t
  linarith only [i,t]

end OAI.NumberTheory.RankCircuits.Pas.Depth
