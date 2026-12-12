module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactSysPrimitive
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamTame
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Lowest
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.FrameMat
import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane
import OAI.NumberTheory.Transcendence.Geo.An.Affine
import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-!
# Lowest weight on affine comes from primitive
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open AlgebraicGeometry CategoryTheory Cell Betti PSpace Deep Groups

local notation "s" => algebraMap ℚ ℂ
local notation "pt" => Sp.pt s

/-- A projective embedding whose hyperplane class dies on an open. -/
def Great {ι : Type} [Finite ι] {A U : SchFT ℚ}
    (e : A ⟶ rel ι (Sp ℚ)) (j : U ⟶ A) : Prop :=
  IsClosedImmersion e.hom ∧
    ∀ w, pullH ℂ (j.an pt) 2 (pullH ℂ (e.an pt) 2 w) = 0

lemma farm_great (F : Farm) :
    ∃ (ι : FI) (e : F.X ⟶ rel ι (Sp ℚ)), Great e (F.X.openImm F.U) := by
  classical
  obtain ⟨ι,_,e,i,he,h⟩ := F.hyperplane
  cases nonempty_fintype ι
  suffices Great (relLift F.X e) (F.X.openImm F.U) by exact ⟨FI.of ι,_,this⟩
  refine ⟨he,fun w => ?_⟩
  let f := F.X.openImm F.U ≫ relLift F.X e
  let u := relChartIncl (Sp ℚ) i
  have sub : Set.range f.hom ⊆ Set.range u.hom := by
    dsimp only [u]
    rw [range_relChartIncl]
    rintro _ ⟨x,rfl⟩
    change relSnd _ _ (f.hom x) ∈ chart i
    dsimp only [f]
    rw [← Scheme.Hom.comp_apply,SFT.comp_hom,Category.assoc,relLift_snd,
      Scheme.Hom.comp_apply,h,SFT.openImm_hom]
    exact x.property
  obtain ⟨g,hg⟩ : ∃ g, g ≫ u = f := by
    refine ⟨⟨IsOpenImmersion.lift _ _ sub, ?_⟩, SFT.Hom.ext (IsOpenImmersion.lift_fac ..)⟩
    rw [← u.over, IsOpenImmersion.lift_fac_assoc, f.over]
  let Y := (SFT.affSpace {j // j ≠ i} (Sp ℚ)).pt pt
  have : ContractibleSpace Y :=
    (AffineSpace.anHomeomorph {j // j ≠ i} pt).contractibleSpace
  unfold f at hg
  rw [← pullH_comp_apply, ← SFT.comp_an, ← hg, SFT.comp_an, pullH_comp_apply]
  rw [(cohom_subsingleton_contractible (X := Y) (by decide)).elim (pullH ℂ (u.an pt) 2 w) 0,
    map_zero]

variable {ι : Type} [Finite ι] {z : cohom ℚ ((rel ι (Sp ℚ)).pt pt) 2}
  {A U : SchFT ℚ} {e : A ⟶ rel ι (Sp ℚ)} {j : U ⟶ A} {d : ℕ}

variable (rk : ProjectiveRanks) (hl : ProjectiveLefschetz)
include rk hl

lemma adjust_primitive [HBFinite] [Smooth A.π] (h : Great e j)
    (hd : ∀ x, A.π.rdim x = d) (hz : Spans z)
    (x : cohom ℂ (A.pt pt) d) :
    ∃ p, cupH rfl (pullH ℂ (e.an pt) 2 (extendH ℚ ℂ _ 2 z)) p = 0 ∧
      pullH ℂ (j.an pt) d p = pullH ℂ (j.an pt) d x := by
  obtain ⟨u,L⟩ := hl s e d inferInstance hd h.1
  obtain ⟨c,hc⟩ := hz.extended rk u
  obtain ⟨y,hy⟩ := (L.bijective 2
      (show (2:ℕ)*(2:ℤ) + ((d:ℤ)-2) = 2+d from by omega) rfl).surjective
    (cupH rfl (pullH ℂ (e.an pt) 2 (extendH ℚ ℂ _ 2 z)) x)
  rw [CupOp.powMul_succ (n := 1) (t := (d:ℤ)) (e := by omega),
    CupOp.powMul_one, cupOp_cup, cupOp_cup] at hy
  refine ⟨x - c • cupH (by omega) (pullH ℂ (e.an pt) 2 u) y,?_,?_⟩
  · rw [map_sub,map_smul, ← LinearMap.smul_apply, ← map_smul, ← map_smul, hc, hy, sub_self]
  · rw [map_sub,map_smul,pullH_cupH,h.2,map_zero,LinearMap.zero_apply,smul_zero,sub_zero]

open Matrix

variable {n m p : Type} [DecidableEq n] [Fintype n] [Fintype m] [Fintype p]

lemma lowest_range [HBFinite] [Geo.Lowest] [Smooth A.π] [IsProjective A.π]
    [IsOpenImmersion j.hom] (h : Great e j) (hd : ∀ x, A.π.rdim x = d)
    (r : (single A).Frames s d n) (v : (single U).Frames s d m)
    (hz : Spans z) (f : Matrix n p ℂ)
    (hr : f.mulVecLin.range = kernC e r z) :
    v.W d ≤ (pullMat s (singleMap j) r.b v.b * f).mulVecLin.range := by
  have := IsProjective.isQuasiProjective A.π
  intro y hy
  obtain ⟨x,hx⟩ := (Geo.Lowest.qp s j ℂ d) (show v.B y ∈ _ from hy)
  obtain ⟨t,hp,ht⟩ := adjust_primitive rk hl h hd hz (singleB pt ℂ d A x)
  obtain ⟨t,rfl⟩ :=
    ((singleB pt ℂ d A).surjective.comp r.bijective_B.surjective) t
  obtain ⟨u,rfl⟩ := hr.ge (show t ∈ kernC e r z from hp)
  refine ⟨u,v.bijective_B.injective ((singleB pt ℂ d U).injective ?_)⟩
  rw [mulVecLin_apply,← mulVec_mulVec,Frames.pull_eq_toMatrix,B_mulVec,
    ← hx,singleB_pullB,singleB_pullB]
  exact ht

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
