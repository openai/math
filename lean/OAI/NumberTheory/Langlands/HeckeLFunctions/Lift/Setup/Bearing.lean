module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Scan
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lab.Transfer

/-!
# Transfer of the physical extraction inequality
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Forms Sites Filter Topology

variable {k : Type} [Field k] [Points k] {D : Display k}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type} [AddCommGroup V] [Module ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (U : Setup D V) (h : H →ₗ[ℝ] Γₘ U.family.O)
  (wT : PSquare ℝ H →L[ℝ] W) (wP : V →ₗ[ℝ] W)

open Measured Measured.TilePrices

variable [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction] [HaveOmega k]


variable {R : CommAlgCat.{0} k} {G : Type} {L : Lab R G} (M : L.Measurement)

namespace Bearing

omit [RatPSD.StepAction] [HaveOmega k] in
lemma transfer (x : Square ℝ L.H) (D : Trop k R) {c}
    (hc : ∀ g, L.S.Reach L.rt g →
      c ≤ L.a g D + ‖Square.mapP ((L.descend g).restrictScalars ℝ).toLinearMap x‖)
    (s) :
    M.m.P.mass s * c ≤ M.T.val s (M.A.sendT s D) +
      ‖Square.mapP ((M.hear s).restrictScalars ℝ).toLinearMap x‖ := by
  by_contra! h'
  obtain ⟨n,a,v,rfl,lt⟩ := Square.exists_decomp _ x (lt_sub_iff_add_lt'.mpr h')
  have h : M.m.P.mass s * c ≤ M.T.val s (M.A.sendT s D) + ∑ i, |a i| * ‖M.hear s (v i)‖^2 := by
    apply (M.m.expect_const s c).mono ((M.price_expect s D).add
      (.sum (fun i _ => (M.hear_expect s (v i)).mul _)))
    intro g r
    apply (hc g r).trans
    rw [map_sum]
    refine add_le_add le_rfl ((norm_sum_le ..).trans (Finset.sum_le_sum (fun i _ => ?_)))
    rw [map_smul,norm_smul,Square.mapP_sq,PSquare.norm_sq]
    exact le_rfl
  exact lt.not_ge (sub_le_iff_le_add'.mpr h)

end Bearing


variable (L) in
/-- Consistent anchors. -/
structure Bearing (γ : PSquare ℝ H → ℝ) where
  j : ∀ g, H →ₗᵢ[ℝ] (L.q g).H
  compatible {g} : L.S.Reach L.rt g → ∀ v, L.descend g (j L.rt v) = j g v
  continuous : Continuous γ
  detects (t) : ‖wT t‖ ≤ γ t
  bound (g) {x : Square ℚ (Phi R)} {D} : Phi.SquareLift x D → ∀ t,
    γ t ≤ L.a g |D| +
      ‖PSquare.map (j g).toContinuousLinearMap t -
        Square.mapP_rat ℝ (L.q g).of.toAddMonoidHom x‖

namespace Bearing

omit [Uncountable k] [Points.HeightAPI k] [RatPSD.StepAction] [HaveOmega k] in
lemma lift_row {X s p e x y} (hr : U.Row X s p e x y)
    (l : X.base.unop ⟶ R) (lp : (U.dec X).Mer ⟶ R)
    (eq : (U.dec X).mer ≫ lp = l) :
    Phi.SquareLift (Square.map
      ((Phi.map ((U.dec X).inc ≫ l)).comp (U.dec X).Still.subtype) x)
      (Trop.map lp.hom y) := by
  obtain ⟨t,_,b,hx,⟨N,hN,w,_,he⟩,rfl⟩ := hr
  have hb : b ∈ Trop.principals k _ := ⟨N,hN,w,he⟩
  rw [map_sub,← Trop.map_comp, ← CommAlgCat.hom_comp, Category.assoc,eq]
  have h := hx.map (g := LinearMap.id)
    ((Phi.map ((U.dec X).inc ≫ l)).comp (U.dec X).Still.subtype)
    ((U.dec X).inc ≫ l) (fun p => rfl)
  simpa only [sub_zero] using h.sub (.principal
    (Trop.map_mem_principals lp.hom (Trop.map_mem_principals (U.eval t).hom hb)))


variable {wT} {γ : PSquare ℝ H → ℝ} (B : Bearing wT L γ)

omit [Uncountable k] [RatPSD.StepAction] [HaveOmega k] in
lemma descended {x D} (h : Phi.SquareLift (R := R) x D)
    (t : Square ℝ H) {g} (r : L.S.Reach L.rt g) :
    γ (PSquare.algebraic t) ≤ L.a g |D| +
      ‖Square.mapP ((L.descend g).restrictScalars ℝ).toLinearMap
        (Square.map_rat (L.q L.rt).of.toAddMonoidHom x -
         Square.map (B.j L.rt).toLinearMap t)‖ := by
  let d := Square.mapP ((L.descend g).restrictScalars ℝ).toLinearMap
  have e t : d (Square.map (B.j L.rt).toLinearMap t) =
      PSquare.map (B.j g).toContinuousLinearMap (PSquare.algebraic t) := by
    induction t using Square.induction_on with
    | zero => simp
    | add a b h i => rw [map_add,map_add,map_add,map_add,h,i]
    | mul => simp [d,B.compatible r]
  have f x : d (Square.map_rat (L.q L.rt).of.toAddMonoidHom x) =
      Square.mapP_rat ℝ (L.q g).of.toAddMonoidHom x := by
    induction x using Square.induction_on with
    | zero => simp
    | add a b h i => rw [map_add,map_add,map_add,h,i]
    | mul => simp [d,L.descend_of r]
  rw [map_sub,e,f,norm_sub_rev]
  exact B.bound _ h _

variable {X : D.Test} {U h} {l : X.base.unop ⟶ R} (wd : Wide (U.dec X) (l ≫ M.A.inc ⊤))
  (read : ∀ v, M.T.read wd (U.family.atO h X v) = M.hear ⊤ (B.j L.rt v))


omit [AddCommGroup V] [Module ℝ V] in
include read in
lemma read_tile (s v) :
    M.T.read (wd.res (t := s) le_top) (U.family.atO h X v) = M.hear s (B.j L.rt v) := by
  rw [← M.T.res_read_self wd, read, M.res_hear]

omit [AddCommGroup V] [Module ℝ V] in
include read in
lemma definite : M.T.Definite wd (U.family.atO h X) := by
  intro s v
  rw [B.read_tile M wd read]
  exact (M.hear_expect s _).eq (M.m.expect_const s _) (fun g r => by
    rw [B.compatible r,(B.j _).norm_map])

omit [AddCommGroup V] [Module ℝ V] in
lemma read_still (s p) :
    M.T.read (wd.res (t := s) le_top) ((U.dec X).still p) =
      M.hear s ((L.q L.rt).of (Phi.map ((U.dec X).inc ≫ l) p.val)) := by
  rw [Deco.still_eq,M.T.read_symbol,M.hear_of]
  refine tendsto_nhds_unique (M.T.tendsto_symbol _ _) ?_
  unfold put
  simp_rw [Deco.stillSym_apply, LinearMap.comp_apply, ← Phi.map_comp,
    Category.assoc,M.A.natural]
  exact tendsto_const_nhds

omit [AddCommGroup V] [Module ℝ V] in
include read in
lemma volume (s x t) :
    M.T.volume (wd.res (t := s) le_top)
      ((U.dec X).stillQ x - Square.map (U.family.atO h X) t) =
      ‖Square.mapP ((M.hear s).restrictScalars ℝ).toLinearMap
        (Square.map_rat (L.q L.rt).of.toAddMonoidHom (Square.map
          ((Phi.map ((U.dec X).inc ≫ l)).comp (U.dec X).Still.subtype) x) -
         Square.map (B.j L.rt).toLinearMap t)‖ := by
  rw [volume_eq,map_sub,map_sub]
  refine congrArg _ (congrArg₂ (·-·) ?_ ?_)

  · induction x using Square.induction_on with
    | zero => simp
    | add a b h i => rw [map_add,map_add,map_add,map_add,map_add,h,i]
    | mul => simp [listen,Deco.stillQ_mul,read_still M wd,-Category.assoc]
  · induction t using Square.induction_on with
    | zero => simp
    | add a b h i => rw [map_add,map_add,map_add,map_add,h,i]
    | mul => simp [listen,B.read_tile M wd read,-Category.assoc]


/-- The resulting scan. -/
def scan (wd : Wide (U.dec X) (l ≫ M.A.inc ⊤))
    (hu : ∀ x ∈ (U.dec X).denom, IsUnit (l x))
    (read : ∀ v, M.T.read wd (U.family.atO h X v) = M.hear ⊤ (B.j L.rt v)) :
    U.Scan h wT γ X where
  R := R
  P := M.m.P
  A := M.A
  T := M.T
  f := _
  wide := wd
  definite := B.definite M wd read
  continuous := B.continuous
  detects := B.detects
  bound {s p d x y} hr t u := by
    rw [B.volume M wd read]
    let lp := (U.dec X).merLift l hu
    have e : (U.dec X).mer ≫ lp = l := (U.dec X).mer_merLift ..
    have he : wd.mer = lp ≫ M.A.inc ⊤ := by
      rw [← cancel_epi (U.dec X).mer,wd.mer_mer,← Category.assoc,e]
    rw [he,CommAlgCat.hom_comp,Trop.map_comp,← Trop.map_abs]
    rw [show M.A.resT le_top (M.A.sendT ⊤ |Trop.map lp.hom y|) =
        M.A.sendT u |Trop.map lp.hom y| from M.A.resT_send ..]
    apply transfer
    exact fun _ r => B.descended (lift_row U hr l lp e) t r

end Bearing
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
