module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Price
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Many
public import OAI.NumberTheory.Langlands.RatPSD.QMap
public import OAI.NumberTheory.Langlands.StepAction

import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Pad
import Mathlib.Topology.ContinuousMap.LocallyConstant
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Hilbert spaces over the tiles

With tile prices and elliptic height theory, each tile carries a Hilbert
space with coefficients, restricting to smaller tiles. On a partition this
is an orthogonal sum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory Forms Trop

variable {k : Type} [Field k] [Points k]
  {R : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}

namespace TilePrices
variable (T : TilePrices A) {s t l r : P.Tile}

/-- Measured rational PSD form on a tile. -/
abbrev q (s) := (T.val s).q (R := A.F s)

/-- Tile Hilbert space. -/
abbrev H (s) := (T.q s).H

/-- Restriction of measured vectors. -/
def res (h : t ≤ s) : T.H s →L[ℂ] T.H t :=
  (T.q s).send (T.q t) (A.res h)

variable [Uncountable k] [Points.HeightAPI k]

lemma q_split (d : Split s l r) (p) :
    T.q s p =
      T.q l (Phi.map (A.res d.left) p) + T.q r (Phi.map (A.res d.right) p) := by
  obtain ⟨D,h⟩ := Phi.exists_lift (A.many s).isFlatRing p
  unfold q
  rw [Price.q_lift _ (A.many _) h,Price.q_lift _ (A.many _) (h.map _),
    Price.q_lift _ (A.many _) (h.map _)]
  exact T.split d D

lemma sends (h : t ≤ s) : (T.q s).Sends (T.q t) (A.res h) := by
  refine ⟨1,fun p => ?_⟩
  rw [one_mul,T.q_split (split_cut h)]
  exact le_add_of_nonneg_right ((T.q _).nonneg _)

lemma res_of (h : t ≤ s) (p) :
    T.res h ((T.q s).of p) = (T.q t).of (Phi.map (A.res h) p) :=
  (T.sends h).of p

omit [Uncountable k] [Points.HeightAPI k] in
@[simp] lemma res_id (x : T.H s) : T.res le_rfl x = x := by
  rw [res,A.id,RatPSD.send_id]

lemma res_res (h : t ≤ s) (g : l ≤ t) (x) :
    T.res g (T.res h x) = T.res (g.trans h) x := by
  unfold res
  rw [← A.comp h g,(T.sends h).send_comp (T.sends g)]

lemma norm_split (d : Split s l r) (x : T.H s) :
    ‖x‖^2 = ‖T.res d.left x‖^2 + ‖T.res d.right x‖^2 := by
  induction x using (T.q s).denseRange_of.induction_on with
  | hp => refine isClosed_eq ?_ ?_ <;> fun_prop
  | ih p =>
    simp only [res_of,RatPSD.norm_of_sq]
    exact T.q_split d p

lemma norm_res (h : t ≤ s) (x) : ‖T.res h x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [T.norm_split (split_cut h) x]
  exact le_add_of_nonneg_right (sq_nonneg _)

lemma norm_add_bound (d : Split s l r) (x) :
    ‖x‖ ≤ ‖T.res d.left x‖ + ‖T.res d.right x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [T.norm_split d x,add_sq]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

instance : Subsingleton (T.H ⊥) := by
  suffices h : ∀ x : T.H ⊥, x = 0 from ⟨fun x y => (h x).trans (h y).symm⟩
  intro x
  simpa using T.norm_split ⟨disjoint_bot_left,sup_idem _⟩ x

lemma res_ext (d : Split s l r) {x y}
    (hl : T.res d.left x = T.res d.left y)
    (hr : T.res d.right x = T.res d.right y) : x = y := by
  simpa [hl,hr,sub_eq_zero] using T.norm_add_bound d (x-y)

lemma glue (d : Split s l r) (x : T.H l) (y : T.H r) :
    ∃ z, T.res d.left z = x ∧ T.res d.right z = y := by
  let f := (T.res d.left).prod (T.res d.right)
  have hf : AntilipschitzWith 2 f := by
    apply f.antilipschitz_of_bound
    intro z
    rw [NNReal.coe_ofNat,two_mul]
    exact (T.norm_add_bound d z).trans
      (add_le_add (norm_fst_le (f z)) (norm_snd_le (f z)))
  suffices (x,y) ∈ Set.range f by
    obtain ⟨z,h⟩ := this
    exact ⟨z,congrArg Prod.fst h,congrArg Prod.snd h⟩
  apply ((T.q l).denseRange_of.prodMap (T.q r).denseRange_of).induction_on
    (p := fun w => w ∈ Set.range f) (x,y) (hf.isClosed_range f.uniformContinuous)
  rintro ⟨p,q⟩
  obtain ⟨u,hu⟩ := (Phi.bijective_pi (fun i => A.res (d.arm_le i)) (A.joint d)).surjective
    (fun | false => p | true => q)
  exact ⟨(T.q s).of u, Prod.ext
    ((T.res_of _ _).trans (congrArg _ (congrFun hu false)))
    ((T.res_of _ _).trans (congrArg _ (congrFun hu true)))⟩

lemma isLCQ (s) : (T.q s).IsLCQ := Price.q_isLCQ _ (A.many s)

variable [RatPSD.StepAction] {B C : CommAlgCat.{0} k}

omit [RatPSD.StepAction] in
lemma all_steps {X : Type} [TopologicalSpace X] [CompactSpace X] [TotallySeparatedSpace X]
    (a : C(X,ℂ)) : a ∈ Steps X := by
  have : Steps X = ⊤ := by
    apply ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    intro x y h
    obtain ⟨_,⟨_,⟨b,rfl⟩,rfl⟩,hb⟩ :=
      LocallyConstant.separatesPoints_range_toContinuousMapAlgHom (Y := ℂ) ℂ h
    exact ⟨_,⟨_,b.isLocallyConstant,rfl⟩,hb⟩
  rw [this]; trivial

/-- Continuous coefficients via a tile data map. -/
def act (f : B ⟶ A.F s) :
    C(PrimeSpectrum B,ℂ) →⋆ₐ[ℂ] T.H s →L[ℂ] T.H s :=
  (T.isLCQ s).action.comp
    ((ContinuousMap.compStarAlgHom' ℂ ℂ ⟨_,PrimeSpectrum.continuous_comap f.hom⟩).codRestrict
      _ fun _ => all_steps _)

lemma act_eq (f : B ⟶ A.F s) (a) :
    T.act f a = (T.isLCQ s).action
      ⟨a.comp ⟨_,PrimeSpectrum.continuous_comap f.hom⟩, all_steps _⟩ := rfl

lemma act_comp (g : C ⟶ B) (f : B ⟶ A.F s) (a) :
    T.act (g ≫ f) a =
      T.act f (a.comp ⟨_,PrimeSpectrum.continuous_comap g.hom⟩) := rfl

lemma act_lcq (f : B ⟶ A.F s) (c : LCQ B) (p) :
    T.act f (Steps.ofLCQ c).val ((T.q s).of (Phi.map f p)) =
      (T.q s).of (Phi.map f (c • p)) := by
  rw [Phi.map_lcq_smul]
  exact (T.isLCQ s).action_ofLCQ (LCQ.map f.hom.toRingHom c) (Phi.map f p)

lemma res_act (h : t ≤ s) (f : B ⟶ A.F s) (a) (x) :
    T.res h (T.act f a x) = T.act (f ≫ A.res h) a (T.res h x) := by
  rw [act_eq]
  exact RatPSD.IsLCQ.action_map (A.res h) (T.isLCQ s) (T.isLCQ t) (T.res_of h) _ _

end TilePrices
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
