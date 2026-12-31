module

public import OAI.NumberTheory.Langlands.Reel.Viewfinder
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Acquire
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Matching with bounds
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Reel
open _root_.Filter Multiplicative GlobalLanglandsGroup GaloisReciprocity

variable {F : Type} [Field F] [NumberField F]
    {ℓ : ℕ} [Fact ℓ.Prime] (X : FRep (QpBar ℓ) (AbsGal F))

structure Lights (w : ℤ) (E : IntermediateField ℚ (QpBar ℓ)) (d : ℕ)
    (v : FinPlace F) (a : AbsGal F) (t : ℝ) : Prop where
  coeff i : (X.charpoly a).coeff i ∈ E
  integral {z} (hz : z ∈ X.roots a) : IsIntegral ℤ ((v.q : QpBar ℓ)^d * z)
  pure {z} (hz : z ∈ X.roots a) (σ : QpBar ℓ ≃+* ℂ) :
    ‖σ z‖ = Real.exp ((↑(-w) : ℝ)*t/2)

/-- Arithmetic bounds. `w` is geometric weight. -/
def Radiance (w : ℤ) : Prop :=
  ∃ (E : IntermediateField ℚ (QpBar ℓ)) (_ : FiniteDimensional ℚ E) (d : ℕ),
    ∀ᶠ v : FinPlace F in cofinite,
      Lights X w E d v v.aFrob (Real.log v.q) ∧
      Lights X w E d v v.gFrob (-Real.log v.q)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {e : ClosureHom ℚ F} (P : Param (ZF K e))

open _root_.ContinuousMonoidHom

private lemma from_time (s : ℂ) (h : (P.twist s).TimeTrivial) :
    (P.comp (inr ..)).comp (snd (Multiplicative ℝ) _) = P.twist s := by
  have e : P.comp (inr ..) = (P.twist s).comp (inr ..) := by
    refine Param.ext (funext fun k => ?_)
    change P.char (1,k) = (P.twist s).char (1,k)
    rw [Param.char_twist, show HasTime.time ((1,k) : ZF K e) = 0 from rfl]
    simp
  rw [e]
  exact h.comp_snd

lemma compact_simple (hs : P.Simple) (s : ℂ) (h : (P.twist s).TimeTrivial) :
    (fieldMask.compact e P).Simple := by
  apply (Param.simple_comp_of_denseRange _ _ (fieldMask.toKF K e).surjective.denseRange).mpr
  apply Param.simple_of_comp _ (snd (Multiplicative ℝ) _)
  rwa [from_time _ _ h,P.simple_twist]

lemma compact_roots (w : ℤ) (h : (P.twist ((w:ℂ)/2)).TimeTrivial)
    (t : ℝ) (k : galMask K (fieldMask e)) :
    ((fieldMask.compact e P).roots k).map (fun a => (Real.exp ((↑(-w) : ℝ)*t/2) : ℂ) * a)
      = P.roots (ofAdd t,fieldMask.toKF K e k) := by
  have q : ((P.comp (inr ..)).comp (snd (Multiplicative ℝ) _)).twist (-((w:ℂ)/2)) = P := by
    rw [from_time _ _ h,P.twist_twist,add_neg_cancel,P.twist_zero]
  conv_rhs => rw [← q]
  rw [Param.roots_twist]
  simp only [fieldMask.compact,Param.roots_comp]
  push_cast
  rw [← neg_div,div_mul_eq_mul_div]
  rfl


variable [HasLoc K] [Stabilizers K] [StabProjection K] [LocPlaced K]
    {ι : QpBar ℓ ≃+* ℂ}

omit [HasLoc K] [LocPlaced K] in
private lemma match_at (w : ℤ) (E : IntermediateField ℚ (QpBar ℓ)) (d : ℕ)
    (h : (P.twist ((w:ℂ)/2)).TimeTrivial)
    (v : FinPlace F) (q : v.q = v.p.val) (hu : X.UnramifiedAt v)
    (t : ℝ) (k : galMask K (fieldMask e)) (n : ℤ) (r : t = n * Real.log v.q)
    (m : (ofAdd t, fieldMask.toKF K e k) ∈ placeSlice K e v t)
    (a : AbsGal F) (ha : v.aFrob^n = a)
    (l : Lights X w E d v a t)
    (roots : P.roots (ofAdd t, fieldMask.toKF K e k) = (X.roots a).map ι) :
    Agrees ι (-w) (fieldMask.view e X) (fieldMask.compact e P) E d v.p t k := by
  have c := shoot_charpoly hu (z := (ofAdd t, fieldMask.toKF K e k))
    (d := n) (by rw [← r]; exact m)
  rw [ha,take_gal] at c
  change (fieldMask.view e X).charpoly (galMask.gal K _ k) = X.charpoly a at c
  have z := congrArg Polynomial.roots c
  change (fieldMask.view e X).roots _ = X.roots a at z
  refine ⟨fun i => c.symm ▸ l.coeff i, ?_, fun b => ?_, fun b => l.pure (z ▸ b)⟩
  · rw [z,compact_roots P w h,roots]
  · rw [← q]; exact l.integral (z ▸ b)

theorem resolve [PeriodRings] [PrimeDistribution K]
    (hg : X.Geometric) (w : ℤ) (r : Radiance X w)
    (hs : Satake ι X P) (simple : P.Simple)
    (h : (P.twist ((w:ℂ)/2)).TimeTrivial)
    (cons : ∀ᶠ v : FinPlace F in cofinite, ∀ t, ∀ z ∈ placeSlice K e v t,
      ∀ y ∈ placeSlice K e v t, P.roots z = P.roots y) :
    Matched ι (-w) (fieldMask.view e X) (fieldMask.compact e P) := by
  obtain ⟨E,i,d,r⟩ := r
  refine ⟨?_,?_,compact_simple P simple _ h,
    eventually_unram e hg.finitelyRamified,E,i,d,?_⟩
  · exact hg.isContinuous.comp _ (fieldMask.toAbs e).continuous
  · rw [fieldMask.compact, Param.dim_comp, Param.dim_comp]
    obtain ⟨v,sv⟩ := Filter.Eventually.exists hs
    have := congrArg Multiset.card sv
    simpa [Param.gFrobRoots,FRep.gFrobRoots] using this
  filter_upwards [eventually_above hg.finitelyRamified,eventually_above hs,eventually_above r,
    eventually_above cons] with p hu sv l con x hx t ht k hk
  obtain ⟨v,rfl,hv⟩ := above e hx
  specialize con v rfl
  have sv : P.roots (aFrob K e v)⁻¹ = (X.roots v.gFrob).map ι := sv v rfl
  have q := degree_one e (z := (ofAdd t,fieldMask.toKF K e k)) hv hk ht
  have m : (ofAdd t, fieldMask.toKF K e k) ∈ placeSlice K e v t := ⟨rfl,x,hv,hk⟩
  rw [← q] at ht
  have f := LocPlaced.aFrob_mem e v (K:=K)
  rcases (abs_eq (by rw [← ht]; exact abs_nonneg t)).mp ht with rfl|rfl
  · apply match_at X P w E d h v q (hu v rfl) _ k 1 (by simp) m
      v.aFrob (zpow_one _) (l v rfl).1
    rw [con _ _ m _ f]
    rw [← inv_inv (aFrob K e v), Param.roots_inv,sv]
    rw [show v.aFrob = v.gFrob⁻¹ by rw [v.gFrob_eq,inv_inv], X.roots_inv]
    simp [Multiset.map_map]
  · apply match_at X P w E d h v q (hu v rfl) _ k (-1) (by simp) m
      v.gFrob (by rw [v.gFrob_eq,zpow_neg,zpow_one]) (l v rfl).2
    refine (con _ _ m _ ?_).trans sv
    obtain ⟨t',y,hy,j⟩ := f
    exact ⟨by simp [t'],y,hy,(y.DF e).inv_mem j⟩

end OAI.NumberTheory.Langlands.Reel
