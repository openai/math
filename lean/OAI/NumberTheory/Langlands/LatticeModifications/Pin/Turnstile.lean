module

public import OAI.NumberTheory.Langlands.LatticeModifications.Woodwind
public import OAI.NumberTheory.Langlands.LatticeModifications.Vox.Merchant

import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayCompose
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Radial price certification

Apply the merchant to radial tips. The extrapolation guarantee
lets one use a rebate essentially equal to the **depth-independent**
part of the fee.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open Real Rates FieldSetup

private lemma radial_sale {J : Type*} [MetricSpace J] [CAT0 J]
    {m : Micro} {u H} (hm : m.Giant) (hu : 0 < u)
    {ξ : Tits J} {o e : J} {fee p lo hi : ℝ} {exact : Prop}
    (h : ∀ a ∈ Set.Icc (nearTip m) 1,
      Price exact (u/m.M) (a * fee + p)
        (beta ξ o (interp o e a)))
    (hl : lo ≤ p - fuzz m u)
    (hr : H ≤ hi ∨ (exact ∧ p + fuzz m u ≤ hi)) :
    OnSale m u H ξ o (interp o e (nearTip m))
      (nearTip m * fee - fuzz m u/2) lo hi := by
  have slack : saleSlack m u ≤ fuzz m u/8 := by
    growth unfold [saleSlack,fuzz] [hm,hu]
  have budget : 8 * (u/m.M) ≤ (1 - nearTip m) * fuzz m u := by
    rw [nearTip,sub_sub_cancel]
    growth unfold [fuzz] [hm,hu]
  obtain ⟨t0,t1⟩ := nearTip_mem m
  have um : 0 ≤ u/m.M := by positivity
  have tf := mul_nonneg t0.le (show 0 ≤ fuzz m u by unfold fuzz; positivity)
  have low := (h (nearTip m) ⟨le_rfl,t1.le⟩).lo
  refine ⟨saleLow (by linarith),?_⟩
  rcases hr with hle | ⟨he,le⟩
  · exact .inl hle
  have hi := (h (nearTip m) ⟨le_rfl,t1.le⟩).hi he
  have endp := (h 1 ⟨t1.le,le_rfl⟩).lo
  rw [one_mul, interp_one, ← beta_add _ _ (interp o e (nearTip m))] at endp
  have hh : (1-nearTip m) * fee - 2 * (u/m.M) ≤
      beta ξ (interp o e (nearTip m)) e := by linarith
  refine SaleLive.high (e := e) (.inr ⟨_,t0,t1,rfl,?_⟩) (by linarith)
  linarith [mul_le_mul_of_nonneg_left slack (sub_nonneg.mpr t1.le),
    mul_le_mul_of_nonneg_left hh t0.le,
    mul_le_mul_of_nonneg_right t1.le um]

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {m : Micro}
variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable {D : Vox R p C} {x : Chip}
variable [LocalCore C] [SemTensor C]

theorem radial [HaveKinematics] (tr : D.choir.Trades D.tuner S.chassis m)
    (mer : D.Merchant m) (cut : Cutter S.chassis x m) (hm : m.Giant)
    {B g width} (hb : m.Wrap B) (hg : m.Wrap g) (hw : m.Wrap width) :
    D.Radial S x m B g width := by
  constructor
  intro l q w s t ht X u hu z hz ha H hH hHi k slope hs ho I _ y lo hi hc hr
  let A : Show q s t m u := ⟨w,X,B,g,width,z,hm,hu,hb,hg,hw,hz,ht,ha⟩
  obtain ⟨e,fee,short,pay⟩ := A.woodwind tr cut k slope hs ho
  obtain ⟨t0,t1⟩ := nearTip_mem m
  have ok : SaleOK m u H 0 0 (interp 0 e (nearTip m)) := by
    refine ⟨hu,hH,hHi.trans ?_,by rw [abs_zero]; positivity,?_⟩
    · growth [hm,hu]
    · rw [dist_comm, dist_interp_left _ _ t0.le t1.le]
      exact (mul_le_of_le_one_left dist_nonneg t1.le).trans short
  have tol : saleTol m u 0 ≤ m.leafTail 0 * u * exp (-(m.M ^ (0.2 : ℝ))) := by
    unfold saleTol saleLeak
    have h : 1 ≤ m.M := by growth [hm]
    gcongr
    norm_num
  refine (mer ok (a := nearTip m*fee-fuzz m u/2) (lo := lo) (hi := hi)
    (s := fun i => song s t (Show.leaf m k) (y i)) ?_).mono
    (by positivity) le_rfl le_rfl le_rfl tol
  intro i
  refine D.sold_of_taut x (hc i).1 ?_
  rcases hr i with ⟨hl,hh⟩ | ⟨close,d,mem,pitch,shell,hlo,hhi⟩
  · exact ⟨.inl hl, .inl hh⟩
  have test : A.Test (y i) d (Target X (y i) d) :=
    ⟨mem,pitch,shell,close,fun h => h⟩
  exact radial_sale hm hu (fun a ha => pay a ha test (hc i)) hlo hhi

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
