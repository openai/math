module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagRates
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ordinary

/-! # Pricing tags with ordinary charges -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel

open CategoryTheory Forms Filter Topology HeckeLFunctions

variable {k : Type} [Field k] [Points k]
  {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
  {B : CommAlgCat.{0} k}

variable [Points.HeightAPI k] [Points.AccessAPI k] [NeZero n]
  {F : Panel K b B} {m : Metering K} {d : Deco B}

theorem hasSimple (P : F.Packed d) (h : K.Fresh b) (good : m.Valid) :
    F.HasSimple d :=
  F.constant d P h good

theorem rates (P : F.Packed d) (h : K.Fresh b) (good : m.Valid) :
    F.Rates (m.marking b) d := by
  intro ι _ x v s hx hs
  choose p hp ht using hx
  let ok (i) (j) := ‖(m.marking b).point (p i j)‖ < s i
  let J := {ij : ι × ℕ // ok ij.1 ij.2}
  have tender' (ij : J) : F.Tender d (x ij.val.1 ij.val.2) (1 * (s ij.val.1)^2) := by
    rw [← hp, one_mul]
    exact F.tender d h good _ (pow_lt_pow_left₀ ij.property (norm_nonneg _) (by decide))
  filter_upwards [P.pay zero_le_one (s := fun ij : J => s ij.val.1)
      (fun _ => (norm_nonneg _).trans (hs _).le) tender']
    with r hr
  obtain ⟨b,hb,hb'⟩ := hr
  refine ⟨b,hb,fun i => ?_⟩
  filter_upwards [(ht i).norm.eventually (gt_mem_nhds (hs i))] with j hj
  exact hb' ⟨(i,j),hj⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel
