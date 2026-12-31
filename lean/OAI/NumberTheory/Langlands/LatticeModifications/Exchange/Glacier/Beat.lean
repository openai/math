module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Loyal

/-! # Reading on sparse samples (one large yaw, or two separated large yaws) -/

@[expose] public section

noncomputable section
open CategoryTheory Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Supply PIT Emission DG
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  (t : XP.Narrow x) (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records) (c : Seal.Mode)
  (w : (x.scene U F m).seed.Obj) (r : ℕ)
  (χ : (x.venue U c F m).C.Obj → ℂ)


def Quote (n : ℚ) (amount : ℂ) : Prop :=
  ∃ Z, ∃ g : Z ⟶ ((x.scene U F m).gen c).obj w,
    Oriel.Wh t U F a m c c w n g ∧
    χ Z - χ (((x.scene U F m).gen c).obj w) = amount

def Beat (ε : ℝ) (value : ℂ) : Prop :=
  ∃ n : ℚ, 0 < n ∧ 1 < ε*n ∧
  ∃ big : ℂ, Quote t U F a m c w χ n big ∧
    (big = (n : ℂ)^r * value ∨
     ∃ s : ℚ, 0 < s ∧ 1 < ε*s ∧ s < ε*n ∧
     ∃ low : ℂ, Quote t U F a m c w χ s low ∧
       big - low = ((n : ℂ)^r - (s : ℂ)^r) * value)

variable {t U F a m c w r χ}

theorem Loyal.exists_beat {value : ℂ} (h : Loyal t U F a m c w r χ value)
    {ε : ℝ} (hε : 0 < ε) {V : Set ℂ} (hV : V ∈ 𝓝 value) :
    ∃ v ∈ V, Beat t U F a m c w r χ ε v := by
  obtain ⟨v,conv,H⟩ := h
  have hq : Tendsto (fun n : ℚ => (n : ℝ)) atTop atTop :=
    tendsto_ratCast_atTop_iff.mpr tendsto_id
  obtain ⟨n,⟨⟨⟨Z,g,q,rw⟩,pos⟩,hb⟩,hv⟩ :=
    (((H.and_eventually (eventually_gt_atTop 0)).and_eventually
      (hq.eventually (eventually_gt_atTop (1/ε)))).and_eventually ((conv.comp hq).eventually hV)).exists
  refine ⟨v n,hv,n,pos,(div_lt_iff₀' hε).mp hb,_,⟨Z,g,q,rw⟩,Or.inl ?_⟩
  push_cast
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
