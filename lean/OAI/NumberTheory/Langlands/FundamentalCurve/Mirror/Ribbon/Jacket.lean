module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Buffer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Cuff

/-! Full ribbon buffers from sample budgets. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Filter
open scoped Ac Space

set_option autoImplicit false
variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] {X : C} [Space C]
variable [Phases] [Division] [TorsionData] [UnaryLaws] [TorsionLaws] [Random.API]

namespace Ribbon

def Tests (R : Ribbon X) (A : (c : Col) → Sb (c.eval X) → ℝ → Prop) :=
  ∀ᶠ d : ℤ in atTop, ∃ n, ∀ {J : Type} [Fintype J] {s : J → P},
    Function.Injective (red ∘ s) → n ≤ Fintype.card J →
      (R.tape d 0).Reads s ∧ A _ ((R.tape d 0).sample (Col.copies J X) s) d

lemma Full.buffer {R : Ribbon X} {k A} (h : R.Full k) (ha : R.Tests A) :
    Buffer R.deg A := by
  obtain ⟨d,S,he,hm,ht⟩ := h.cuffs (fun d S =>
    R.deg ⊤ = ↑(R.cuff d 0 S ⊤) ∧
    ∃ c y n, R.cuff d 0 S = shadow c y n ∧ A c y n) (by
      filter_upwards [h.high,ha] with d hd ⟨n,hn⟩
      filter_upwards [tendsto_card_atTop_atTop.eventually (eventually_ge_atTop n)] with S hS
      constructor
      · have e : pad S (⊤ : Sb X) = ⊤ := by funext; simp [pad]
        rw [h.top,cuff,e,mass_top,hd,Sb.rk_top,add_sub_cancel_left]
      let p := fun x : S => liftPt x
      obtain ⟨hr, hv⟩ := hn (s:=p) (by intro x y e; ext; simpa [p] using e) (by simpa)
      exact ⟨_,_,_, funext (fun U => h.toLaw.cuff_sample (by simp [p]) hr _ U _
        (fun _ => Col.mem_num_repeatCut)), hv⟩)
  exact ⟨_,hm,ht,fun n => (he n).1,fun n => (he n).2⟩

end Ribbon

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
