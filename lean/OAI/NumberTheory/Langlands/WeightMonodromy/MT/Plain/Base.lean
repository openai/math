module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Law
public import OAI.NumberTheory.Langlands.PlainGlass
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Pull
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Window

/-! Ordinary windows at base. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


def base (C : Input T G) : SetUp (makeBank C) p := ⟨window C⟩

variable [PictureAPI] [EmMetricTheorem]
variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r

lemma base_law : BaseLaw (base C) where
  glass A := (glass C r A).restrictTo fun _ => fit
  pull h A D w c hw _ hd _ hf hg := by
    obtain ⟨_,ha,-,k⟩ := pulls_margin C r h A D w c hw hd
    exact k _ (fit hg) (fit hf) ((hg.energy rfl).enlarge ha)
  product := by
    intro n A R u M s t hs ht h
    have k {v} (hv : Permit R u M (Nat.card A.residue) v) : Fit A (blade R u v) :=
      fit (.of_mask hv.mask (narrow_slabBand ..) fun _ => hv.energy.enlarge h)
    have hu := hs.mono (le_add_of_nonneg_right ht.spos.le)
    dsimp only [base,makeBank]
    rw [Sees,state C r (k hu),state C r (k hs),state C r (k ht)]
    refine (RayAPI.sensor r C).product (labOf A) (fun x y : A => x * y) (A.slot r) hs ht
      (fun _ (a b c : A) => ?_)
    refine (norm_budget (x := A.lift (a + b * c) - A.lift a - A.lift b * A.lift c)
      (by simp)).trans (Real.exp_le_exp.mpr (neg_le_neg h))

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

