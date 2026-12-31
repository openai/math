module

public import OAI.NumberTheory.Langlands.PiAbel
public import OAI.NumberTheory.Langlands.PiCat
public import OAI.NumberTheory.Langlands.FullSub.TensorFullSub
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import OAI.NumberTheory.Langlands.ULPlan.SeqSub
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Bounded sequence category as a full subcategory of the product

`U.SeqCat C` (`U : UFrame I`) objects are tuples `X : ∀ i, C i` with lengths
bounded along U; morphisms are tuples (no identification). `X.1 i` gives
coordinates; or use `U.seqEval C i`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac
open Filter

variable {I : Type*} (U : UFrame I) (C : I → Ac) [∀ i, Abel (C i)] [∀ i, Measured (C i)]

@[instance_reducible]
def seqSub : FullSub (Ac.pi C) where
  mem X := ∃ c, ∀ᶠ i in U.f, len (C i) (X i) ≤ c
  zero := ⟨0, Eventually.of_forall fun i => (len (C i)).zero.le⟩
  add {X Y} hx hy := by
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    use c + d
    filter_upwards [hc,hd] with i x y
    exact ((len (C i)).bip _ _).trans_le (add_le_add x y)

abbrev SeqCat : Ac := (U.seqSub C).cat

@[instance_reducible]
def seqEval (i : I) : AF (U.SeqCat C) (C i) :=
  (U.seqSub C).incl.seq (Ac.eval C i)

variable {C} in
theorem seq_mem_of_monic {X Y : Ac.pi C} {f : Mor X Y} (h : f.Monic)
    (hy : (U.seqSub C).mem Y) : (U.seqSub C).mem X := by
  obtain ⟨c,hc⟩ := hy
  exact ⟨c,hc.mono fun i hi => ((len (C i)).monic_le (f.monic_pi_iff.mp h i)).trans hi⟩

variable {C} in
theorem seq_mem_of_epic {X Y : Ac.pi C} {f : Mor X Y} (h : f.Epic)
    (hx : (U.seqSub C).mem X) : (U.seqSub C).mem Y := by
  obtain ⟨c,hc⟩ := hx
  exact ⟨c,hc.mono fun i hi => ((len (C i)).epic_le (f.epic_pi_iff.mp h i)).trans hi⟩

instance : (U.seqSub C).Stable :=
  FullSub.stable_of_chosen _
    (fun f hx _ => U.seq_mem_of_monic f.ker.incl_monic hx)
    (fun f _ hy => U.seq_mem_of_epic f.range.proj_epic hy)

variable {C}

/-- Family of subobjects determines a subobject in the sequence category. -/
def seqCut (X : U.SeqCat C) (t : ∀ i, Sb (X.1 i)) : Sb X :=
  (U.ranked C).seqSub X t

/-- Tuple of arrows as an arrow in the sequence category. -/
def seqMor (X Y : U.SeqCat C) (f : ∀ i, Mor (X.1 i) (Y.1 i)) : Mor X Y :=
  Ac.piMor (X := X.1) (Y := Y.1) f

variable [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]

instance : (U.seqSub C).UnitClosed := ⟨⟨1, Eventually.of_forall fun i => (len_tUnit (C i)).le⟩⟩

instance : (U.seqSub C).MulClosed where
  mul {X Y} hx hy := by
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    use c * d
    filter_upwards [hc,hd] with i x y
    exact (len_tObj (X i) (Y i)).trans_le
      (mul_le_mul x y ((len _).nonneg _) (((len _).nonneg _).trans x))

end OAI.NumberTheory.Langlands.UFrame
