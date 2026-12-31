module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.StageBudget
public import OAI.NumberTheory.Langlands.RectangularProfile
import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.BasicEnergy
import OAI.Analysis.Langlands.Energy.Control
import OAI.MeasureTheory.Langlands.BoundaryBasic

/-! Rectangular energy. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open FundamentalCurve Analysis.Langlands.Energy Set TimeGroup

private theorem bar_split {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
    {s : Set G} {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) (hs : MeasurableSet s) (a : ℝ) :
    Profile.bar x z hs a = Profile.bar x y hs a + Profile.bar y z hs a := by
  ext t
  simp only [Profile.add_apply, Profile.coe_bar, indicator]
  split_ifs <;> simp only [rect, mem_prod, mem_preimage, mem_Ioc] at * <;> grind only

variable {B : Base} {T : Tower B}

namespace Backdrop

open MeasureTheory.Langlands

variable [HaveMesh] [B.Valid] [T.Valid] (c : Backdrop T)

theorem regular_bar {s : Set c.q.G} (hs : HasThinBoundary s)
    (hm : MeasurableSet s) (x y a : ℝ) :
    c.sky.Regular (Profile.bar x y hm a) := by
  have short (x y) (h : y - x ≤ 1) :
      c.sky.Regular (Profile.bar x y hm a) := by
    refine (HaveMesh.box_lie c.q).regular (x := x) (a := max a 0) hs ⟨?_, ?_, ?_⟩ h
    · intro z
      rw [Profile.coe_bar, indicator]
      split <;> simp
    · intro z hz hzs
      exact Profile.bar_mem _ _ ⟨⟨hz.1, by linarith [hz.2]⟩, hzs⟩
    · intro z hz
      have hz' : z ∈ rect x y s := by_contra fun hn ↦ hz (Profile.bar_notMem hm a hn)
      rw [add_sub_cancel]
      exact ⟨⟨hz'.1.1.le, hz'.1.2⟩, hz'.2⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (y - x)
  induction n generalizing y with
  | zero => exact short _ _ (by push_cast at hn; linarith)
  | succ n ih =>
    push_cast at hn
    by_cases h : y - x ≤ 1
    · exact short _ _ h
    rw [bar_split (y := y-1) (by linarith) (by linarith)]
    exact c.basicEnergy.regular_add (ih _ (by linarith)) (short _ _ (by linarith))

theorem regular_slab (x y a : ℝ) : c.sky.Regular (Profile.slab x y a) :=
  c.regular_bar .univ MeasurableSet.univ x y a

end Backdrop

/-- Uniform constant budget. -/
theorem StageBudget.const {C : ℝ} (h : StageBudget (⊥ : LieQuotient T.K) C) (c : Backdrop T) :
    MeshBudget c.sky.energy (fun _ ↦ ()) 0 C :=
  (h.mesh c bot_le).budget (Control.const ())

theorem StageBudget.slab {C : ℝ} (h : StageBudget (⊥ : LieQuotient T.K) C) (c : Backdrop T)
    {x y a : ℝ} (ha : 0 ≤ a) (hy : y - x ≤ 1) :
    (c.sky.energy (Profile.slab x y a)).toReal ≤ C * Real.exp x * a ^ 2 := by
  have hf : Piece (fun _ ↦ ()) ∅ x (y - x) a (Profile.slab (G := c.sky.G) x y a) := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro z; rw [Profile.coe_bar, indicator]; split <;> simp [ha]
    · intro z hz
      rw [add_sub_cancel]
      have hz' : z ∈ rect x y univ := by_contra fun hn ↦ hz (Profile.bar_notMem _ _ hn)
      exact ⟨hz'.1.1.le, hz'.1.2⟩
    · intro z w _ h₁ hle h₂ _
      rw [add_sub_cancel] at h₂
      left
      rw [Profile.bar_mem MeasurableSet.univ _ ⟨⟨h₁, hle.trans h₂.le⟩, trivial⟩,
        Profile.bar_mem MeasurableSet.univ _ ⟨⟨h₁.trans_le hle, h₂.le⟩, trivial⟩]
  have hm : (Profile.slab (G := c.sky.G) x y a).mass ≤ a := by
    rw [Profile.mass_slab, max_eq_left ha]
    exact mul_le_of_le_one_left ha (max_le hy zero_le_one)
  simpa using (h.const c).payVol (v := 1) ha (fun _ : Unit ↦ hf)
    (fun _ _ ne ↦ (ne rfl).elim) hy le_rfl (by simp; positivity)
    (Real.exp_le_one_iff.mpr (by norm_num)) (by simpa using hm)

end OAI.NumberTheory.Langlands.GaloisReciprocity
