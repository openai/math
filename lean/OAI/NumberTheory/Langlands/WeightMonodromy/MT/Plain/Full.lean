module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain.Metric

import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Full band at residue depth

When a band at residue depth has full log width, there is no
remaining slack. A change of angular base profile can instead
be included in the upgrade.

We also check that at sufficiently low energy the choice of
lift of the residue values makes no difference.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

open EN Analysis.Langlands.Square Thread Filter _root_.MeasureTheory

variable {G : Geo finiteKit} {p : ℕ} [Fact p.Prime] {T : Thermal (Cp p)}
  {n : ℕ} {f g : Image}


public lemma full [PictureAPI] (C : Input T G) (A : Sample p 0)
    {y} (hy : T.Slot (Nat.card A.residue) y)
    {q} (hq : IsTap q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a)
    {a} (hf : Mask f (Set.Icc a (a + A.width))) :
    C.ray (labOf A).lab q f y =
      C.ray (labOf A).lab 0 (f + slab (Set.Icc a (a + A.width)) q) y := by
  let I := Set.Icc a (a + A.width)
  have hi : Narrow A.width I := ⟨a,Set.Subset.rfl⟩
  have hg := hf.add (mask_slab hi measurableSet_Icc hq.reg hn)
  have h : crossEnergy q (f - (f + slab I q)) =
      ∫ x, slab I (fun a => -(q a)^2) x ∂rays := by
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    by_cases e : x.2 ∈ I
    · simp only [Pi.sub_apply,Pi.add_apply,slab_of_mem _ e]
      ring
    · simp only [Pi.sub_apply,Pi.add_apply,slab_of_notMem _ e]
      ring
  rw [← dist_eq_zero,← sq_eq_zero_iff,
    ray_distance C _ hy hq (show IsTap 0 from .const 0) hi hf hg]
  have hv : volume.real I = logCard (labOf A).lab := by
    rw [← show A.width = logCard (labOf A).lab from A.width_zero]
    simp [I,Measure.real, Real.volume_Icc, A.width_pos.le]
  simp only [Pi.zero_apply,sub_zero]
  rw [h,integral_slab measurableSet_Icc,hv,integral_neg]
  ring

variable [Control G] [Split G] [InputAPI] [RayAPI] [Bose.FreshAPI]
  (C : Input T G) (r : T.Rated)
include r

/-- Any alternative lift gives the same probe on a fixed small margin. -/
public lemma same_lift (A : Sample p n) (y : A → Whole p)
    (hy : ∀ x, Ball.proj p n (y x) = A.embed x) :
    T.Slot (Nat.card A.residue) (fun _ x => (y x : Cp p)) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ f, Fit A f → EnergyLE f d →
        C.ray (labOf A).lab 0 f (fun _ x => y x) = (window C A f).state := by
  have he (x : A) : Ball.proj p n (y x - A.lift x) = 0 := by simp [hy]
  have fresh := A.slot_of r (fun x => y x) (fun x => Ball.norm_lt (he x))
  obtain ⟨d₁,-,hd₁,h₁⟩ := margin_exists _ he
  obtain ⟨d₂,-,hd₂,h₂⟩ := margin_exists (n := n)
    (fun x : A × A => y (x.1+x.2) - y x.1 - y x.2) (by simp [hy])
  obtain ⟨d₃,-,hd₃,h₃⟩ := margin_exists (n := n)
    (fun x : A × A => y (x.1+x.2) - y x.1 - A.lift x.2) (by simp [hy])
  refine ⟨fresh,_,lt_min hd₁ (lt_min hd₂ hd₃),fun f hf hd => ?_⟩
  obtain ⟨I,hi,hb⟩ := hf.narrow
  have hm : Mask f I := ⟨hf.toFrame,hb⟩
  have ed := hd.enlarge (min_le_right ..)
  obtain ⟨x,hx⟩ := exists_slot C r (labOf A) fresh hi hm (ed.enlarge (min_le_left ..))
    (fun _ a b => h₂ (a,b))
  have lo : window C A f ≤ x := by
    change Sees (window C A f) x.state id
    rw [hx]
    exact sees C r (labOf A).lab fresh hf ⟨_,hi,hm⟩ (hd.enlarge (min_le_left ..)) id (fun _ => h₁)
  have hi' : x ≤ window C A f := by
    have e := (RayAPI.sensor r C).braid (labOf A).lab (labOf A) id (A.slot r) fresh hi hi hm hm
      (ed.enlarge (min_le_right ..)) le_rfl 1 (by simp)
      (fun _ a b => by rw [one_mul]; exact h₃ (b,a)) le_rfl (.of_forall fun _ => by simp)
    rw [Em.le_def,hx,state C r hf]
    rwa [warm_zero] at e
  rw [← hx,le_antisymm lo hi']

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Plain

