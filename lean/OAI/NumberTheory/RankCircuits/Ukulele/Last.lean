module
public import OAI.NumberTheory.RankCircuits.Ukulele.Resonate
public import OAI.NumberTheory.RankCircuits.Ukulele.Band
public import OAI.NumberTheory.EllipticRank.Oscillator.Strings

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Archive
open Square Uke Igneous NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive)

variable {I : NSA.Obj.{0}} (tag : Actor z.E ⟶ᵢ I)

private theorem wheel_tag : Spool.Label (z.stringKey tag) z.ukeSpool.wheel := by
  change Spool.Label (z:=z.main) (z.stringKey tag) z.finger
  standardize
  intro i j h
  simp only [Pas.bundle_apply] at h
  split_ifs at h with _ a b <;> try contradiction
  dsimp only; rw [a,b]

private theorem actor_tag {A : ActorMat z.E}
    (h : ∀ i j, A i j ≠ 0 → tag i = tag j) (d : z.k.K) :
    Spool.Label (z.stringKey tag) (z.mainLift (d • awaken z.E A)) := by
  standardize with h
  intro i j n
  simp only [Pas.bundle_apply, Pas.strand_apply, Matrix.smul_apply] at n
  split_ifs at n with _ b <;> simp at n
  dsimp only; rw [b,h _ _ n.2]

private theorem tuner_tag (d : z.k.K) :
    Spool.Label (z.stringKey tag) (z.main.scalar d) := by
  standardize
  intro i j h
  by_cases e : i = j
  · rw [e]
  · simp [e] at h

/-- Long register with tagged stability: for strung cuts use
stability on both numerator and denominator; denominator preserves cut exactly
by dimension. -/
theorem exists_strings : ∃ _ : z.Ukulele, z.HasStrings := by
  refine ⟨z.ukulele,?_⟩
  intro I tag U h A f a
  let M := awaken z.E A
  have m := z.tuned f.awaken.mod
  have c := z.tuning_clears M
  let d := z.tuning M
  have i := (z.tuning_bijective m).1
  have r : (z.chords.root d).image U = U := by
    refine HX.Obj.Sub.eq_of_le_of_dim_ge ?_ (i.dim_image U).ge
    change (z.ukeSpool.run (z.mainLift (NF.scalar _ d))).image U ≤ U
    rw [z.mainLift_clone.scalar]
    exact z.ukeSpool.stable _ (z.wheel_tag tag) U h
      (z.main.ok_scalar c.whole) (z.tuner_tag tag d)
  change (z.soundboard M).image U ≤ U
  refine Hom.image_le_iff.mpr fun x g => ?_
  apply i.apply_mem_image.mp
  rw [r, ← Hom.mul_apply,(z.soundboard_strike m).clear c.whole c.integral]
  exact Hom.map_mem (z.ukeSpool.stable _ (z.wheel_tag tag) U h
    (z.mainLift_clone.ok c.integral) (z.actor_tag tag a d)) g

end OAI.NumberTheory.RankCircuits.Archive
