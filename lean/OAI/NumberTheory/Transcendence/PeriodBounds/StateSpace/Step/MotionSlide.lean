module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Mesh.LabelChart

/-!
# Shifting digit positions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter Topology

variable {ι κ : Type} {B C L H B' L' H' : DigitBand ι}
variable (c : ι → ℤ)

lemma shift_zero (B : DigitBand ι) : B.shift 0 = B := by
  funext i
  ext <;> simp

lemma shift_add (d : ι → ℤ) (B : DigitBand ι) :
    B.shift (c + d) = (B.shift c).shift d := by
  funext i
  ext <;> simp [add_assoc]

lemma shift_neg (B : DigitBand ι) : (B.shift (-c)).shift c = B := by
  rw [← shift_add, neg_add_cancel, shift_zero]

lemma tendsto_shift : Tendsto (shift c) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [eventually_ge_atTop (B.shift (-c))] with C h
  simpa only [shift_neg] using LabelChart.shift_le c h

lemma low_shift (B : DigitBand ι) (d : ι → ℤ) :
    (B.shift c).low (d+c) = (B.low d).shift c := by
  funext i
  ext <;> simp [max_add_add_right, min_add_add_right]

lemma high_shift (B : DigitBand ι) (d : ι → ℤ) :
    (B.shift c).high (d+c) = (B.high d).shift c := by
  funext i
  ext <;> simp [max_add_add_right, min_add_add_right]

variable [Digit] {A : Arena}

def along (hb : B' = B.shift c) : Labels B ≃ Labels B' :=
  hb.symm ▸ (B.slide c).toEquiv

lemma along_val (hb : B' = B.shift c) (x : Labels B) (i : ι) :
    (along c hb x i).val = (x i).val := by
  cases hb
  exact LabelChart.slide_value ..

lemma along_zero (B : DigitBand ι) :
    along 0 (B.shift_zero.symm) = Equiv.refl (Labels B) :=
  Equiv.ext fun _ => funext fun _ => ZMod.val_injective _ (along_val ..)

lemma along_add {d : ι → ℤ}
    (hb : B' = B.shift c) (hc : C = B'.shift d) (h : C = B.shift (c+d)) :
    along (c+d) h = (along c hb).trans (along d hc) :=
  Equiv.ext fun x => funext fun i => ZMod.val_injective _ (by
    rw [Equiv.trans_apply, along_val, along_val, along_val])

lemma along_xy (hb : B' = B.shift c) (x : Labels B) :
    (along c hb x).xy = (fun i => tick (c i)) * x.xy := by
  cases hb
  exact funext fun i => B.slide_xy c x i

namespace Parts
variable (p : B.Parts L H) (q : B'.Parts L' H')
    (hb : B' = B.shift c) (hl : L' = L.shift c) (hh : H' = H.shift c)

lemma along_join (x : Labels L) (y : Labels H) :
    along c hb (p.split.symm (x,y)) = q.split.symm (along c hl x, along c hh y) := by
  apply Labels.xy_injective
  simp only [along_xy, join_xy, mul_add]

lemma along_comm (x : Labels L) (y : Labels H) :
    q.split (along c hb (p.split.symm (x,y))) = (along c hl x, along c hh y) := by
  rw [along_join c p q hb hl hh, Equiv.apply_symm_apply]

lemma along_splice (x : A (Labels L)) (y : A (Labels H)) :
    run (along c hb) (p.splice x y) =
      q.splice (run (along c hl) x) (run (along c hh) y) := by
  rw [splice, splice, ← run_par, ← run_seq, ← run_seq]
  exact congrArg (run · (x ⊠ y)) (Equiv.ext fun _ => along_join c p q hb hl hh _ _)

end Parts

lemma steps_shift [Finite ι] (B : DigitBand ι) (t : Therm) (d : ι → ℤ) :
    run (B.slide c).toEquiv (B.steps A t d) = (B.shift c).steps A t (d+c) := by
  refine (Parts.along_splice c (B.cut d) ((B.shift c).cut (d+c)) rfl
    (B.low_shift c d) (B.high_shift c d) (A.anchor _ t.l) (A.anchor _ t.u)).trans ?_
  rw [A.run_anchor, A.run_anchor]
  rfl

lemma crop_slide [Arena.Facts] (h : C ≤ B) (x : A (Labels B)) :
    crop (LabelChart.shift_le c h) (run (B.slide c).toEquiv x) =
      run (C.slide c).toEquiv (crop h x) := by
  refine (congrArg (Arena.gradeQ (finish (LabelChart.shift_le c h)).split)
    (Arena.gradeK_run _ _ _ _ _
      (Parts.along_comm c (B.cut C.lo) ((B.shift c).cut (C.lo+c)) rfl
        (B.low_shift c _) (B.high_shift c _)) x)).trans ?_
  exact Arena.gradeQ_run _ _ _ _ _
    (Parts.along_comm c (finish h) (finish (LabelChart.shift_le c h))
      (B.high_shift c C.lo) rfl (B.high_shift c C.hi)) _

lemma slide_stitch (B : DigitBand (ι ⊕ κ)) (c : ι ⊕ κ → ℤ)
    (x : A (Labels (B.pull Sum.inl))) (y : A (Labels (B.pull Sum.inr))) :
    run (B.slide c).toEquiv (B.stitch x y) =
      (B.shift c).stitch
        (run ((B.pull Sum.inl).slide (c ∘ Sum.inl)).toEquiv x)
        (run ((B.pull Sum.inr).slide (c ∘ Sum.inr)).toEquiv y) := by
  erw [stitch, stitch, ← run_par, ← run_seq, ← run_seq]
  refine congrArg (run · (x ⊠ y)) (Equiv.ext fun p => ?_)
  funext i
  cases i <;> rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
