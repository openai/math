module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Reading entropy laws (§D2)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT OAI.NumberTheory.Transcendence.Schanuel.Circuit Filter
open scoped unitInterval NNReal Topology

section
variable (A : Arena) {X Y Z W : Type} [Alphabet X]

lemma entropy_eq_bus (x : A X) (f : X → Y) :
    entropy x f = (A.readRay f).bus x := rfl

lemma ray_congr {f : X → Y} {g : X → Z} (h : Refines f g) (h' : Refines g f) :
    A.readRay f = A.readRay g := by
  refine Ray.ext fun t => ?_
  have := A.dist_read_of_refines h (t := (t : ℝ)) t.2
  rw [shannon_eq h h', sub_self, mul_zero, sq_eq_zero_iff, dist_eq_zero] at this
  exact this

lemma ray_prod [Alphabet Z] (f : X → Y) (g : Z → W) :
    A.readRay (Prod.map f g) = (A.readRay f).pack (A.readRay g) :=
  Ray.ext fun t => A.read_pair f g t.2

lemma ray_const (c : Y) (t : ℝ≥0) :
    A.readRay (fun _ : X => c) t = A.anchor X 0 := by
  have := (A.readRay (fun _ : X => c)).dist_eq t 0
  simpa using this

lemma ray_left [Alphabet Z] (f : X → Y) :
    A.readRay (fun p : X × Z => f p.1) = (A.readRay f).pack (A.readRay fun _ => ()) := by
  rw [← ray_prod]
  apply ray_congr
  · exact fun _ _ h => Prod.ext h rfl
  · exact fun _ _ h => congrArg Prod.fst h

lemma ray_right [Alphabet Z] (f : X → Y) :
    A.readRay (fun p : Z × X => f p.2) = (A.readRay fun _ => ()).pack (A.readRay f) := by
  rw [← ray_prod]
  apply ray_congr
  · exact fun _ _ h => Prod.ext rfl h
  · exact fun _ _ h => congrArg Prod.snd h

lemma ray_run [Alphabet Y] (e : X ≃ Y) (f : Y → Z) :
    A.readRay f = (A.readRay (fun p => f (e p))).map (isometry_run e) := by
  refine Ray.ext fun t => ?_
  change A.read f t = run e _
  rw [readRay_apply, A.run_read e _ t.coe_nonneg]
  congr 1
  ext
  simp

lemma flow_const (t : ℝ≥0) (c : Y) (x : A X) :
    (A.readRay (fun _ : X => c)).flow t x = x := by
  symm
  apply dist_eq_zero.mp
  simp

lemma flow_id (t : ℝ≥0) (x : A X) :
    (A.readRay (@id X)).flow t x = A.shift x t := by
  rw [readRay_id, A.shift_def, Line.shift_pos]

lemma flow_fst [Alphabet Y] (t : ℝ≥0) (x : A X) (y : A Y) :
    (A.readRay Prod.fst).flow t (x ⊠ y) = A.shift x t ⊠ y := by
  rw [ray_left _ (fun x => x), Ray.flow_pack, flow_const, ← flow_id]
  rfl

lemma flow_snd [Alphabet Y] (t : ℝ≥0) (x : A X) (y : A Y) :
    (A.readRay Prod.snd).flow t (x ⊠ y) = x ⊠ A.shift y t := by
  rw [ray_right _ (fun x => x), Ray.flow_pack, flow_const, ← flow_id]
  rfl

variable [Alphabet Y]

lemma ray_fst (A : Arena) (t : ℝ≥0) :
    A.readRay Prod.fst t = A.anchor X t ⊠ A.anchor Y 0 := by
  change A.readRay (fun p : X × Y => id p.1) t = _
  rw [ray_left A id, Ray.pack_apply, readRay_id, ray_const]
  rfl

lemma ray_snd (A : Arena) (t : ℝ≥0) :
    A.readRay Prod.snd t = A.anchor X 0 ⊠ A.anchor Y t := by
  change A.readRay (fun p : X × Y => id p.2) t = _
  rw [ray_right A id, Ray.pack_apply, readRay_id, ray_const]
  rfl

end

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
