module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.PushPull

/-!
# Patching a finite block sum

`patch_sum` starts with a baseline y in which certain row blocks
carry x. For the blocks b of a finite set, replace x there by
`X b ≥ x`. Output:

* additive volume gain w.r.t. baseline
* universal property for maps out (test on the baseline and
  the new summands)

Used for building certain direct sums, without needing the row
blocks to even cover the whole matrix.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ShiftedLattice Matrix

variable {ι : Type} [Sound] {W : Env ι} {A B : ThermalReg W.thermalScale}
    {x x' : Cell W A} {y : Cell W B}
    {M : Mats B.toFrame A} {N : Mats A.toFrame B}

lemma patch_one (u : Sends x y M) (v : Sends y x N)
    (e : ∀ i, N i * M i = 1) (h : x ≤ x') :
    ∃ z : Cell W B,
      vol z = vol y + (vol x' - vol x) * W.ratio A.bulk B.bulk ∧
      ∀ {C} {t : Cell W C} {T},
        Sends z t T ↔ Sends y t T ∧ Sends x' t (fun i => T i * M i) := by
  let f := x'.plate u.peer.fits
  let g := x.plate u.peer.fits
  let l := y.val
  have he : g.merge l M = l :=
    le_antisymm (Lat.merge_le.mpr ⟨u.arrow, le_rfl⟩) (Lat.merge_le.mp le_rfl).2
  have same : Same (origin W B) (f.merge l M) := by
    refine Same.trans (y := g.merge l M) (he.symm ▸ y.same) ?_
    exact Lat.same_push (Lat.same_sum (Lat.same_rescale (x.same.symm.trans x'.same) _)
      (Same.refl l)) _ _ _
  let z : Cell W B := ⟨⟨_, same⟩, (x'.small_plate u.peer.fits).merge y.small _⟩
  have guard_eq : f.guardAlong l M = g := by
    refine le_antisymm ?_ (Lat.le_guardAlong.mpr ⟨Cell.plate_mono h _, u.arrow⟩)
    exact (v.arrow'.comp ((Lat.le_guardAlong (x := f) (M := M)).mp le_rfl).2).congr
      (.of_forall e)
  obtain ⟨a,b⟩ := (Lat.merge_le (x := f) (y := l) (M := M)).mp le_rfl
  have in1 : Sends x' z M := ⟨u.peer,a⟩
  have in2 : y ≤ z := b
  refine ⟨z, ?_, fun r => ⟨r.pre in2, in1.trans r⟩, ?_⟩
  · rw [sub_mul, add_comm, sub_add_eq_add_sub, eq_sub_iff_add_eq,
      ← liftH_inj (H := RealGerm W.U), map_add, Cell.liftH_vol,
      ← Cell.vol_plate _ u.peer.fits, map_add,
      ← Cell.vol_plate _ u.peer.fits, Cell.liftH_vol]
    change vol (f.merge l M) + vol g = vol f + vol l
    rw [← guard_eq, Lat.defect]
  · rintro ⟨a,b⟩
    exact .of_arrow' a.peer (Lat.merge_arrow.mpr ⟨b.plate a.peer.back, a.arrow'⟩)

/-- Adding blocks on any baseline on which they split as x. -/
lemma patch_sum {κ : Type*} (s : Finset κ)
    (X : κ → Cell W A)
    (I : κ → Mats B.toFrame A) (P : κ → Mats A.toFrame B)
    (u : ∀ b, Sends x y (I b)) (v : ∀ b, Sends y x (P b))
    (e : ∀ b i, P b i * I b i = 1)
    (cross : ∀ b c, b ≠ c → ∀ i, P b i * I c i = 0)
    (h : ∀ b, x ≤ X b) :
    ∃ z : Cell W B,
      vol z = vol y + (∑ b ∈ s, (vol (X b) - vol x)) * W.ratio A.bulk B.bulk ∧
      ∀ {C} {t : Cell W C} {T},
        Sends z t T ↔ Sends y t T ∧ ∀ b ∈ s, Sends (X b) t (fun i => T i * I b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨y, by simp⟩
  | @insert b s hb ih =>
    obtain ⟨z,e_z,out⟩ := ih
    have hy : y ≤ z := sends_one.mp (out.mp (.refl z)).1
    have vv : Sends z x (P b) := out.mpr ⟨v b, by
      intro c hc
      exact (Sends.zero _ _ (.refl _)).congr fun i => (cross b c (ne_of_mem_of_not_mem hc hb).symm i).symm⟩
    obtain ⟨w,e_w,out'⟩ := patch_one ((u b).post hy) vv (e b) (h b)
    refine ⟨w, ?_, ?_⟩
    · rw [e_w, e_z, Finset.sum_insert hb, add_mul, add_assoc]
      exact congrArg _ (add_comm ..)
    · intros C t T
      rw [out', out, Finset.forall_mem_insert, and_assoc]
      exact and_congr_right' and_comm
