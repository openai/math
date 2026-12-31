module

public import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.Envelope
import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.RelaxRect
import OAI.NumberTheory.Langlands.LMS.Stage.LimitBase.RelaxSum
import OAI.NumberTheory.Langlands.BT.LimitComplete

/-! # Assembling the relaxed stage -/

public section

namespace OAI.NumberTheory.Langlands.LMS.Stage.LimitBase

open Filter Topology
universe u v

variable {ι : Type u} {U : Ultrafilter ι}
  {C : ι → Ac.{u}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{u}} [Tensor D] [Rows D] {V : Type v} {n : V → ℝ}
  {R : Row.Limit U C D} {S : ∀ i, Stage (C i) n} (P : LimitBase R S)

structure LocalLimit (v : V) where
  L : LMS D
  r : P.G.Solar L
  loc : VLimit R (fun i => (S i).L v) L
  solar {a A} {ha : R.Rep a A} {x X} (hx : (P.gen.row ha).Rep x X) :
    (loc.row ha).Rep (fun i => (S i).R v (x i)) (r X)
  conv {a A} {ha : R.Rep a A} {x X z Z}
      (hx : (P.gen.row ha).Strong x X) (hz : (loc.row ha).Strong z Z) :
    Tendsto (fun i => ((S i).R v).J (x i) (z i)) U (𝓝 (r.J X Z))

variable [(UFrame.mk U).CI] (M : ∀ v, P.LocalLimit v)

private lemma refs {A : Row D} (s : Finset V) (Z : ∀ v, (M v).L A) :
    Supermodular fun X => P.val X + ↑(∑ v ∈ s, n v * (M v).r.J X (Z v)) := by
  obtain ⟨a, ha⟩ := R.surj A
  choose z hz using fun v => ((M v).loc.row ha).strong_surj (Z v)
  refine P.ref_supermod ha ?_ (fun i => (S i).ht.ref_supermod s (fun v => z v i))
  intro x X hx
  exact tendsto_finsetSum _ fun v _ => ((M v).conv hx (hz v)).const_mul _

include M in
theorem build [P.G.Cone] [P.G.Pure]
    (rep : ∀ {a A} {ha : R.Rep a A} {x X}, (P.gen.row ha).Strong x X → ∀ {s : ℝ}, 0 < s →
      (P.gen.row ha).Rep (fun i => dilate s (x i)) (dilate s X))
    (pair : ∀ i {A} (x : (S i).G A), Supermodular (pairing x)) :
    ∃ T, Nonempty (Ultra R S T) := by
  obtain ⟨i⟩ := (UFrame.mk U).nonempty
  let H : Height P.G n (fun v => (M v).L) (fun v => (M v).r) :=
    { d := P.val
      top := fun _ => 0
      ne_top := P.val_finite
      d_zero := P.val_zero
      d_shift := by intros; simp [P.val_shift]
      d_dilate := P.val_dilate rep
      usc := P.usc
      ref_supermod := P.refs M
      d_act := P.val_act
      d_sum := P.val_sum
      top_mul := by intros; simp
      le_d_mul := by intro A B X Y; simpa using P.le_mul X Y }
  let T : Stage D n :=
    ⟨P.G, _, _, H, inferInstance, inferInstance, ⟨P.val_nonpos, fun _ => rfl⟩, (S i).pos⟩
  refine ⟨T, ⟨?_⟩⟩
  exact {
    gen := P.gen
    loc := fun v => (M v).loc
    solar := fun v => (M v).solar
    d := P.le_val
    get_d := P.attain
    rect := by intro rect A B X Y; exact P.val_rect pair rect
  }

end OAI.NumberTheory.Langlands.LMS.Stage.LimitBase
