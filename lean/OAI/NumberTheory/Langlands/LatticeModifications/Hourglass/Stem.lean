module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Movement
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Hourglass supplement: testing a selected motion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open Filter Supply PIT Cube
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}

variable (m : Motion M n)

/-- Re-test the hop itself. Singleton row on the empty word with unit base auxiliary
(tensored with the hop pedestal as always). Thus a vacuum test **on** that pedestal. -/
@[implicit_reducible]
def sprout (z : Entry I Idle) : Convoy M Idle n :=
  ⟨1, z, fun i _ => m i⟩

theorem sprout_tag (z : Entry I Idle) (v : Vtx n) :
    ((sprout m z).board.obj v).tag = level v • z :=
  (zero_add _)

variable {m} {s : Station I} {z : Entry I Idle} {Y : Fin n → I → Tokens}

private lemma fill_width (rad : Radii s m z Y) (v : Vtx n) :
    ∀ᶠ i in s.U.f, (fill Y v i).width = level v • z.year i := by
  filter_upwards [rad.disj, eventually_all.mpr rad.pay] with i disj pay
  have lev : level v = (Finset.univ.filter (fun j => v j = true)).card := by
    simp [level]
  funext c
  rw [lev, Pi.smul_apply, ← Finset.sum_const, Tokens.width, fill, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun j _ => congrFun (pay j) c
  · exact fun _ _ _ _ h => disj h

private lemma sprout_grade (i) (v : Vtx n) (j) :
    ((((sprout m z).board.obj v).box i).term j).g = (m i).gain v :=
  zero_add _

private lemma sprout_weight (i) (v : Vtx n) :
    weight M ((sprout m z).board.obj v).box i = (M.bench i).rank (m i).ped := by
  change ∑ _ : Unit, (M.bench i).rank (tUnit _ ⊗ₒ (m i).ped) = _
  simp [Bench.rank_tensor, Bench.rank_unit]

theorem sprout_included (c : Convoy M Idle n) (rad : Radii s m z Y)
    (sound : ∀ᶠ i in s.U.f, ∀ k, (c.hop i k).Sound)
    (sel : c.Selects s.U m) (clean : ∀ v, (c.board.obj v).box.Clean s.U) (v) :
    ∀ᶠ i in s.U.f, ((sprout m z).board.obj v).box.use i ⊆ (c.board.obj v).box.use i := by
  filter_upwards [rad.gain, sound, sel, clean ⊥, clean v] with i gain snd ⟨k, e⟩ x y
  specialize x k
  specialize y k
  change _ = ((c.base.box i).term k).g + (c.hop i k).gain ⊥ at x
  rw [(snd k).bot, add_zero] at x
  change _ = ((c.base.box i).term k).g + (c.hop i k).gain v at y
  rw [← x, e, gain] at y
  apply Batch.use_subset
  intro j
  rw [word, sprout_grade, gain, undeg_deg]
  exact (deg_cat y.symm).right.trans (Batch.subset_use ..)

theorem sprout_parcel (c : Convoy M Idle n) (rad : Radii s m z Y)
    (sound : ∀ᶠ i in s.U.f, ∀ k, (c.hop i k).Sound)
    (sel : c.Selects s.U m) (clean : ∀ v, (c.board.obj v).box.Clean s.U)
    {r : Roles I} (used : ∀ v, Usage s.U s.K s.F r (c.board.obj v).box.use)
    (v : Vtx n) : Parcel M s r ((sprout m z).board.obj v) := by
  have use := (used v).mono (sprout_included c rad sound sel clean v)
  refine ⟨⟨?_, use.toAllowed, ?_⟩, use, 1, ?_⟩
  · rw [sprout_tag, Entry.year_nsmul, Entry.width_nsmul]
    induction level v with
    | zero =>
      rw [zero_smul, zero_smul]
      exact Approaches.const (fun _ _ => rfl)
    | succ k ih =>
      rw [succ_nsmul, succ_nsmul]
      exact ih.add rad.approaches
  · filter_upwards [rad.gain, fill_width rad v] with i g w j
    simp only [word, sprout_grade, g, undeg_deg, w, sprout_tag, Entry.year_nsmul, Pi.smul_apply,
      and_self]
  · filter_upwards [sound, sel] with i snd ⟨k, e⟩
    rw [sprout_weight, ← e, (snd k).rank]

theorem sprout_use (rad : Radii s m z Y) (v) :
    ∀ᶠ i in s.U.f, ((sprout m z).board.obj v).box.use i = fill Y v i := by
  filter_upwards [rad.gain] with i g
  apply Finset.Subset.antisymm
  · refine Batch.use_subset _ _ fun _ => ?_
    rw [word, sprout_grade, g, undeg_deg]
  · have := Batch.subset_use ((sprout m z).board.obj v).box i ()
    rwa [word, sprout_grade, g, undeg_deg] at this

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
