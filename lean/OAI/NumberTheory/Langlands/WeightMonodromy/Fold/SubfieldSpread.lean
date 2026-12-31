module

public import OAI.NumberTheory.Langlands.AR.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.Length.SbDist

/-!
# Spreading estimates for a finite family of arrows

Join of the images. Iterated degree and distance bounds; recovering a generic
subobject when the arrows admit reverse maps, jointly splitting a scalar isomorphism.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

namespace Fold

open scoped Ac
variable {V : Type} {n : V → ℝ} (R : AR n)
variable {X Y X' Y' : R.C} {r : ℕ}

/-- Join of the images of `U` along a family of `r` arrows. -/
def spread (f : Fin r → Mor X Y) (U : Sb (R.gen X)) : Sb (R.gen Y) :=
  Finset.univ.sup fun i => (R.gen.map (f i)).push U

namespace spread

variable {R}

lemma le_iff {f : Fin r → Mor X Y} {U : Sb (R.gen X)} {W : Sb (R.gen Y)} :
    spread R f U ≤ W ↔ ∀ i, (R.gen.map (f i)).push U ≤ W := by
  simp only [spread, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]

lemma push (f : Fin r → Mor X Y) (f' : Fin r → Mor X' Y') (U : Sb (R.gen X))
    (x : Mor X X') (y : Mor Y Y')
    (h : ∀ i, f i ≫ₐ y = x ≫ₐ f' i) :
    (R.gen.map y).push (spread R f U) = spread R f' ((R.gen.map x).push U) := by
  refine eq_of_forall_ge_iff fun W => ?_
  rw [Mor.push_le_iff, le_iff, le_iff]
  refine forall_congr' fun i => ?_
  rw [← Mor.push_le_iff, ← Mor.seq_push, ← AF.map_seq, h, AF.map_seq, Mor.seq_push]

lemma dist (f : Fin r → Mor X Y) (U U' : Sb (R.gen X)) :
    (len R.G).sbDist (spread R f U) (spread R f U') ≤
      r * (len R.G).sbDist U U' := by
  have h (s : Finset (Fin r)) :
      (len R.G).sbDist (s.sup fun i => (R.gen.map (f i)).push U)
        (s.sup fun i => (R.gen.map (f i)).push U') ≤ s.card * (len R.G).sbDist U U' := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
        add_mul, Nat.cast_one, one_mul, add_comm]
      exact ((len R.G).sbDist_sup ..).trans (add_le_add ((len R.G).sbDist_push ..) ih)
  simpa only [spread, Finset.card_univ, Fintype.card_fin] using h Finset.univ

lemma bot (f : Fin r → Mor X Y) : spread R f ⊥ = ⊥ :=
  le_bot_iff.mp (le_iff.mpr fun _ => (Mor.push_bot _).le)

lemma size (f : Fin r → Mor X Y) (U : Sb (R.gen X)) :
    (len R.G).sb (spread R f U) ≤ r * (len R.G).sb U := by
  simpa [bot, Length.sbDist] using dist f U ⊥

lemma degree (h : R.Flat) (f : Fin r → Mor X Y) (U : Sb (R.gen X))
    {a : ℝ} (ha : ↑a ≤ R.d X U) : (↑((r : ℝ) * a) : EReal) ≤ R.d Y (spread R f U) := by
  have hh (s : Finset (Fin r)) :
      (↑((s.card : ℝ) * a) : EReal) ≤ R.d Y (s.sup fun i => (R.gen.map (f i)).push U) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.sup_insert, Finset.card_insert_of_notMem hi, Nat.cast_add,
        add_mul, Nat.cast_one, one_mul, add_comm, EReal.coe_add]
      exact (add_le_add (ha.trans (h.d_le_push (f i) U)) ih).trans <|
        (R.d_super Y _ _).trans (add_le_of_nonpos_right (h.d_nonpos _ _))
  simpa only [spread, Finset.card_univ, Fintype.card_fin] using hh Finset.univ

section
variable {G : Ac} [Abel G] {A B : G}

/-- Maps carrying one subobject into another are closed under addition. -/
private def stable (U : Sb A) (W : Sb B) : AddSubmonoid (Mor A B) where
  carrier := {f | f.push U ≤ W}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    apply Mor.push_le_iff.mpr
    intro x hx
    rw [Mor.mem_pull, Mor.add_apply]
    exact W.add_mem (Mor.push_le_iff.mp hf hx) (Mor.push_le_iff.mp hg hx)

private lemma nsmul_push [Measured G] (U : Sb A) (m : ℕ)
    (hm : (m • aid A).Epic) : (m • aid A).push U = U := by
  have hmon := (len_faithful G).monic_of_rk ((len G).rk_epic hm)
  refine (len_faithful G).sb_eq ?_ ((len G).sb_push_monic hmon U)
  exact (stable U U).nsmul_mem (show aid A ∈ stable U U from (Mor.aid_push U).le) m

end

lemma recover (f : Fin r → Mor X Y) (g : Fin r → Mor Y X) (m : ℕ)
    (eqn : ∑ i, (g i ≫ₐ f i) = m • aid Y)
    (he : (m • aid (R.gen Y)).Epic)
    {U : Sb (R.gen X)} {W : Sb (R.gen Y)}
    (hg : ∀ i, (R.gen.map (g i)).push W ≤ U)
    (hs : (len R.G).sb W = r * (len R.G).sb U) :
    W = spread R f U := by
  have hm : m • aid (R.gen Y) ∈ stable W (spread R f U) := by
    rw [← R.gen.map_aid]
    change m • R.gen.mapHom Y Y (aid Y) ∈ _
    rw [← map_nsmul, ← eqn, map_sum]
    refine AddSubmonoid.sum_mem _ fun i _ => ?_
    change (R.gen.map _).push _ ≤ _
    rw [AF.map_seq, Mor.seq_push]
    exact ((R.gen.map (f i)).push_mono (hg i)).trans (le_iff.mp le_rfl i)
  have hle : W ≤ spread R f U := (nsmul_push W m he).symm.le.trans hm
  exact (len_faithful _).sb_eq hle (le_antisymm ((len R.G).sb_mono hle)
    ((size f U).trans_eq hs.symm))

end spread
end Fold
end OAI.NumberTheory.Langlands.WeightMonodromy
