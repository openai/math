module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Rows.RowsSub
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Bundles in rows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Rows

variable {ι : Type} [Fintype ι]

section
variable {C : Ac.{0}} [Abel C] {X : ι → C} {S : C} (s : Rows X S)

lemma inclMonic (i) : (s.incl i).Monic :=
  Mor.Monic.of_seq (g := s.proj i) (by rw [s.diag]; exact (Mor.IsIso.aid _).monic)

lemma value (v : Sb S → ℝ) (zero : v ⊥ = 0)
    (add : ∀ A B, v (A ⊔ B) + v (A ⊓ B) = v A + v B)
    (L : ∀ i, Sb (X i)) :
    v (s.bundle L) = ∑ i, v ((s.incl i).push (L i)) := by
  classical
  let P i := (s.incl i).push (L i)
  suffices ∀ F : Finset ι, v (F.sup P) = ∑ i ∈ F, v (P i) from this _
  intro F
  induction F using Finset.induction_on with
  | empty => simp [zero]
  | @insert i F hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, ← ih, ← add]
    have k : F.sup P ≤ (s.proj i).pull ⊥ := by
      rw [Finset.sup_le_iff]
      intro j hj
      have ne : j ≠ i := by exact fun e => hi (e ▸ hj)
      rw [← Mor.push_le_iff]
      unfold P
      rw [← Mor.seq_push, s.off ne, Mor.zero_push]
    have h : P i ⊓ F.sup P = ⊥ := by
      refine le_bot_iff.mp ((inf_le_inf le_rfl k).trans ?_)
      unfold P
      rw [← Mor.push_inf_pull, ← Mor.seq_pull, s.diag]
      simp
    rw [h, zero, add_zero]

end

variable {R : Arith}

lemma degree {X : ι → R.C} {S : R.C} (s : Rows X S) (L : ∀ i, Sb (X i)) :
    R.deg (s.bundle L).obj = ∑ i, R.deg (L i).obj := by
  convert s.value (fun A => R.deg A.obj) (R.deg_bot _) R.deg_sup_add_deg_inf L using 1
  exact Finset.sum_congr rfl fun i _ => (R.deg_push_of_monic (s.inclMonic i) _).symm

lemma degree_total {X : ι → R.C} {S : R.C} (s : Rows X S) :
    R.deg S = ∑ i, R.deg (X i) := by
  simpa [s.bundle_top] using s.degree (fun _ => ⊤)

lemma rank {X : ι → R.G} {S : R.G} (s : Rows X S) (L : ∀ i, Sb (X i)) :
    rk (s.bundle L) = ∑ i, rk (L i) := by
  convert s.value rk (Sb.rk_bot _) rk_sup_add_rk_inf L using 1
  exact Finset.sum_congr rfl fun i _ => ((len R.G).sb_push_monic (s.inclMonic i) _).symm

lemma rank_total {X : ι → R.G} {S : R.G} (s : Rows X S) :
    R.rank S = ∑ i, R.rank (X i) := by
  rw [R.rank_eq_len]
  simpa [s.bundle_top] using s.rank (fun _ => ⊤)

end Rows

variable {R : Arith} {ι : Type} [Fintype ι] {X Y : ι → R.Bundle} {S T : R.Bundle}

structure Table (X : ι → R.Bundle) (S : R.Bundle) where
  rows : Rows (fun i => (X i).obj) S.obj

namespace Table

variable (s : Table X S) (t : Table Y T)

def gen : Rows (fun i => (X i).gen) S.gen where
  incl i := (X i).map S (s.rows.incl i)
  proj i := S.map (X i) (s.rows.proj i)
  diag i := by rw [Bundle.map_seq_map, s.rows.diag, Bundle.map_aid]
  off h := by rw [Bundle.map_seq_map, s.rows.off h, Bundle.map_zero]
  total := by
    simp_rw [Bundle.map_seq_map]
    rw [← Bundle.map_aid, ← s.rows.total]
    simp [Bundle.map, Mor.sum_seq, Mor.seq_sum]

lemma gen_has {f g} (h : s.rows.Has t.rows f g) :
    s.gen.Has t.gen (fun i => (X i).map (Y i) (f i)) (S.map T g) := by
  intro i
  simp only [gen, Bundle.map_seq_map, h i]

lemma fiber (L) :
    S.fiber (s.rows.bundle L) =
      s.gen.bundle (fun i => (X i).fiber (L i)) := by
  apply le_antisymm
  · rw [s.gen.le_bundle]
    intro i
    exact le_trans (S.fiber_push (X i) (s.rows.proj i) _).ge
      ((X i).monotone_fiber (s.rows.proj_bundle L i).le)
  rw [s.gen.bundle_le]
  intro i
  exact le_trans ((X i).fiber_push S (s.rows.incl i) _).ge (S.monotone_fiber (s.rows.incl_le L i))

include s

lemma rank_total : S.rank = ∑ i, (X i).rank :=
  s.gen.rank_total

lemma degree_total : S.deg = ∑ i, (X i).deg :=
  s.rows.degree_total

variable {L : ∀ i, (X i).Cut} (h : ∀ i, (X i).Rational (L i))
include h

lemma fiber_sat : S.fiber (s.rows.bundle (fun i => (X i).sat (L i))) = s.gen.bundle L := by
  simp_rw [s.fiber, fun i => (h i).fiber_sat]

lemma rational : S.Rational (s.gen.bundle L) :=
  ⟨_, s.fiber_sat h⟩

lemma sat : S.sat (s.gen.bundle L) = s.rows.bundle (fun i => (X i).sat (L i)) := by
  apply le_antisymm
  · rw [s.rows.le_bundle]
    intro i
    rw [(h i).le_sat_iff, S.fiber_push (X i), (s.rational h).fiber_sat]
    exact (s.gen.proj_bundle L i).le
  rw [(s.rational h).le_sat_iff, s.fiber_sat h]

lemma degree : S.rd (s.gen.bundle L) = ∑ i, (X i).rd (L i) := by
  rw [(s.rational h).rd_eq, s.sat h, s.rows.degree]
  simp_rw [fun i => (h i).rd_eq]

end Table

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
