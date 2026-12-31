module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Short

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Saturate
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Seed
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.AFBasic

/-! Length completeness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

open scoped Topology

omit [Serre.Available.{0}] in
private lemma compare {C : Ac} [Abel C] {X Y Z : C} (S : Sb X) {p : Mor X Y} {q : Mor X Z}
    (hk : p.ker = q.ker) : Nonempty (IsoA (p.push S).obj (q.push S).obj) := by
  let f := S.incl ≫ₐ p
  let k := S.incl ≫ₐ q
  rw [← S.range_incl, ← Mor.range_seq, ← Mor.range_seq]
  refine ⟨f.factor_epic.iso k.factor_epic ?_⟩
  rw [← (Sb.incl_monic f.range).ker_seq _,
    ← (Sb.incl_monic k.range).ker_seq _, f.factor_incl, k.factor_incl,
    Mor.ker_seq, Mor.ker_seq, hk]

private lemma sub_unbox {Z : d.D} (S : Sb Z) : d.ι.sub S = d.unbox S :=
  Sb.ext fun _ => Sb.mem_iff (S := S) |>.symm

private lemma sync {Z : d.D} (S T : Sb Z) :
    ENNReal.ofReal (gap S T) = deltaGap g (d.unbox S) (d.unbox T) := by
  let p := d.ι.map T.proj
  have h : p.ker = (d.unbox T).proj.ker := by
    rw [Sb.ker_proj, ← sub_unbox, d.exact.leftExact.sub_eq_ker_proj]
  obtain ⟨e⟩ := compare (d.unbox S) h
  change ENNReal.ofReal (gap S T) = fee g (((d.unbox T).proj.push (d.unbox S)).obj)
  rw [Sb.gap_eq_rk, Length.rk, Mor.range_seq, Sb.range_incl]
  rw [← fee_iso g e, ← sub_unbox, ← d.exact.sub_push]
  exact (d.ofReal_len _).trans (fee_iso _
    (d.exact.leftExact.objComp_isIso _).iso)

private lemma dist_gap {Z : d.D} (S T : Sb Z) :
    (len _).sbDist S T = gap S T + gap T S := by
  rw [← Sb.dist_eq]
  rfl

instance [g.U.CI] : LengthComplete d.D where
  complete X S cauchy := by
    let V : Ultrafilter ℕ := Ultrafilter.of atTop
    obtain ⟨n,hn⟩ := (d.short X).bound
    let T := fun n => d.unbox (S n)
    obtain ⟨U,hU⟩ := saturate hn T V T
    refine ⟨d.box U, ?_⟩
    intro ε hε
    obtain ⟨N,hN⟩ := cauchy (ε/2) (half_pos hε)
    refine ⟨N,fun i hi => ?_⟩
    have sync (A B : Sb X) :
        ENNReal.ofReal ((len _).sbDist A B) =
          deltaGap g (d.unbox A) (d.unbox B) + deltaGap g (d.unbox B) (d.unbox A) := by
      rw [dist_gap, ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..), Dial.sync, Dial.sync]
    suffices (len _).sbDist (S i) (d.box U) ≤ ε/2 by exact lt_of_le_of_lt this (half_lt_self hε)
    apply (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).mp
    rw [sync]
    apply le_of_tendsto ((hU i).1.add (hU i).2)
    have hv : ∀ᶠ j in (V : Filter ℕ), N ≤ j :=
      Ultrafilter.of_le atTop (eventually_ge_atTop N)
    filter_upwards [hv] with j hj
    exact (sync _ _).ge.trans (ENNReal.ofReal_le_ofReal (hN i hi j hj).le)

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
