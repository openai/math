module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.MixTensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Table
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-!
# Bundle mixer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

variable {ι : Type} [Fintype ι] {R : Arith} {D X Y : ι → R.Bundle} {S T E : R.Bundle}

structure Mixer (D X : ι → R.Bundle) (S : R.Bundle) where
  table : Table (fun i => (D i).tensor (X i)) S

namespace Mixer

variable (s : Mixer D X S) (t : Mixer D Y T)

def obj : Mix (fun i => (D i).obj) (fun i => (X i).obj) S.obj :=
  ⟨s.table.rows, fun i => R.exact_left' _ (D i).isBundle.detectInto⟩

def gen : Mix (fun i => (D i).gen) (fun i => (X i).gen) S.gen :=
  ⟨s.table.gen, fun i => R.exact_leftG (D i).gen⟩

lemma incl (i) :
    s.gen.rows.incl i = ((D i).tensor (X i)).map S (s.obj.rows.incl i) := rfl

lemma has {f : ∀ i, Mor (X i).obj (Y i).obj} {g : Mor S.obj T.obj} (h : s.obj.Has t.obj f g) :
    s.gen.Has t.gen (fun i => (X i).map (Y i) (f i)) (S.map T g) := by
  have v := s.table.gen_has t.table h.rows
  simp_rw [Bundle.map_tensor, Bundle.map_aid] at v
  exact v

def amp (C : R.Bundle) : Mixer D (fun i => C.tensor (X i)) (C.tensor S) :=
  ⟨⟨(s.obj.left C.obj).rows⟩⟩

lemma amp_obj (C : R.Bundle) : (s.amp C).obj = s.obj.left C.obj := rfl

lemma map_twist (A B C : R.Bundle) :
    (A.tensor (B.tensor C)).map (B.tensor (A.tensor C)) (twist _ _ _).hom =
      (twist _ _ _).hom := by
  simp only [twist, IsoA.trans_hom, IsoA.symm_hom, IsoA.tensor]
  rw [Bundle.map_seq _ ((A.tensor B).tensor C), Bundle.map_seq _ ((B.tensor A).tensor C),
    Bundle.map_tAssoc_inv, Bundle.map_tAssoc_hom, Bundle.map_tensor,
    Bundle.map_tBraid_hom, IsoA.refl_hom, IsoA.refl_hom, Bundle.map_aid]

lemma amp_gen (C : R.Bundle) : (s.amp C).gen = s.gen.left C.gen := by
  apply Mix.ext_incl
  intro i
  rw [incl, amp_obj, Mix.left_incl, Mix.left_incl, incl,
    Bundle.map_seq _ (C.tensor ((D i).tensor (X i))), map_twist,
    Bundle.map_tensor, Bundle.map_aid]

lemma row (C : R.Bundle) (U : ∀ i, (X i).Cut) :
    (tLeft C.gen).sub (s.gen.join U) =
      (s.amp C).gen.join (fun i => (tLeft C.gen).sub (U i)) := by
  rw [amp_gen]
  exact s.gen.row _ (R.exact_leftG _).rightExact _

lemma column (C : R.Bundle) (Y : C.Cut) :
    (tRight S.gen).sub Y =
      (s.amp C).gen.join (fun i => (tRight (X i).gen).sub Y) := by
  rw [amp_gen]
  exact s.gen.column _ _

include s

lemma rank_total : S.rank = ∑ i, (D i).rank * (X i).rank := by
  rw [s.table.rank_total]
  exact Finset.sum_congr rfl fun i _ => R.rank_tensor _ _

lemma rank (L) : rk (s.gen.join L) = ∑ i, (D i).rank * rk (L i) := by
  rw [Mix.join, s.gen.rows.rank]
  simp_rw [← Sb.top_tensor, Sb.rk_tensor, Sb.rk_top]
  rfl

lemma dist (L M) :
    dist (s.gen.join L) (s.gen.join M) =
      ∑ i, (D i).rank * dist (L i) (M i) := by
  simp_rw [dist_eq_rdist, rdist, gap, ← s.gen.inf, s.rank, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

lemma degree_total :
    S.deg = ∑ i, ((D i).rank * (X i).deg + (D i).deg * (X i).rank) := by
  rw [s.table.degree_total]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk]
  exact R.deg_tensor _ _

variable {L : ∀ i, (X i).Cut} (h : ∀ i, (X i).Rational (L i))
include h

lemma rational : S.Rational (s.gen.join L) :=
  s.table.rational fun i => (h i).left_cyl _

lemma degree :
    S.rd (s.gen.join L) = ∑ i, ((D i).deg * rk (L i) + (X i).rd (L i) * (D i).rank) :=
  (s.table.degree fun i => (h i).left_cyl _).trans
    (Finset.sum_congr rfl fun i _ => (h i).rd_left_cyl _)

end Mixer

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
