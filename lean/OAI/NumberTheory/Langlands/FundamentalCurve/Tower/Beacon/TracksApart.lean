module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon.Tracks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tint.TintPlace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PairTwistLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TintTransfer
import OAI.NumberTheory.Langlands.Profile.Continuous

/-!
# Cross and freshness of tracking lines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped NNReal Topology
open Tint

variable {B : Base} [B.Valid] [Base.BallotAPI]
  {T : Tower B} (b : T.Beacon)
variable {I : Type} {U : UFrame I} {R : Arith}
  (p : Passage U (fun _ => B.R) R) (r : Reel U.f)

variable {b p r} {r' : Reel U.f} {L L' : Lines T.K R}

omit [B.Valid] [Base.BallotAPI] in
private theorem smaller (L : Lines T.K R) (f : Profile T.K) {s : ℝ} (hs : s ≤ 0) :
    ∃ g : Profile T.K, Continuous g ∧ L.path g (-1) ≤ L.path f s := by
  rw [← neg_neg s,L.path_neg _ (neg_nonneg.mpr hs)]
  let q := (-s).toNNReal • f
  obtain ⟨C,hC⟩ := q.bdd
  obtain ⟨g,hg,_,_,he⟩ := Profile.exists_bump q.hasCompactSupport
    isOpen_univ (Set.subset_univ _) C.toNNReal
  refine ⟨g,hg,L.negative_anti (a := q) fun x => ?_⟩
  by_cases hx : q x = 0
  · rw [hx]; exact g.nonneg _
  rw [he _ (subset_tsupport _ hx)]
  exact (le_abs_self _).trans ((hC x).trans (le_max_left _ _))

theorem Tracks.cross (h : b.Tracks p r L) (h' : b.Tracks p r' L')
    (hd : ∀ i, Disjoint (r.window i) (r'.window i))
    (f hf g hg) : (L.place f hf).Coprime (L'.place g hg) := by
  rw [coprime_iff]
  intro s t hs ht
  obtain ⟨f',hc,hf'⟩ := smaller L f hs
  obtain ⟨g',hc',hg'⟩ := smaller L' g ht
  have k : Apart (L'.path g' (-1)) (L.path f' (-1)) :=
    (h' g' hc' _).lub_unit (h f' hc _) p.unit.formPair (.of_forall fun i =>
      b.roll_apart_of_disjoint (by norm_num) (by norm_num) (hd i).symm)
  exact (k.of_le hf' (line (L.place f hf) hs)).symm.of_le hg' (line _ ht)

omit [Base.BallotAPI] in
private theorem avoids (r : Reel U.f) (w : Finset Nat.Primes) :
    ∀ᶠ i in U.f, Disjoint w (r.window i) := by
  have h : ∀ᶠ i in U.f, ∀ p : w, p.val ∉ r.window i :=
    eventually_all.mpr fun p => r.avoids _
  exact h.mono fun _ hi => Finset.disjoint_left.mpr fun p hp => hi ⟨p,hp⟩

theorem Tracks.fresh [GoodModelAPI] (h : b.Tracks p r L)
    {m : Map B.R R} (d : Diagonal p m)
    (f hf s t) : m.IsFresh ((L.place f hf).window s t) where
  toIsTorsion := by infer_instance
  zero_tensor X _ := by
    refine IsZeroA.of_iso ?_ (tBraid _ (m.c X))
    rw [reduce_zero_iff]
    obtain ⟨g,hg,hgf⟩ := smaller L f (neg_nonpos.mpr (show 0 ≤ width s t from le_max_right _ _))
    apply top_unique
    exact (d.eclipse_old (h g hg _) (fun _ => b.roll_nonpos _ _ _ (by norm_num))
      (fun i => (avoids r (r.window i)).mono fun _ hi =>
        b.roll_apart_of_disjoint (by norm_num) (by norm_num) hi) X).ge.trans
      (Tint.of_le hgf (bar_le (L.place f hf) _ _) _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Beacon
