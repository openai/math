module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.BranchJoint
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.BUP.Matches.BandUltra
import OAI.NumberTheory.Langlands.PriceBand
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase

/-! Reading r and bandHigh through joint limits. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak.Knot

open DG _root_.CategoryTheory Filter Topology

section
variable {S T : Knot} {k : ℝ} {x : S.C.Obj} {y : T.C.Obj}

lemma Match.read_r (m : Match k S x T y) (p : ℝ) :
    S.price.r p x = T.price.r p y := by
  induction m with
  | step g h f a x y i =>
    exact ((DMap.shows_one.mp a.shows).r p x).symm.trans (Price.r_iso _ p i)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

lemma Offers.read_band {f : S.C ⟶ T.C} (o : S.Offers T f 1) (g : Good k T)
    (a b : ℝ) (x : S.C.Obj) :
    T.price.bandHigh T.pay a b (f.obj x) = S.price.bandHigh S.pay a b x := by
  rw [Price.bandHigh_eq, Price.bandHigh_eq]
  refine intervalIntegral.integral_congr fun p _ => ?_
  refine (g.capped.charge.iso ((DMap.shows_one.mp o.shows).upper p x).some).trans ?_
  exact (o.pay _).trans (by simp)

lemma Match.read_band (m : Match k S x T y) (a b : ℝ) :
    S.price.bandHigh S.pay a b x = T.price.bandHigh T.pay a b y := by
  induction m with
  | step g h f o x y i =>
    exact (o.read_band h a b x).symm.trans (Price.bandHigh_iso _ h.capped.charge _ _ i)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

end

variable {I : Type} {U : UFrame I} [U.CI] [BUP.Law] {k : ℝ}
    {S : I → Knot} {T : Knot} {x : ∀ i, (S i).C.Obj} {y : T.C.Obj}

lemma Joint.read_r (j : Joint U k S x T y) (p : ℝ) :
    Tendsto (fun i => (S i).price.r p (x i)) U.f (𝓝 (T.price.r p y)) := by
  obtain ⟨K,h,q,-,-,w,e,m⟩ := j
  rw [← m.read_r]
  exact (h.tendsto_r p w).congr fun i => (S i).price.r_iso p (e i).some.symm

lemma Joint.read_band (j : Joint U k S x T y) (g : ∀ i, Good k (S i)) (a b : ℝ) :
    Tendsto (fun i => (S i).price.bandHigh (S i).pay a b (x i)) U.f
      (𝓝 (T.price.bandHigh T.pay a b y)) := by
  obtain ⟨K,h,q,c,t,w,e,m⟩ := j
  rw [← m.read_band]
  have r := h.tendsto_bandHigh (W := q) (Z := fun i => (S i).pay) c.capped
    (.of_forall fun i => (g i).capped) (fun _ ay => t (h.run ay)) (h.aligned_now w) a b
  exact r.congr fun i => (S i).price.bandHigh_iso (g i).capped.charge _ _ (e i).some.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Peak.Knot
