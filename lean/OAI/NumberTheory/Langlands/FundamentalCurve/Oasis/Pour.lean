module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Spring
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Mirage
import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Oasis

open Filter AG ED ArithmeticIntersections Arith HeightFacts
open Division Section Section.Geo
open scoped Ac Topology

variable [Curve] [OriginData] [LineData] [Division] [Realize] [ClearNight]
attribute [local instance] ClearNight.panes

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {s : ∀ i, Scalar (R i)} {p : Passage U R S}
  {d e : Type} [Fintype d] [Fintype e]


open Division.Laws

variable {F : File R d} {A : Team S d}

lemma Crossing.base_limit (a : Crossing p F A) :
    Tendsto (fun i => base (F i)) U.f (𝓝 (base A)) :=
  (a.bridge (vb_line 0)).tendsto_rank

variable [Laws] [FiberLaw] [GeometryLaw]

private lemma pour_one [PencilExtension.{0}]
    {t : Scalar S} (w : t.Valid) (g : Elliptic t.target A) :
    IsEuler bdeg Set.univ (lines A) (euler bdeg Set.univ (lines A)) :=
  Scalar.Family.isDegree
    ⟨w,Upper.univ,(ellipticEquivalence w.effective).lines_pencil g⟩

variable [PencilExtension.{0}]

private lemma pour_all (v : ∀ i, (s i).Valid)
    (f : Ready U s F) (a : Crossing p F A) (M) :
    Tendsto (fun i => euler bdeg Set.univ (lines (F i)) M) U.f
      (𝓝 (euler bdeg Set.univ (lines A) M)) := by
  have j (i) := pour_one (v i) (f.elliptic i)
  have k := pour_one (dew_valid p v) (a.elliptic f.elliptic)
  refine rect_tendsto (fun i => (j i).toRect) k.toRect ?_ M
  intro W
  simp only [fun i => (j i).eval (Set.mem_univ W), k.eval (Set.mem_univ W)]
  exact (a.bridge (vb_line W)).tendsto_deg.ofReal

lemma pour (v : ∀ i, (s i).Valid)
    (f : Ready U s F) (a : Crossing p F A) (r : 0 < base A) (x y) :
    Tendsto (fun i => internalGram (F i) x y) U.f (𝓝 (internalGram A x y)) :=
  ((pour_all v f a (0 + dir x y)).sub (pour_all v f a 0)).div
    a.base_limit.ofReal (Complex.ofReal_ne_zero.mpr r.ne')

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
