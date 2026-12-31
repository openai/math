module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Fountain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Ready.Intake
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Streams
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Spring
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Pools
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Drops
import OAI.NumberTheory.Langlands.FundamentalCurve.Oasis.Pour
import OAI.NumberTheory.Langlands.ED.Section.Geo.Horizon.Daylight
import OAI.NumberTheory.Langlands.ED.Pairing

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
lemma base_trivial (A : Team S d) :
    brank (A (trivialLine d)) = base A :=
  brank_iso (A.iso (QC.unit_isLine _).isBundle (vb_line _) (iso (LineData.unitIso d)))

variable [Laws] [FiberLaw] [GeometryLaw] [PencilExtension.{0}]

section
variable {t : Scalar S} {A : Team S d} {B : Team S e}
    (w : t.Valid) (f : Elliptic t.target A) (g : Elliptic t.target B)
include w f g

lemma combine : ∃ C, BundleProduct t A B C := by
  have v := w.effective
  obtain ⟨C,h,n⟩ := Horizon.daybreak (skyNoon d e)
    (ellipticEquivalence v) (ellipticEquivalence v) (ellipticEquivalence v)
    v t.preservesTensor f g
  exact ⟨C,h,n⟩

lemma join_pair {C} (h : BundleProduct t A B C)
    (ra : 0 < base A) (rb : 0 < base B) :
    0 < base C ∧ ∀ x y,
      heightPair t A B x y = internalGram C (leftRow x) (rightRow y) := by
  have v := w.effective
  have x : t.Horizontal (lines A) := ⟨(ellipticEquivalence v).lines_pencil f,ra⟩
  have y : t.Horizontal (lines B) := ⟨(ellipticEquivalence v).lines_pencil g,rb⟩
  have z : t.Product (lines A) (lines B) (lines C) := by
    refine ⟨?_,⟨(skyNoon d e).restrict h.natural.some⟩⟩
    rw [joint_univ]
    exact (ellipticEquivalence v).lines_pencil h.toElliptic
  exact ⟨(x.product y z).pos,x.pair_eq w y z⟩

end

theorem wellspring [∀ i, (R i).Coherent]
    (p : Passage U R S) (v : ∀ i, (s i).Valid) : Fountain p s where
  scalar := dew_valid p v
  exists_cross f := streams p f.ui
  elliptic f a := a.elliptic f.elliptic
  products := pools p
  glows := drops
  rank a := a.base_limit
  internal := pour v
  height {d e} _ _ {F G A B} f a ra g b rb x y := by
    choose H u using fun i => combine (v i) (f.elliptic i) (g.elliptic i)
    have h : Ready U s H := pools p f g u
    obtain ⟨C,⟨c⟩⟩ := streams p h.ui
    obtain ⟨dawn,_⟩ := drops a b c (fun i => (u i).natural.some)
    obtain ⟨r,e⟩ := join_pair (dew_valid p v)
      (a.elliptic f.elliptic) (b.elliptic g.elliptic)
      ⟨c.elliptic h.elliptic,⟨dawn⟩⟩ ra rb
    rw [e x y]
    apply (pour v h c r _ _).congr'
    filter_upwards [a.base_limit.eventually (lt_mem_nhds ra),
      b.base_limit.eventually (lt_mem_nhds rb)] with i xi yi
    exact ((join_pair (v i) (f.elliptic i) (g.elliptic i) (u i) xi yi).2 x y).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Oasis
