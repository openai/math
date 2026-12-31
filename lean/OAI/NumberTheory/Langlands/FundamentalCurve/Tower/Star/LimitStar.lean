module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LimitSpec
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Structure at the full level
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Star

open ArithmeticIntersections Arith WireSys.SubRightAct
open Set Filter Topology

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (h : T.Star)
  [HaveRestricts] [IntervalAPI]

include h

theorem maximal (x : T.D.Pt) (y : T.D.Spec) (l : x.toPoint ≤ y) :
    x.toPoint = y :=
  h.ext fun q => (h.good q).maximal ((h.quotient q).restrict x) _
    (monotone_res (h.sub q) l)

theorem orbit (x : T.D.Pt) : IsOpenMap (fun z : T.Z => z • x) := by
  intro U o
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨z,m,rfl⟩
  obtain ⟨I,K,oI,oK,iz,kz,s⟩ := isOpen_prod_iff.mp o z.1 z.2 m
  obtain ⟨q,V,oV,vz,k⟩ := LieQuotient.basis (oK.mem_nhds kz)
  have a := h.quotient q
  let f := fun w : TimeGroup q.G => w • a.restrict x
  have oo : IsOpen (f '' (I ×ˢ V)) := (h.good q).orbit _ _ (oI.prod oV)
  refine ⟨a.restrict ⁻¹' (f '' (I ×ˢ V)), ?_, oo.preimage a.continuous_restrict,
    ⟨T.timeProj q z, ⟨iz,vz⟩, (a.smul z x).symm⟩⟩
  rintro y ⟨g,hg,e⟩
  obtain ⟨w,rfl⟩ := a.surjective g
  obtain ⟨u,u1,rfl⟩ := a.fiber_restrict ((a.smul w x).trans e)
  have uw : T.timeProj q (u*w) ∈ I ×ˢ V := by rw [map_mul,u1,one_mul]; exact hg
  exact ⟨u*w,s ⟨uw.1,k uw.2⟩,mul_smul ..⟩

theorem clear [ClearAPI] (x : T.D.Pt) : (T.D.sub.stage false).Clear x.toPoint := by
  apply h.top.clear
  intro X p hp
  apply h.top.answer_approx hp
  intro ε he
  obtain ⟨q,r,hr,l⟩ := h.approx hp he
  obtain ⟨v,a⟩ := (h.star q).answer ((h.good q).clear ((h.quotient q).restrict x)) hr
  exact ⟨r,v,l,(h.top.answer_res (h.star q) (h.sub q) hr).mp a⟩

theorem mem_collects {K : Set T.D.Spec} (k : IsCompact K)
    (c : Collects K (T.D.sub.horiz false).R.deg) (x : T.D.Pt) :
    x.toPoint ∈ K := by
  apply h.mem k
  intro q
  apply (h.good q).mem_of_collects ((h.quotient q).restrict x).ng
    (k.image (T.D.continuous_res _))
  obtain ⟨m,e⟩ := res_map (h.sub q)
  rw [e]
  exact c.restrict m


variable [HavePointCore]

theorem lift {S : Arith} (m : Map (T.D.sub.horiz false).R S) :
    Function.Surjective (Point.restrict m) := by
  intro x
  by_cases hx : x.IsGeneric
  · exact ⟨Point.generic S,(Point.isGeneric_iff.mp ((show (Point.generic S).IsGeneric
      from fun _ => rfl).restrict m)).trans (Point.isGeneric_iff.mp hx).symm⟩
  have c := (collects_ratio (IsBoundedSize.degree S).toIsTorsionSize).mono (subset_univ _)
  obtain ⟨y,-,e⟩ := h.mem_collects (isCompact_univ.image (Point.continuous_restrict m))
    (c.restrict m) ⟨x,hx⟩
  exact ⟨y,e⟩

theorem structured [ClearAPI] : T.D.Structured where
  toEquicont := h.top.equicont
  maximal := h.maximal
  orbit := h.orbit
  ratio := h.mem_collects ((isClosed_closure.preimage Point.embedding.continuous).isCompact)
    (collects_ratio (IsBoundedSize.degree _).toIsTorsionSize)
  lift := h.lift
  clear := h.clear
  toWspLaws := h.top.wspLaws h.clear

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Star
