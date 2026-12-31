module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.CompactPrinciple
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.ArchUnique
public import OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin.PrimeUnique
import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitScene.RecordSize
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-! Scalar compact principle: pitch, uniqueness, exhaustion. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin

open ArithmeticIntersections Arith TimeGroup WireSys.SubRightAct

private theorem pitch_times (z : Z) (v) :
    z.1.toAdd ∈ (Place.ratEquiv.symm v).times ↔ z ∈ wave v := by
  cases v with
  | none => rw [wave_none, Place.ratEquiv_symm_none]; exact iff_of_true trivial trivial
  | some q =>
    rw [wave_p, Place.ratEquiv_symm_some, Place.times, FinPlace.q_rat, FinPlace.p_ratEquiv_symm]
    simp [logPrime, eq_comm, AddSubgroup.mem_zmultiples_iff]

private theorem fixed {X : Type} [TopologicalSpace X] [MulAction Z X] [ContinuousSMul Z X] {x : X}
    (ho : IsOpenMap (fun z : Z => z • x))
    (hc : IsCompact (MulAction.orbit Z x)) :
    ∃ z : Z, z • x = x ∧ z ≠ 1 := by
  by_contra! hn
  have he := Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (by fun_prop) (fun z w eq =>
    inv_mul_eq_one.mp (hn (z⁻¹ * w) (by rw [mul_smul, ← eq, inv_smul_smul]))) ho
  have hu : IsCompact (Set.univ : Set Z) := by
    rw [he.isInducing.isCompact_iff, Set.image_univ]
    exact hc
  have hs : Function.Surjective (fun z : Z => z.1.toAdd) :=
    fun t => ⟨(Multiplicative.ofAdd t,1),rfl⟩
  apply (show ¬ CompactSpace ℝ from not_compactSpace_iff.mpr inferInstance)
  constructor
  rw [← hs.range_eq, ← Set.image_univ]
  exact hu.image (by fun_prop)

variable {B : Base} [B.Valid] [B.R.Grouping] [B.R.GroupingEval]
    (p : B.Prelim)
local notation "m" => B.artin F

variable [B.R.Ambient] [TotalOnKit B.R]
    {L : ℝ} {t : Tape B.P L} {l : t.Label G} (h : BeamScene l (B.artin F))

variable [SlopeTensor B.R] [EvalPointKit B.R] [HavePointCore] [RectangleTheory]

include p h

theorem principle (hc : ∀ v, (m).D.Calibrated (B.compact v)) :
    CompactPrinciple B (m).D := by
  have s : (m).Staged := ⟨_,_,_,h.toOrbitScene⟩
  have lit (v) (e : (B.compact v).Eval) : (m).Lit e := by
    obtain ⟨z,hz,ne⟩ := fixed (h.spec.orbit _) ((hc v).compact_orbit e)
    exact ⟨z, (h.depthSupport_iff (x := (hc v).pt e) rfl).mpr hz, ne⟩
  constructor
  · intro v a b
    suffices ∃ z : Z, z • (hc v).pt a = (hc v).pt b by
      obtain ⟨z,hz⟩ := this
      exact ⟨z, congrArg Pt.toPoint hz⟩
    cases v with
    | none =>
      exact ⟨1, by rw [one_smul]; exact Pt.embedding.injective (arch_unique p h (lit _ a) (lit _ b))⟩
    | some q =>
      refine prime_unique q p h (fun i => (hc _).pt (Bool.rec a b i)) ?_
      intro i z
      obtain ⟨e,he⟩ := (hc _).smul_pt z (Bool.rec a b i)
      exact ⟨e, congrArg Pt.toPoint he⟩
  · intro v a r
    have eq (z : Z) : (m).D.actPoint z ((m).D.tan a) = (m).D.tan a ↔
        z.1.toAdd ∈ (Place.ratEquiv.symm v).times := by
      rw [pitch_times, ← pitch_lit p s v a (lit v a) ((hc v).pt a) rfl z]
      change (z • (hc v).pt a).toPoint = ((hc v).pt a).toPoint ↔ _
      exact (Pt.embedding (D := (m).D)).injective.eq_iff
    exact ⟨fun h => ⟨(Multiplicative.ofAdd r,1),(eq _).mpr h,rfl⟩, by rintro ⟨z,h,rfl⟩; exact (eq _).mp h⟩
  · intro x hx
    obtain ⟨z,hz,ne⟩ := fixed (h.spec.orbit _) hx
    obtain ⟨d,hd,-,hp⟩ := Profile.ContactTest.exists_pos isOpen_univ trivial ne
    obtain ⟨w,A,C,ok,-,N,ht,r,pos⟩ := h.detects_fix hd hp hz
    have he := h.record_size ok r (isBoundedSize_residual p.coprime)
    rw [p.exhausts F ⟨fun u => A.interaction_nonneg C u, h.braid.interaction ok⟩, mul_zero] at he
    obtain ⟨v,a,u,ha⟩ := h.hits p.coprime he pos
    have ha' : (hc v).pt a = u • x := Pt.embedding.injective ha
    obtain ⟨b,hb⟩ := (hc v).smul_pt u⁻¹ a
    rw [ha', inv_smul_smul] at hb
    exact ⟨v,b, congrArg Pt.toPoint hb.symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.ScalarArtin
