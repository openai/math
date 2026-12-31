module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
public import OAI.NumberTheory.Langlands.Depth
public import OAI.NumberTheory.Langlands.Profile.Pull
import OAI.NumberTheory.Langlands.OverlapExt
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.Profile.InteractionLemmas

/-!
# Recover depth at any straight projection
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Tower.Level _root_.MeasureTheory Function

/-- Additional compatibility: Lie contacts read ideal depths. -/
class HaveContactDepth : Prop extends HaveLevelContact, ContactTheory where
  reads {B : Base} [B.Valid] {T : Tower B} [T.Valid] (q : LieQuotient T.K) (v) (e) :
    (T.motion q).ReadsDepth e ((lie q).contact ((lie q).compactPt v e))

variable {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

omit [IsCompactLie G] in
private theorem test_pull {K : Type} [Group K] [TopologicalSpace K]
    [MeasurableSpace K] [BorelSpace K] [IsCompactLie K]
    (φ : K →ₜ* G) {b : Profile G} (hb : b.ContactTest) :
    (b.pull φ).ContactTest where
  continuous := hb.continuous.comp (TimeGroup.map φ).continuous
  off := by
    have h : tsupport (b.pull φ) ⊆ TimeGroup.map φ ⁻¹' tsupport b :=
      closure_minimal (fun x hx => subset_tsupport b (a := TimeGroup.map φ x) hx)
        ((isClosed_tsupport b).preimage (TimeGroup.map φ).continuous)
    intro hx
    exact hb.off (by simpa using h hx)

namespace Tower.Proj

variable [HaveContactDepth] {m : PrimeMotion B.P G} {π : T.K →ₜ* G}
  (hp : T.Proj m (TimeGroup.map π)) (hm : m.IsLevel)
  (v : _) (e : (B.compact v).Eval)

include hp hm

theorem reads_contactOn :
    m.ReadsDepth e (((full : T.Level).compactPt v e).asPlacePt.contactOn π) := by
  let q := LieQuotient.ofHom π
  let φ : q.G →ₜ* G := LieQuotient.ofHomIncl π
  have he : φ.comp q.proj = π := DFunLike.ext _ _ (LieQuotient.ofHomIncl_proj _)
  have hs : Surjective φ := by
    intro y
    obtain ⟨x,hx⟩ := hp.surjective hm (1,y)
    exact ⟨_, (DFunLike.congr_fun he x.2).trans (congrArg Prod.snd hx)⟩
  have ht := ((T.proj_motion q).transition_iff hp (T.isLevel q) (TimeGroup.map φ)).mpr
    (DFunLike.ext _ _ fun z => Prod.ext rfl (DFunLike.congr_fun he z.2))
  refine ⟨?_⟩
  intro b hb
  have h0 := image_eq_zero_of_notMem_tsupport hb.off
  have hi := (contactLaw (T.isLevel q)).project hm hs ht ((contactLaw hm).cone hb) h0
  have hx : ((full : T.Level).compactPt v e).asPlacePt.contactOn q.proj =
      (lie q).contact ((lie q).compactPt v e) :=
    ((lie q).contact_eq_contactOn v e).symm
  rw [← he, PlacePt.contactOn_comp, hx, ← Profile.fee_pull _ _ h0]
  exact ((HaveContactDepth.reads q v e).reads (test_pull φ hb)).trans
    (congrArg (fun I : B.R.Ideal => e.loss I.quot) hi)

theorem contactOn_eq {ν : Measure (TimeGroup G)} (hz : ν {1} = 0)
    (h : ∀ b : Profile G, b.ContactTest → m.contactDepth e b = b.fee ν) :
    ((full : T.Level).compactPt v e).asPlacePt.contactOn π = ν := by
  apply (PlacePt.good_contactOn ..).finite.ext_crossing hz
  intro A E hd
  have hh : (A.crossing E).ContactTest :=
    ⟨A.continuous_crossing E, A.one_notMem_tsupport_interaction E hd⟩
  exact ((hp.reads_contactOn hm v e).reads hh).trans (h _ hh)

end Tower.Proj
end OAI.NumberTheory.Langlands.FundamentalCurve
