module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence

/-!
# Positive photos from coherent height
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED ArithmeticIntersections
open scoped InnerProductSpace

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Division.Laws] [PencilExtension.{0}] [HeightAPI]
variable (L : T.Level) (h : T.HeightSetup)

omit [HeightAPI] in
public theorem spect_real [B.R.Coherent] (hs : B.heightScalar.Valid)
    {d : Type} [Fintype d] {D : Diagram d L.H.B}
    (hd : L.hScalar.Horizontal D) {Z : L.H.B} (hz : 0 < brank Z) (x : d → ℂ) :
    B.heightScalar.vec (L.realDiagram (D.post (tRight Z))) x =
      B.heightScalar.vec (L.realDiagram D) x := by
  have hv := L.D.sub.scalar_valid hs false
  have hd' := hd.spect hv hz
  refine (L.D.sub.coe_hvec _ false hd' x).symm.trans
    ((congrArg Subtype.val ?_).trans (L.D.sub.coe_hvec _ false hd x))
  apply ext_inner_left ℂ
  intro y
  refine (isClosed_eq (f := fun y => ⟪y,_⟫_ℂ) (g := fun y => ⟪y,_⟫_ℂ)
    (by fun_prop) (by fun_prop)).closure_subset_iff.mpr ?_ (L.D.sub.dense_hvec hs false y)
  intro z hy
  obtain ⟨C,hc,rfl⟩ := hy
  rw [Set.mem_ofPred_eq, L.D.sub.inner_hvec hs hd' hc, L.D.sub.inner_hvec hs hd hc]
  exact hd.pair_spect hv hc hz _ _

include h
omit [Division.Laws] [PencilExtension] in
public theorem photo_real {d : Type} [Fintype d] {D : Diagram d L.H.B}
    (hd : L.hScalar.Horizontal D) (x : d → ℂ) (v : L.height)
    (e : B.heightScalar.vec (L.realDiagram D) x = v) :
    L.Photo D x v :=
  ⟨hd,e,h.action_realize L hd x v e⟩

attribute [local instance] InnerProductSpace.complexToReal

public theorem positive
    (rank : ∀ (z : L.Z) (X : L.H.G), L.H.rank ((L.D.translate false z).g X) = L.H.rank X)
    (same : ∀ q : LieQuotient T.K, (lie q).height ≤ (lie q).stageHeight false) :
    L.Outlook := by
  have hs := (h.setup L false).scalar
  let := (h.setup L false).coherent
  have hv := L.D.sub.scalar_valid hs false
  have hr := L.D.sub.realize_similarity hs false
  refine
    { valid := hv
      ambient_valid := hs
      rank_tr := rank
      tr := fun hd z => (h.setup L false).horizontal hd z
      realize := fun hd => hr.horiz hd
      gram_realize := fun hd x y => (hr.gram_post hd x y).trans (by simp)
      spect := fun {_} [_] {_ _ _} hd {_} hz =>
        L.photo_real h (hd.horizontal.spect hv hz) _ _
          ((L.spect_real hs hd.horizontal hz _).trans hd.vec)
      gram_spect := fun {_} [_] {_} hd {_} hz => hd.gram_spect hv hz
      efficient := ?_ }
  intro v ε he
  obtain ⟨A,w,ha,ew,k⟩ := h.efficient L false same v
    (show 0 < min ε (ε^2) by positivity)
  refine ⟨Unit, inferInstance, A, 1, w, ?_⟩
  have one : GaussRat.toComplex ∘ (1 : Unit → GaussRat) = 1 :=
    funext fun _ => map_one _
  rw [one]
  refine ⟨L.photo_real h ha _ _ ew,?_,k.trans_le (min_le_left ..)⟩
  have nw : ‖w‖ ^ 2 ≤ (gram A 1 1).re := by
    change ‖w.val‖ ^ 2 ≤ _
    rw [← ew, ← L.D.sub.coe_hvec _ false ha]
    exact L.D.sub.norm_sq_hvec_le hs ha _
  suffices dist v w ^ 2 < ε ^ 2 from lt_of_pow_lt_pow_left₀ 2 he.le this
  rw [dist_eq_norm_sub, norm_sub_sq_real]
  linarith [k.trans_le (min_le_right ..)]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
