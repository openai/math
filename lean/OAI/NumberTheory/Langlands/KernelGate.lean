module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Reorient
public import OAI.NumberTheory.Langlands.MotionContact

/-!
# Complexified transverse divisor pull and graph formulas
-/

@[expose] public section

noncomputable section

open OAI.LinearAlgebra.Langlands

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground
open HeckeLFunctions CategoryTheory
variable (G : Ground) {P Q : Permission G.Z}

def divPullC (s : P ⟶ Q) : Q.DvsC G.Pt →ₗ[ℂ] P.DvsC G.Pt :=
  Complexif.map (G.divPull s)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open _root_.MeasureTheory CompactlySupported TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {P Q : Permission (TimeGroup K)}
open CategoryTheory

variable (K) in
abbrev land : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Ground where
  K := K
  Pt := PlacePt K
  contact := PlacePt.contact

abbrev pullD (s : P ⟶ Q) : Q.DvsC (PlacePt K) →ₗ[ℂ] P.DvsC (PlacePt K) :=
  (land K).divPullC s

variable (s : P ⟶ Q)

lemma pullD_re (f) : (pullD s f).re = (land K).divPull s f.re := rfl

lemma pullD_im (f) : (pullD s f).im = (land K).divPull s f.im := rfl

open Permission

variable [(land K).DivPull]

lemma pullD_unary (i x) :
    pullD s (Q.unaryC _ i x) =
      P.unaryC _ (s.sub.label i).leg (turnC (s.sub.label i).z x) := by
  have : ContinuousConstSMul (land K).Z (land K).Pt :=
    inferInstanceAs (ContinuousConstSMul (TimeGroup K) (PlacePt K))
  apply Complexif.ext
  · rw [pullD_re, unaryC_re, unaryC_re, (land K).divPull_unary]
    congr 1; ext1; simp [turnC_apply]; rfl
  · rw [pullD_im, unaryC_im, unaryC_im, (land K).divPull_unary]
    congr 1; ext1; simp [turnC_apply]; rfl

variable (p : PairIdx Q.n) (b : CcOnC (Q.perm p))

omit [(land K).DivPull] in
private lemma push_edge (q : PairIdx P.n) (g : C_c(TimeGroup K, ℂ))
    (hr : ∃ t : CcOn (P.perm q), (pullD s (Q.graphC _ p b)).re = P.graph _ q t ∧
      ∀ z, t.val z = (g z).re)
    (hi : ∃ t : CcOn (P.perm q), (pullD s (Q.graphC _ p b)).im = P.graph _ q t ∧
      ∀ z, t.val z = (g z).im) :
    ∃ h, pullD s (Q.graphC _ p b) = P.graphC _ q ⟨g,h⟩ := by
  obtain ⟨t,rt,tr⟩ := hr
  obtain ⟨u,iu,ui⟩ := hi
  have tm : g ∈ CcOnC (P.perm q) := by
    have e : joinCC ⟨t.val,u.val⟩ = g := by
      ext1; apply Complex.ext
      · rw [joinCC_re]; exact tr _
      · rw [joinCC_im]; exact ui _
    rw [← e]; exact joinCC_mem _ t.prop u.prop
  refine ⟨tm, ?_⟩
  apply Complexif.ext
  · rw [rt, graphC_re]; congr 1; ext; simp [tr]
  · rw [iu, graphC_im]; congr 1; ext; simp [ui]

lemma pullD_graph_lt (h : (s.sub.label p.i).leg < (s.sub.label p.j).leg) :
    ∃ hm, pullD s (Q.graphC _ p b) = P.graphC _ ⟨_,_,h⟩
      ⟨swing (s.sub.label p.i).z (s.sub.label p.j).z b.val, hm⟩ := by
  apply push_edge
  · obtain ⟨t,e,f⟩ := ((land K).divPull_spec s).graph_lt p (splitOn _ b).re h
    rw [pullD_re, graphC_re]
    refine ⟨t,e,fun z => ?_⟩
    rw [f]
    simp [div_eq_mul_inv, swing_apply]
  · obtain ⟨t,e,f⟩ := ((land K).divPull_spec s).graph_lt p (splitOn _ b).im h
    rw [pullD_im, graphC_im]
    refine ⟨t,e,fun z => ?_⟩
    rw [f]
    simp [div_eq_mul_inv, swing_apply]

lemma pullD_graph_gt (h : (s.sub.label p.i).leg > (s.sub.label p.j).leg) :
    ∃ hm, pullD s (Q.graphC _ p b) = P.graphC _ ⟨_,_,h⟩
      ⟨checkGraph (swing (s.sub.label p.i).z (s.sub.label p.j).z b.val), hm⟩ := by
  apply push_edge
  · obtain ⟨t,e,f⟩ := ((land K).divPull_spec s).graph_gt p (splitOn _ b).re h
    rw [pullD_re, graphC_re]
    refine ⟨t,e,fun z => ?_⟩
    rw [f]
    simp [-scale_inv, div_eq_mul_inv, checkGraph_apply, swing_apply]
  · obtain ⟨t,e,f⟩ := ((land K).divPull_spec s).graph_gt p (splitOn _ b).im h
    rw [pullD_im, graphC_im]
    refine ⟨t,e,fun z => ?_⟩
    rw [f]
    simp [-scale_inv, div_eq_mul_inv, checkGraph_apply, swing_apply]

omit [Stabilizers K] [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K]
    [HasContact K] [(land K).DivPull] in
lemma miss_swing (h : (s.sub.label p.i).leg = (s.sub.label p.j).leg) :
    1 ∉ tsupport ⇑(swing (s.sub.label p.i).z (s.sub.label p.j).z b.val) := by
  let i := s.sub.label p.i
  let j := s.sub.label p.j
  let f (z : TimeGroup K) := i.z * z * j.z⁻¹
  have he : f 1 ∉ Q.perm p := by
    intro hf
    have h' := (respect_iff _).mp s.respect p (f 1) hf
    have eq : i.leg = (f 1 • j).leg := h
    apply (allowed_eq eq).mp h'
    change i.z = f 1 * j.z
    simp [f]
  intro hn
  apply he
  apply b.prop
  have hc : IsClosed (f ⁻¹' tsupport ⇑b.val) :=
    (isClosed_tsupport _).preimage (by unfold f; fun_prop)
  refine closure_minimal ?_ hc hn
  intro z hz
  change f z ∈ tsupport ⇑b.val
  apply subset_tsupport
  intro e
  apply hz
  rw [swing_apply]
  exact (congrArg (scale i.z • ·) e).trans (smul_zero _)

lemma pullD_graph_eq (h : (s.sub.label p.i).leg = (s.sub.label p.j).leg) :
    ∃ u, pullD s (Q.graphC _ p b) = P.unaryC _ (s.sub.label p.i).leg u ∧
      ∀ x, u x = ∫ z, swing (s.sub.label p.i).z (s.sub.label p.j).z b.val z ∂x.contact := by
  obtain ⟨ur,er,fr⟩ := ((land K).divPull_spec s).graph_eq p (splitOn _ b).re h
  obtain ⟨ui,ei,fi⟩ := ((land K).divPull_spec s).graph_eq p (splitOn _ b).im h
  change C_c(PlacePt K,ℝ) at ur ui
  refine ⟨joinCC ⟨ur,ui⟩, ?_, fun x => ?_⟩
  · apply Complexif.ext
    · rw [pullD_re, graphC_re, unaryC_re]
      refine er.trans (congrArg _ ?_)
      ext; simp
    · rw [pullD_im, graphC_im, unaryC_im]
      refine ei.trans (congrArg _ ?_)
      ext; simp
  · have hi := x.good_contact.finite.integrable (f := ⇑(swing _ _ b.val))
      (swing _ _ b.val).continuous (swing _ _ b.val).hasCompactSupport (miss_swing s p b h)
    apply Complex.ext
    · rw [joinCC_re]
      refine Eq.trans ?_ (integral_re hi)
      refine (fr x).trans ?_
      simp [swing_apply, div_eq_mul_inv, integral_const_mul]
    · rw [joinCC_im]
      refine Eq.trans ?_ (integral_im hi)
      refine (fi x).trans ?_
      simp [swing_apply, div_eq_mul_inv, integral_const_mul]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
