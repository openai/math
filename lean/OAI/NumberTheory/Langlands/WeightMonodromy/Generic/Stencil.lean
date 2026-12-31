module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Swatch

/-!
# Cutting out an orbit
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {K : Type} [NormedField K] {H : OpenSubgroup (AbsGal F)} {f : AbsGal F → K}
  (hn : H.toSubgroup.Normal) (a : AbsGal F)

include hn

omit [NumberField F] in
private theorem congrHit {g h : AbsGal F} (eq : (g : AbsGal F ⧸ H.toSubgroup) = h) :
    Hit H a g ↔ Hit H a h := by
  have := hn
  refine exists_congr fun x => ?_
  change _ ∈ H.toSubgroup ↔ _ ∈ H.toSubgroup
  rw [← QuotientGroup.eq_one_iff,← QuotientGroup.eq_one_iff]
  simp [eq]

open Classical in
private noncomputable def mask (H : OpenSubgroup (AbsGal F)) (a : AbsGal F) (f : AbsGal F → K) (g) :=
  if Hit H a g then f g else 0

private noncomputable def splice (H : OpenSubgroup (AbsGal F)) (f : AbsGal F → K) :
    ((AbsGal F ⧸ H.toSubgroup) → translateSpan f) →ₗ[K] (AbsGal F → K) where
  toFun r g := (r g).val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [NumberField F] in
private theorem splice_le :
    translateSpan (mask H a f) ≤ (splice H f).range := by
  classical
  have := hn
  refine translateSpan_le.mpr fun x => ?_
  refine ⟨fun q => if Hit H a (q.out*x) then ⟨_,rightTranslate_mem f x⟩ else 0,?_⟩
  funext g
  simp only [splice,LinearMap.coe_mk,AddHom.coe_mk,rightTranslate_apply,mask]
  rw [congrHit hn a (h:=g*x) (by simp)]
  split <;> rfl

open scoped Topology

variable (hu : ∀ᶠ v : FinPlace F in cofinite, ∀ g ∈ AbsGal.inertia v.Comp, v.loc.galMap g ∈ H)
include hu

open Classical in
private theorem vivid_mask (h : Vivid H f) : Vivid H (mask H a f) where
  cont := by
    apply continuous_iff_continuousAt.mpr
    intro g
    have ev : ∀ᶠ y : AbsGal F in 𝓝 g, (y : AbsGal F ⧸ H.toSubgroup) = (g : AbsGal F ⧸ H.toSubgroup) :=
      QuotientGroup.continuous_mk.continuousAt.eventually
        (show ∀ᶠ z in 𝓝 (g : AbsGal F ⧸ H.toSubgroup), z = (g : AbsGal F ⧸ H.toSubgroup) by simp [nhds_discrete])
    by_cases w : Hit H a g
    · exact h.cont.continuousAt.congr (ev.mono fun _ e => by simp [mask,congrHit hn a e,w])
    · exact (continuousAt_const (y:=0)).congr (ev.mono fun _ e => by simp [mask,congrHit hn a e,w])
  finite := by
    have : FiniteDimensional K (translateSpan f) := h.finite
    exact Submodule.finiteDimensional_of_le (splice_le hn a)
  central x g := by
    have e : Hit H a (x*g*x⁻¹) ↔ Hit H a g := by
      constructor <;> rintro ⟨y,hy⟩
      · exact ⟨y*x,by simpa [mul_assoc] using hy⟩
      · exact ⟨y*x⁻¹,by simpa [mul_assoc] using hy⟩
    simp [mask,e,h.central]
  unram := by
    have := hn
    filter_upwards [hu,h.unram] with v hv hv' g hg y
    have e : (v.loc.galMap g : AbsGal F ⧸ H.toSubgroup) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hv g hg)
    have ey : Hit H a (v.loc.galMap g * y) ↔ Hit H a y := congrHit hn a (by simp [e])
    simp [mask,ey,hv' g hg]
  stable J le r hr := by
    have := hn
    obtain ⟨s,rfl⟩ := splice_le hn a hr
    intro e
    have eq (g) (hg : g ∈ H) : splice H f s g = (s 1).val g := by
      change (s g).val g = _
      rw [(QuotientGroup.eq_one_iff _).mpr (show _ ∈ H.toSubgroup from hg)]
    intro g hg
    rw [eq g hg]
    exact h.stable J le (s 1).property
      (fun x hx => by rw [←eq x (le hx)]; exact e x hx) g hg

theorem depth_on [DeepAPI] {u : FinPlace E} (σ : u.Comp →+* K) (hs : Isometry σ)
    (d : Rich F) (h : Vivid H f) {t : FinPlace F → E} {b : ℕ} {C : ℝ} (pos : 0 ≤ C)
    (ht : ∀ᶠ v in degreeOne F, Hit H a v.aFrob →
      σ (algebraMap E u.Comp (t v)) = f v.aFrob ∧ Swatch v.p b C (t v)) :
    DepthResult {v | Hit H a v.aFrob} t (∀ g, Hit H a g → f g = 0) := by
  classical
  let s (v : FinPlace F) := if Hit H a v.aFrob then t v else 0
  have z : (∀ g, Hit H a g → f g = 0) ↔ mask H a f = 0 := by
    simp [funext_iff,mask]
  let S := {v : FinPlace F | Hit H a v.aFrob}
  have eq (j) : CommonDepth S t j ↔ CommonDepth S s j :=
    eventually_congr (Eventually.of_forall fun v =>
      imp_congr_right fun hv => by simp [s,show Hit .. from hv])
  change DepthResult S t _
  simp only [DepthResult,eq,z]
  refine swatch σ hs d (vivid_mask hn a hu h) hn a (b:=b) pos ?_
  filter_upwards [ht] with v hv
  by_cases hit : Hit H a v.aFrob
  · simp [mask,s,hit]
    exact hv hit
  · simp [mask,s,hit,Swatch.zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
