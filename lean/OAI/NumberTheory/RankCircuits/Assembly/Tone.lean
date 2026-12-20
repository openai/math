/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Chirp

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


open Param ScaleSeq Filter
open scoped Whisk

section
omit [PlaceAPI]

/-- Region over which tangent-scale precision is needed. -/
@[trop_unfold] def Treble (ξ : ℝˢ) (s : Slot) :=
  s.Good (QS 80000) ∧ MF 2 s ∧ s.ell ≼ ξ

@[trop_unfold] private def Score (ξ q : ℝˢ) (s : Slot) :=
  MF q s ∧ s.ell ≼ₐ[q] ξ ∧
    s.t ≤ Q 90000 ∧ s.t⁻¹ ≤ Q 90000 ∧ s.ell⁻¹ ≤ Q 90000

private lemma Treble.score {ξ s} (h : Treble ξ s) (q) : Score ξ q s := by trop

private lemma Score.macro' {ξ s} (h : Score ξ 2 s) (hξ : ξ ≺ 1) (ω) :
    Macro ω s := by trop

def clipLevel (a : ℝˢ) :=
  Camp.main.G.res (min (Q 0) (max (-Q 0) a))

@[legal] theorem legal_clipLevel : Legal clipLevel :=
  Scale.legal_res_of_mod (by legal) (fun i => by trop)

private theorem clipLevel_eq {x} (h : x ≼ 1) : clipLevel x = Camp.main.G.res x := by
  rw [clipLevel,max_eq_right (by trop),min_eq_right (by trop)]

end

namespace Cab
variable (F : Cab z)


structure Tone (ξ ε : ℝˢ) : Prop where
  tiny : ε ≺ 1
  pos : 0 < ε
  orbit {s} : Treble ξ s → ∀ p q, NS p → NS q →
    ((F.orbit s p).nd (F.orbit s q)^2).val =ₐ[ε⁻¹] HParam.dsq (std z.rankR) p q
  angle {s} : Treble ξ s → ∀ x y u, (x ≼ 1) → (y ≼ 1) → (u ≼ 1) →
    ((F.dart s x).ntail (F.dart s y) (Camp.main.G.res u)).val =ₐ[ε⁻¹]
      bell (hsqrt (turnD (std z.rankR) x y)) u

variable {F} [SQ.Passage] [SQ.PassagePlus]

private lemma Lit.score (r : F.Lit) {ξ} (hξ : ξ ≺ 1) {s} (h : Score ξ 2 s) :
    LeanBand s ∧ Sheet z.rankR (F.sky s) := by
  obtain ⟨ω,f⟩ := r.macroscopic.exists
  exact ⟨(h.macro' hξ 2).narrow,f _ (h.macro' hξ ω)⟩

private theorem Lit.adagio (r : F.Lit) {ξ} (hξ : ξ ≺ 1) :
    ∀ᶠ b in Swell, ∀ s p q, Score ξ b s → MCoords b p → MCoords b q →
      ((F.orbit s p).nd (F.orbit s q)^2).val =ₐ[b] HParam.dsq (std z.rankR) p q := by
  have hG : ⊥ < Camp.main.G := by trop only
  unfold Score MF MCoords
  iterate 2 apply swPair
  apply swIntro
  intro f
  whisk
  intro idx h mp mq
  obtain ⟨i,j⟩ := r.score hξ h

  obtain ⟨a,ha⟩ := HParam.ns_iff.mpr mp
  obtain ⟨c,hc⟩ := HParam.ns_iff.mpr mq
  have e := (r.pas.near i j ha hc).pow 2
  rw [sq_ρ z.rankR_pos] at e
  exact AlmostEq.trans (HasSt.val.mpr e)
    (AlmostEq.symm (HParam.dsq_near (.of_std z.rankR) ha hc))

private theorem Lit.allegro (r : F.Lit) {ξ} (hξ : ξ ≺ 1) :
    ∀ᶠ b in Swell, ∀ s x y u, Score ξ b s → (x ≼ₐ[b] 1) → (y ≼ₐ[b] 1) → (u ≼ₐ[b] 1) →
    ((F.dart s x).ntail (F.dart s y) (clipLevel u)).val =ₐ[b]
      bell (hsqrt (turnD (std z.rankR) x y)) u := by
  have hG : ⊥ < Camp.main.G := by trop only
  unfold Score MF
  iterate 3 apply swPair
  apply swIntro
  intro f
  whisk
  intro idx h hx hy hu
  rw [clipLevel_eq hu]
  obtain ⟨i,j⟩ := r.score hξ h
  exact r.pas.dart_chirp i j hx hy hu


theorem Lit.tone (r : F.Lit) {ξ} (hξ : ξ ≺ 1) :
    ∀ᶠ ε in Slow, F.Tone ξ ε := by
  apply via_swell
  filter_upwards [swell_pos,swell_inf,r.adagio hξ,r.allegro hξ] with b p f n t
  refine ⟨by trop, by trop, ?_, ?_⟩
  · intro s h x y hx hy
    rw [inv_inv]
    exact n s _ _ (h.score b) (mcoords b hx) (mcoords b hy)
  · intro s h x y u hx hy hu
    rw [inv_inv, ← clipLevel_eq hu]
    exact t s x y u (h.score b) (by trop) (by trop) (by trop)
