module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Unary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Unary.UnaryBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Background purity for a unary stage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} [W.Laws]
  {P : Pool W.Live} {d : Model k P} {M : Type} {B : Stage (fun _ : M => d)}
  {s : Scores A d.R} [s.Play d] {pose : G.Z → M} {F : W.Frame d}

theorem Unary.pure (u : B.Unary s pose) (hF : F.Good s) :
    F.Pure B (pose 1) (fun _ _ => W.score.Strict) where
  rat h := h.rat
  strict h := h
  seq hf hg := hf.seq hg
  inj hx hy he := by
    funext a
    obtain ⟨z, rfl⟩ := u.pose_bijective.surjective a
    rw [(u.bg_iff.mp hx).2.2 z, (u.bg_iff.mp hy).2.2 z, he]
  image w f := by
    rw [← (hF.pres w).strict_iff]
    constructor
    · rintro ⟨x,hx,e⟩
      rw [← e]
      exact (u.bg_iff.mp hx).1
    · intro hf
      exact ⟨_,u.family_bg hf (hF.mem w f),u.family_one hf.rat⟩
