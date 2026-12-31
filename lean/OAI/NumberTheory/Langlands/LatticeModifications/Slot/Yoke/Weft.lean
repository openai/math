module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.Rungs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Atlas.SectionTape
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Loom
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Reading a rung
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac
open FundamentalCurve WireSys

namespace Yoke

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {i y : J} {X : B.R.N} {L : T.Lock}
variable (h : Yoke i y)

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws]
variable (A : T.Atlas) [A.Valid] {w : NNReal}
local notation "ker" => Arc.kernel (A.arc y i)

include h

theorem landing_fold (z : T.Z) (x : (L.prod J).pred X) :
    landing L i ((h.fold L z).sp x) = T.residue y i z ((L.prodSub J).incl x) := by
  rw [landing, Emb.comp_app, incl_fold, axis_tie]

variable {ε c : ℝ} {u : (T.prod J).pred (X ⊗ₒ A.tapeWire w)} {x : (L.prod J).pred X}
  (code : A.IsCode y i ((L.prodSub J).incl x) ε c w u)
include code

omit [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
theorem code_mem : ∃ v, landing L i v = u := by
  apply h.mem_landing code.horizontal
  intro g hg
  exact code.passive _ (T.here_ne h.ne.symm _) (L.actAt_incl _ x _ hg)

theorem code_read (d : Dot y x c) (z : T.Z)
    (a b : Profile T.K) (hab : a ≤ b) (step : b - a = d.f) (hb : b.mass ≤ w) :
    gap (strip (ker w (b.right z)) (ker w (a.right z)) u)
      (stitch (ker w (b.right z)) (ker w (a.right z))
        (landing L i ((h.fold L z).sp x))) ≤
          A.tape.mult * d.f.mass * ε := by
  have le := h.kernel_le A ((b.mass_right z).le.trans hb) (Profile.right_mono _ hab)
  rw [landing_fold, strip, grCut_alt ((T.prod J).ten.lcyl_mono _ le), ← step]
  exact code.reads hab hb (by rw [step]; exact d.low) (by rw [step]; exact d.near) z

theorem code_far (d : Dot y x c) (z : T.Z) (hb : d.f.mass ≤ w) :
    gap u (stitch (ker w (d.f.right z)) ⊤ (landing L i ((h.fold L z).sp x))) ≤
      A.tape.mult * d.f.mass * ε := by
  have step : d.f - 0 = d.f := by
    ext t
    rw [Profile.sub_apply, Profile.zero_apply, sub_zero,
      sup_eq_left.mpr (Profile.nonneg_apply ..)]
  have hh := h.code_read A code d z 0 d.f d.f.nonneg step hb
  rw [Profile.right_zero, h.kernel_zero, strip, TensorPP.lcyl_top,
    grCut_hi_top] at hh
  exact (gap_mono_left le_sup_left _).trans hh

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
