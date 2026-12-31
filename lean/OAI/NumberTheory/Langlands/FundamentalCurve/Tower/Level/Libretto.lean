module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Lip.Blast
public import OAI.NumberTheory.Langlands.ED.Scalar.Stature
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Trail
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook

/-!
# Bare staging
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {L : T.Level}
open ED
variable [SecondCountableTopology T.K] [Division]
variable {d : Type} [Fintype d]

@[expose] public section

structure Libretto (L : T.Level) (d : Type) [Fintype d] where
  wire : Diagram d B.R.N
  cap : Diagram d L.H.B
  slot : Diagram d L.H.B
  u (W) : Mor ((L.horiz false).F (wire W)) (cap W)
  v (W) : Mor ((L.horiz false).F (wire W)) (slot W)

namespace Libretto

variable (s : L.Libretto d)

abbrev tape := s.wire.post (L.horiz false).F.toAF

abbrev anchor (W) : L.Funnel (s.wire W) := ⟨_,s.u W⟩
abbrev actor (W) : L.Funnel (s.wire W) := ⟨_,s.v W⟩
abbrev mass := brank (s.slot 0)

structure Reads (D : Set (Width d)) : Prop where
  slot : L.hScalar.Horizontal s.slot
  tape : L.hScalar.Family D s.tape
  cap : L.hScalar.Family D s.cap
  epi (W) : W ∈ D → (s.anchor W).Epic
  u : s.tape.Natural s.cap D s.u
  v : s.tape.Natural s.slot D s.v

structure Runs (D : Set (Width d)) (S : Set L.Z) (F U : Pattern L.Z) (c : L.Z → ℝ)
    (p e : L.CompactPt → ℝ) (δ : ℝ) : Prop extends s.Reads D where
  zero : 0 ∈ D
  move : ∃ X : L.Spool, L.Move X.h (s.slot 0) p e δ
  sandwich : ∃ Ω,
    (∃ W ∈ D, Width.Positive W ∧ (s.anchor W).High (s.actor W) F U Ω S c) ∧
    ∀ r, r < s.mass → ∃ W ∈ D, Width.Positive (-W) ∧ (s.anchor W).Low (s.actor W) U Ω r

variable {e : Type} [Fintype e]

abbrev pose (z : L.Z) := s.slot.post (L.D.translate false z).bundleAF

def Budget (D : Set (Width d)) (G : Diagram e L.H.B) (W : Width (d ⊕ e))
    (S : Set L.Z) (c : L.Z → ℝ) (δ : ℝ) : Prop :=
  ∃ b d g, L.hScalar.Stature D s.cap G W b d ∧
    L.hScalar.Stature D s.tape G W (s.mass + b) g ∧
    ∀ z, z ∉ S → ∃ a h, L.hScalar.Stature Set.univ (s.pose z) G W a h ∧
      h + d - g - c z ≤ (δ * (z.scale+1)) * s.mass

end Libretto
end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
