module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Beads
import OAI.NumberTheory.Langlands.FundamentalCurve.Arc.ArcLattice
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Rungs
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

abbrev landing (L : T.Lock) (i : J) :=
  (T.axis i).comp L.unarySub.incl

private theorem inj_lcyl_unit : Function.Injective ((T.prod J).ten.lcyl (tUnit B.R.N) (Y := X)) := by
  intro a b e
  have d := (T.prod J).dist_lcyl (tUnit B.R.N) a b
  rw [mass_unit,one_mul,e,dist_self] at d
  exact dist_eq_zero.mp d.symm

include h

theorem mem_landing [T.ProductLaws] {x : (T.prod J).pred X}
    (hor : (T.const y).mem x)
    (passive : ∀ g ∈ L.H, T.actAt i (1,g) x = x) :
    ∃ b, landing L i b = x := by
  obtain ⟨b,rfl⟩ := h.at_i T hor
  have mem : L.unarySub.mem b := by
    rw [L.mem_unarySub]
    intro g hg
    apply (T.axis i).injective
    rw [← T.actAt_axis]
    exact passive g hg
  exact ⟨⟨b,mem⟩,rfl⟩

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  (A : T.Atlas) [A.Valid] {w : NNReal}

local notation "arc" => A.arc y i
local notation "kernel" => Arc.kernel (A.arc y i)
local notation "unit" => tUnit B.R.N

theorem kernel_mem [T.ProductLaws] {f : Profile T.K} (hf : f.mass ≤ w)
    (fix : FixedDate L f) : ∃ b, landing L i b = kernel w f := by
  have l := A.diagArcLaws h.ne
  have eg : (arc).wCut w f (⊥ : (T.prod J).pred unit) =
      (T.prod J).ten.lcyl unit (kernel w f) := (l.ready hf).wCut_bot
  apply h.mem_landing
  · rw [T.mem_const]
    intro z
    apply inj_lcyl_unit
    rw [← Emb.app_lcyl, ← eg]
    exact T.mem_const.mp (l.const hf _) _
  intro g hg
  apply inj_lcyl_unit
  rw [← Emb.app_lcyl, ← eg, T.actAt_eq,
    l.act (T.here_ne h.ne.symm _) hf, T.here_self, fix _ hg,
    RawPP.Hom.app_bot]

theorem kernel_union {f g : Profile T.K} (hfg : (f ⊔ g).mass ≤ w) :
    kernel w (f ⊔ g : Profile T.K) = kernel w f ⊓ kernel w g := by
  apply inj_lcyl_unit
  rw [TensorPP.lcyl_inf]
  exact ((A.diagArcLaws h.ne).shows hfg).den_sup
    ⟨f.nonneg, f.measurable, le_sup_left⟩ ⟨g.nonneg, g.measurable, le_sup_right⟩ _

theorem kernel_zero :
    kernel w (0 : Profile T.K) = ⊤ := by
  have hf : (0 : Profile T.K).mass ≤ w := by simp
  exact ((A.diagArcLaws h.ne).ready hf).kernel_zero

theorem kernel_full {f : Profile T.K} (hf : f.mass = w) : kernel w f = ⊥ :=
  ((A.diagArcLaws h.ne).ready hf.le).kernel_bot hf

theorem kernel_le {f g : Profile T.K} (hg : g.mass ≤ w) (le : f ≤ g) :
    kernel w g ≤ kernel w f :=
  ((A.diagArcLaws h.ne).ready hg).kernel_le ⟨f.nonneg,f.measurable,le⟩

theorem kernel_rk {f : Profile T.K} (hf : f.mass ≤ w) :
    rk (kernel w f) = A.tape.mult * (w - f.mass) := by
  rw [← (A.diagArcLaws h.ne).mult]
  exact ((A.diagArcLaws h.ne).ready hf).rk_kernel

open Finset

theorem kernel_fin_union (s : Finset ℕ) (f : ℕ → Profile T.K) (hf : (s.sup f).mass ≤ w) :
    kernel w (s.sup f).toFun = s.inf fun j => kernel w (f j) := by
  induction s using Finset.induction_on with
  | empty => rw [sup_empty, inf_empty]; exact h.kernel_zero A
  | insert j s _ ih =>
    rw [sup_insert] at hf ⊢
    rw [h.kernel_union A hf, inf_insert,
      ih ((Profile.mass_le_mass le_sup_right).trans hf)]

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
