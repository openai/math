module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Strike
import OAI.AlgebraicGeometry.Langlands.CFF.Branch.BranchAffine

/-! # The branch of a center -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
    {I : Type} {U : UFrame I} (T : TwoStage F U)

open UFrame Filter
open scoped Ultra
open MulOpposite _root_.Topology

variable {i : Fin d}
open AlgebraicGeometry.Langlands.CFF

namespace Touch

open AlgebraicGeometry.Langlands

variable {c : Alto B i} {δ} (x : Touch ct c δ)

def At (β : Branch F.K R.k c.K.F) : Prop :=
  β.Valid c.L ∧ ∀ a : c.K.Reg c.L, c.K.eval β a = x.locval a

lemma has_branch : ∃ β, x.At β := by
  let f := (x.loc ≫ F.osc.intoPool).hom
  obtain ⟨β,h,e⟩ := Branch.exists_evalAffine ⟨fun _ => F.norm_constant,F.approx⟩ c.ne
    (f.comp (c.K.inclReg _))
  have k : c.K.evalReg β h = f := by
    refine c.K.homReg_ext R.p fun y => ?_
    rw [c.K.evalReg_apply]
    change c.K.eval β (c.K.incl y) = _
    rw [c.K.eval_incl,← β.evalAffine_apply h,e]
    rfl
  refine ⟨β,h,fun a => ?_⟩
  rw [← c.K.evalReg_apply β h,k]; rfl

variable {x} {β : Branch F.K R.k c.K.F}

lemma At.eval (h : x.At β) (a : affine (c.L : Set c.K.Places)) :
    β.eval a.val = x.locval (c.K.inclReg _ a) :=
  (c.K.eval_incl ..).symm.trans (h.2 (c.K.inclReg _ a))

lemma At.eval_mul (h : x.At β) (a : affine (c.L : Set c.K.Places)) :
    β.eval (β.w.param.val * a.val) = β.ρ β.w.param * β.eval a.val := by
  by_cases m : β.w ∈ (c.L : Set c.K.Places)
  · rw [←β.eval_coe, ←β.evalField_apply (h.1 m),map_mul,
      β.evalField_apply,β.evalField_apply]
  let b : β.w.ring := ⟨a,affine_le m a.property⟩
  change β.eval (β.w.param * b : β.w.ring) = _ * β.eval b
  rw [β.eval_coe,β.eval_coe,map_mul]


lemma Crown.leg {L : Filter (Touch ct c δ)} (cr : Crown L)
    (w : c.K.Places) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in L, ∀ β : Branch F.K R.k c.K.F, x.At β → β.w = w →
      0 < β.paramNorm ∧ β.length < r := by
  let A := affine (c.L : Set c.K.Places)
  have := fraction_affine (S := (c.L : Set c.K.Places)) c.ne
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (nonZeroDivisors A) w.param.val
  change _ * b.val.val = a.val at e
  have ne : (c.K.inclReg _ a) ≠ 0 := by
    apply ne_of_apply_ne Subtype.val
    change c.K.incl a.val ≠ 0
    rw [←e,map_ne_zero_iff _ c.K.incl_injective]
    exact mul_ne_zero w.coe_param_ne_zero (fun z =>
      nonZeroDivisors.ne_zero b.property (Subtype.ext z))
  filter_upwards [(cr.full _ ne).eventually
    (lt_mem_nhds (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)))]
    with x h β hx eq
  subst w
  change Real.exp (-r) < ‖x.locval _‖ at h
  rw [←hx.eval,←e,hx.eval_mul,hx.eval,norm_mul] at h
  have g : Real.exp (-r) < β.paramNorm :=
    h.trans_le (mul_le_of_le_one_right (norm_nonneg _) (x.loc _).2)
  have p := (Real.exp_pos _).trans g
  exact ⟨p,neg_lt.mp ((Real.lt_log_iff_exp_lt p).mpr g)⟩

lemma Crown.strike [Frames R.k F.K]
    (v : Atrium H) {L : Filter (Touch ct c δ)} (cr : Crown L)
    {V : Finset c.K.Places} (s : c.L ⊆ V)
    {b} (hb : Strict F.K V b) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ x in L, ∃ (J : Fount F) (Γ : Frame F.K V J.A),
      Strike x J Γ ∧ Γ.Full b ∧ Berk.pt J.z ∈ Γ.inside b ∧
        ∀ w ∈ V, Γ.leg w (Berk.pt J.z) < ε := by
  obtain ⟨A,Γ,f⟩ := Frames.exists_full (c.ne.mono s) hb
  filter_upwards [cr.eventually_head v,(eventually_all_finset V).mpr
    (fun w hw => cr.leg w (lt_min pos (hb w hw).1))] with x h g
  obtain ⟨β,t⟩ := x.has_branch
  have k (hw) := g β.w hw β t rfl
  have e (hw) := lt_min_iff.mp (k hw).2
  obtain ⟨z,rfl⟩ := f.lift β ⟨fun p => (k p).1,fun p => (e p).2.le⟩
  refine ⟨⟨A,f.curve,z⟩,Γ,⟨s,?_,h⟩,f,
    (Γ.pt_mem_inside hb z).mpr (fun p => (e p).2),?_⟩
  · have := f.curve.1
    ext a
    exact (F.eval_evalReg _ Γ s z a).trans (t.2 a)
  intro w p
  change Γ.leg w (Berk.pt z) < ε
  rw [Γ.leg_pt p]
  split
  · subst w; exact (e p).1
  · exact pos

end Touch
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
