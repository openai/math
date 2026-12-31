module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Glow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagGerm
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Axis
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic

/-!
# Diagonal limits through dawn coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  (s : Reed A) {X : B.R.N}

open Filter _root_.Topology TimeGroup

structure Orb (T : Tower B) where
  γ : ReturnGerm B.P
  θ : PIndex B.P → T.Z
  θ_lim : Tendsto θ γ.filter (𝓝 (γ.theta T.sample))

variable (o : Orb T) (z : T.Z) (d : ℝ)

abbrev Orb.α (i : PIndex B.P) := (tauBack i.1 : T.Z)⁻¹ * o.θ i

abbrev wall (b : Bool) := if b then s.x else s.y

abbrev sojourn (b : Bool) (x : T.unary.pred X) := T.axis (s.wall b) x

abbrev travel (i : PIndex B.P) (b : Bool) (x : T.unary.pred X) :=
  T.D.action.act (drift b z (o.α i)) x

abbrev dim (i : PIndex B.P) := deltaPrime i.2.1 * scale z

variable [HaveUnaryGerm]

abbrev stageRead (i : PIndex B.P) := T.unaryPrimeRead i.2 (dim z i * d)

variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]

theorem tendsto_travel
    (t : PPTrial (fun Y => Bool × T.unary.pred Y) Empty X) :
    Tendsto (fun i =>
        (stageRead z d i).val t (fun k => travel o z i k.1 k.2)
          (fun _ => dim z i * 0) / dim z i)
      o.γ.filter (𝓝 ((s.diag z d).val t (fun k => s.sojourn k.1 k.2) (fun _ => 0))) := by
  have hc {Y} (x : T.unary.pred Y) : (T.const s.y).mem (s.sojourn true x) :=
    (mem_const T s.ne).mpr ⟨x,rfl⟩
  refine T.unaryGermLaw s.ne o.γ o.θ o.θ_lim z d t
    (fun k => s.sojourn k.1 k.2) (fun i {_} k => travel o z i k.1 k.2)
    (fun _ => 0) ?_ ?_
  · rintro Y (⟨_|_,x⟩)
    · exact Or.inr ⟨x,rfl⟩
    · exact Or.inl (hc x)
  · rintro i Y (⟨_|_,x⟩)
    · have e : drift false z (o.α i) = z * (o.θ i)⁻¹ * tauBack i.1 := by
        simp [drift,Orb.α,← mul_assoc]
      change T.axis s.x (T.D.action.act (drift false z (o.α i)) x) = _
      rw [e]
      exact (s.diagLaws.residue_axis _ x).symm
    · rw [(s.diagLaws.tangent _).fixed (hc x)]
      simp [travel,drift,sojourn,wall]

variable (b : Bool) (x y : T.unary.pred X)

theorem glint_of_travel {c : ℝ}
    (h : ∀ᶠ i in o.γ.filter, gap ⊤
      ((stageRead z d i).sp (travel o z i b x) ⊔
        (stageRead z d i).sp (travel o z i (!b) y)) = dim z i * c) :
    gap ⊤ ((s.diag z d).sp (s.sojourn b x) ⊔
      (s.diag z d).sp (s.sojourn (!b) y)) = c := by
  have l := (s.tendsto_travel (X := X) o z d .top).sub (s.tendsto_travel (X := X) o z d
    (.sup (.cut (b,x)) (.cut (!b,y))))
  simp only [WinRead.val, WinRead.trial, PPTerm.read_top, PPTerm.read_sup,
    PPTerm.read_cut, ← sub_div] at l
  simp only [gap, top_inf_eq] at h ⊢
  apply tendsto_nhds_unique l
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i e
  rw [e, mul_div_cancel_left₀ _ (factor_pos i.2.1 z).ne']

theorem le_of_travel
    (h : ∀ᶠ i in o.γ.filter,
      (stageRead z d i).sp (travel o z i b x) ≤
        (stageRead z d i).sp (travel o z i (!b) y)) :
    (s.diag z d).sp (s.sojourn b x) ≤ (s.diag z d).sp (s.sojourn (!b) y) := by
  have l := (s.tendsto_travel (X := X) o z d
    (.sup (.cut (b,x)) (.cut (!b,y)))).sub (s.tendsto_travel (X := X) o z d (.cut (!b,y)))
  simp only [WinRead.val, WinRead.trial, PPTerm.read_sup, PPTerm.read_cut] at l
  rw [← gap_eq_zero, gap_eq]
  apply tendsto_nhds_unique l
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i e
  rw [sup_eq_right.mpr e, sub_self]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
