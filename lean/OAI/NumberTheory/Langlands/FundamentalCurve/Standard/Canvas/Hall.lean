module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Ramp
public import OAI.NumberTheory.Langlands.FundamentalCurve.StandardUniform
public import OAI.NumberTheory.Langlands.FundamentalCurve.Global.Shift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Via.Strings

/-!
# Harmonic chart criterion on the span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory TimeGroup Shadow Via Forms Global Shape
open scoped InnerProductSpace

variable {k : Type} [Field k] [Points k]

variable (C : Canvas k)

/-- Rings at the charts. -/
abbrev pit (i : Shape) := CommAlgCat.of k (C.stage i).Chart

/-- The physical rooms on all chart stages. -/
structure Hall where
  d (i) : Deco (C.pit i)
  X (i) : Room (d i)
  row {i} : C.Rows i → (X i).Move
  jump {i j} (f : C.Arrow i j) : C.Plan f → (X j).Transfer (X i)

/-- Compatibility of transfer data on all placements. -/
structure Hall.Active {C : Canvas k} (D : C.Hall) : Prop where
  base {i j} (f : C.Arrow i j) (p) : (D.jump f p).f = C.base f p
  now {i} (s : C.Rows i) : D.jump (𝟙 _) (C.now s) = (D.row s).toTransfer
  norm {i j} (f : C.Arrow i j) (p x) :
    ‖(D.jump f p).travel x‖ ^ 2 = scale (C.label f) * ‖x‖ ^ 2
  comp {i j l} {f : C.Arrow i j} {g : C.Arrow j l} {h}
      (e : f ≫ g = h) (p q x) :
    (D.jump h (C.system.composePlan e p q)).travel x =
      (D.jump f p).travel ((D.jump g q).travel x)
  regular {i} (z : Global.Step (C.pit i)) :
    (C.stage i).Crisp z.val → (D.X i).Regular z

variable {C} {D : C.Hall} {i j l : Shape}

namespace Hall

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Effect on columns of points, including the gauge change, in chart rooms. -/
def cross (D : C.Hall) (b : C.Baton) (ρ : C.Role j ι)
    (f : C.Arrow i j) (p : C.Plan f) :
    Col ι (D.X j).P →L[ℂ] Col ι (D.X i).P :=
  (swing (D.X i).act (b.wear ρ f p)).toContinuousLinearMap.comp
    (lines (D.jump f p).travel)

/-- Effect on columns of sections. -/
abbrev showAt (D : C.Hall) (b : C.Baton) (ρ : C.Role j ι)
    (f : C.Arrow i j) (p : C.Plan f) :
    Col ι (D.d j).O →ₗ[ℂ] Col ι (D.d i).O :=
  (mv₂ (stepAct (D.d i)) (b.wear ρ f p).val).comp
    (cols (D.jump f p).good.omap)

namespace Active
variable (a : D.Active) (b : C.Baton)
include a

theorem costume_regular (ρ : C.Role j ι) (f : C.Arrow i j) (p) (m n) :
    (D.X i).Regular ((b.wear ρ f p).val m n) :=
  a.regular _ ((b.costume ρ f p).entry m n)

theorem represents (ρ : C.Role j ι) (f : C.Arrow i j) (p)
    {x : Col ι (D.X j).P} {γ} (h : Represents (D.X j) x γ) :
    Represents (D.X i) (D.cross b ρ f p x) (D.showAt b ρ f p γ) :=
  (h.transfer (D.jump f p)).gauge _ (a.costume_regular b ρ f p)

omit a in
theorem cross_eq (ρ : C.Role j ι) (f : C.Arrow i j) (p x) :
    D.cross b ρ f p x =
      mv₂ (alg (D.X i).act) (b.wear ρ f p).val (cols (D.jump f p).travel.toLinearMap x) :=
  rfl

theorem cross_now (ρ : C.Role i ι) (s : C.Rows i) (x) :
    D.cross b ρ (𝟙 _) (C.now s) x =
      twist D.row (fun r => b.wear ρ (𝟙 _) (C.now r)) s x := by
  rw [cross_eq, a.now]; rfl

theorem cross_comp (ρ : C.Role l ι)
    {f : C.Arrow i j} {g : C.Arrow j l} {h} (e : f ≫ g = h) (p q x) :
    D.cross b ρ h (C.system.composePlan e p q) x =
      D.cross b (reprise ρ g) f p (D.cross b ρ g q x) := by
  have eq :
      cols (D.jump h (C.system.composePlan e p q)).travel.toLinearMap x =
        cols (D.jump f p).travel.toLinearMap (cols (D.jump g q).travel.toLinearMap x) :=
    PiLp.ext fun _ => a.comp ..
  have loc : C.image f p = Global.loc (D.jump f p).f := by rw [a.base]; rfl
  rw [cross_eq, eq, b.wear_comp, Submonoid.coe_mul, mv₂_mul, cross_eq, cross_eq,
    Room.Transfer.travel_act, loc]

omit a in
theorem cross_const (ρ : C.Role j ι)
    {f : C.Arrow i j} {p} {z} (h : b.phases.val f p = ContinuousMap.const _ z) (x) :
    D.cross b ρ f p x =
      mix (ρ z⁻¹).val (lines (D.jump f p).travel x) := by
  rw [cross_eq, b.wear_const ρ h, mv₂_base]
  rfl

theorem cross_bare {S : Cof} (ρ : C.Role (mid S) ι) (s : C.Rows (mid S)) (x) :
    D.cross b ρ (𝟙 _) (C.now s) x = lines (D.row s).travel x := by
  rw [cross_const b ρ (z := 1) rfl, inv_one, map_one, Submonoid.coe_one, mix_one, a.now]

theorem norm_lane {S : Cof} (p : C.Plan (C.lane S)) (x) :
    ‖(D.jump _ p).travel x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), a.norm]
  change Real.exp 0 * _ = _
  rw [Real.exp_zero,one_mul]

theorem norm_cross_lane {S : Cof} (ρ : C.Role (right S) ι) (p : C.Plan (C.lane S)) (x) :
    ‖D.cross b ρ _ p x‖ = ‖x‖ := by
  rw [cross_eq, norm_mv₂]
  change ‖lines (D.jump _ p).travel x‖ = _
  exact norm_lines _ x (fun _ => a.norm_lane p _)

variable {S : Cof} {p : C.Plan (C.lane S)}

theorem row_cross (ρ : C.Role (right S) ι)
    {s r} (h : RowLift p s r) (x) :
    D.cross b ρ _ p
        (twist D.row (fun t => b.wear ρ (𝟙 _) (C.now t)) s x) =
      lines (D.row r).travel (D.cross b ρ _ p x) := by
  have t := a.cross_comp b ρ (Category.comp_id (C.lane S)) p (C.now s) x
  have e : reprise ρ (𝟙 _) = ρ :=
    ContinuousMonoidHom.ext fun y => congrArg ρ (C.band.id (index C.K (right S)) y)
  rw [e, a.cross_now, ← h.square, a.cross_comp, a.cross_bare] at t
  exact t.symm

set_option backward.isDefEq.respectTransparency.types false in
theorem deck_cross (ρ : C.Role (right S) ι) {u r} (h : DeckLift p u r) (x) :
    lines (D.jump _ r).travel (D.cross b ρ _ p x) =
      mix (ρ (C.proj S u)).val (D.cross b ρ _ p x) := by
  obtain ⟨e,t⟩ := h.square
  have j := a.cross_comp b ρ e r p x
  rw [t, cross_const b (reprise ρ _) (z := Chop.of u) rfl, map_inv] at j
  conv_rhs => rhs; rw [j]
  change _ = mix (ρ (C.proj S u)).val (mix (ρ (C.proj S u))⁻¹.val _)
  rw [← mix_mul, ← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one, mix_one]

end Active
end Hall
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
