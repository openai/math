module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberTensor
import OAI.NumberTheory.Langlands.PP.TrackBasic

/-! Cylinder elaboration in PP window syntax. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

variable {C : Ac} [Tensor C] {V : C → Type} {I : Type}

private theorem shift (Y : C) (c : ∀ {X}, V X → V (X ⊗ₒ Y))
    {X : C} (t : PPTrial V I X) :
    ∃ t' : PPTrial V I (X ⊗ₒ Y), ∀ {P : RawPP C} (u : TensorPP P)
      (x : ∀ {Z}, V Z → P.pred Z) (m : ∀ {Z}, I → P.pred Z),
      (∀ {Z} (v : V Z), u.cyl Y (x v) = x (c v)) →
      (∀ (Z) i, u.cyl Y (m (Z := Z) i) = m i) →
      u.cyl Y (t.read x m) = t'.read x m := by
  induction t with
  | var v =>
    cases v with
    | inl v => exact ⟨.var (.inl (c v)), fun _ _ _ h _ => h v⟩
    | inr v => exact ⟨.var (.inr v), fun _ _ _ _ h => h _ v⟩
  | top => exact ⟨.top, fun u _ _ _ _ => u.cyl_top Y⟩
  | bot => exact ⟨.bot, fun u _ _ _ _ => u.cyl_bot Y⟩
  | sup _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    refine ⟨.sup a b, fun u x m h k => ?_⟩
    rw [PPTerm.read_sup, u.cyl_sup, ha u x m h k, hb u x m h k]; rfl
  | inf _ _ ia ib =>
    obtain ⟨a,ha⟩ := ia
    obtain ⟨b,hb⟩ := ib
    refine ⟨.inf a b, fun u x m h k => ?_⟩
    rw [PPTerm.read_inf, u.cyl_inf, ha u x m h k, hb u x m h k]; rfl
  | map f _ ia =>
    obtain ⟨a,ha⟩ := ia
    refine ⟨.map (f ▷ₐ Y) a, fun u x m h k => ?_⟩
    rw [PPTerm.read_map, u.cyl_map, ha u x m h k]; rfl
  | pre f _ ia =>
    obtain ⟨a,ha⟩ := ia
    refine ⟨.pre (f ▷ₐ Y) a, fun u x m h k => ?_⟩
    rw [PPTerm.read_pre, u.cyl_pre, ha u x m h k]; rfl

public theorem trial_cyl [RedSpTensor] (Y : C) (c : ∀ {X}, V X → V (X ⊗ₒ Y))
    {X : C} (t : PPTrial V I X) :
    ∃ t' : PPTrial V I (X ⊗ₒ Y), ∀ {R : Arith} (F : TFun C R.B)
      {v : R.Place} (s : Specialization v) [s.Good] (a b : ℝ)
      (x : ∀ {Z}, V Z → (R.wireOver F).pred Z) (age : I → ℝ),
      (∀ {Z} (i : V Z), (R.wireOver F).ten.cyl Y (x i) = x (c i)) →
      ((v.redTensor a b).pull F).cyl Y (s.trial a b F.toAF t x age) =
        s.trial a b F.toAF t' x age := by
  obtain ⟨t',h⟩ := shift Y c t
  refine ⟨t', ?_⟩
  intro R F v s _ a b x age hx
  refine h ((v.redTensor a b).pull F) (fun i => s.ppSp a b (x i))
    (fun i => v.redMark a b (age i) _) ?_ ?_
  · intro Z i
    rw [← Specialization.ppSp_wire_cyl, hx]
  · intro Z i
    rw [TensorPP.pull_cyl, Place.cyl_redMark, PP.Mark.iso]

end OAI.NumberTheory.Langlands.FundamentalCurve
