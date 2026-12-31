module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Trim

/-!
# Background binary fields in relative-pose notation
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k}
variable {D : W.Denoms} {X Y Z T : W.C} {U F : Pattern G.Z} {f : G.Z → Mor X Y}


@[expose] public section

/-- Normalized field: first leg pose varies, second fixed at 1. -/
def Sends (D : W.Denoms) (f : G.Z → Mor X Y) : Prop :=
  ∃ a, D.Admits a ∧ ∀ x, a x 1 = f x

/-- Extend by covariance. -/
def extPose (f : G.Z → Mor X Y) (x y) :=
  W.score.tr y (f (x/y))

variable [W.Laws] [D.Laws] [G.LambdaRules] [A.Top] [W.AmpPack]

theorem Admits.ext {g} (h : D.Admits g) (e : ∀ x, g x 1 = f x) :
    extPose f = g := by
  funext x y
  rw [extPose, ← e, ← (Binary.selected h).eligible.equivariant, div_mul_cancel, one_mul]

namespace Sends

theorem admits (h : D.Sends f) : D.Admits (extPose f) := by
  obtain ⟨_,q,e⟩ := h
  rw [q.ext e]; exact q

theorem ext_one (h : D.Sends f) (x) : extPose f x 1 = f x := by
  obtain ⟨_,q,e⟩ := h
  rw [q.ext e,e]

theorem strict (h : D.Sends f) (x) : W.score.Strict (f x) := by
  rw [← h.ext_one]; exact h.admits.strict ..

omit [W.AmpPack]



theorem seq (h : D.Sends f) {g : G.Z → Mor Y Z} (k : D.Sends g) :
    D.Sends (fun x => f x ≫ₐ g x) :=
  let ⟨_,a,e⟩ := h
  let ⟨_,b,r⟩ := k
  ⟨_, a.seq b, fun _ => by rw [e,r]⟩

theorem wr (h : D.Sends f) (Z) :
    D.Sends (fun x => f x ▷ₐ Z) :=
  let ⟨_,a,e⟩ := h
  ⟨_,a.wr Z,fun _ => by rw [e]⟩

theorem wl (h : D.Sends f) (Z) :
    D.Sends (fun x => Z ◁ₐ f x) :=
  let ⟨_,a,e⟩ := h
  ⟨_,a.wl Z,fun _ => by rw [e]⟩

theorem add (h : D.Sends f) {g} (k : D.Sends g) :
    D.Sends (f + g) :=
  let ⟨p,a,e⟩ := h
  let ⟨q,b,r⟩ := k
  ⟨p+q, Background.add a b, fun x => congrArg₂ _ (e x) (r x)⟩

omit [D.Laws] [G.LambdaRules] [A.Top]

open Context

theorem vertical {i : Mor X Y} (hi : W.score.Strict i) :
    D.Sends (fun x => W.score.tr x i) :=
  ⟨fun x _ => W.score.tr x i,
    (Background.unary (coord _ 0) hi).congr (fun _ => by rw [eval_coord]), fun _ => rfl⟩

theorem horizontal {i : Mor X Y} (hi : W.score.Strict i) :
    D.Sends (fun _ => i) :=
  ⟨fun _ y => W.score.tr y i,

    (Background.unary (coord _ 1) hi).congr (fun _ => by rw [eval_coord]),
      fun _ => W.score.tr_one hi.rat⟩

end Sends

theorem Sends.inverse (h : D.Sends f)
    {g} (a : ∀ x, f x ≫ₐ g x = aid _) (b : ∀ x, g x ≫ₐ f x = aid _) (s : ∀ x, W.score.Strict (g x)) :
    D.Sends g := by
  refine ⟨extPose g, ?_, fun x => by rw [extPose, div_one, W.score.tr_one (s _).rat]⟩
  refine Background.inverse h.admits (fun p => ?_) (fun p => ?_) (fun p => ?_)
  · simp only [extPose]
    rw [← W.seq.tr _ (h.strict _).rat (s _).rat,a,W.score.tr_clear _ (W.clear_aid _)]
  · simp only [extPose]
    rw [← W.seq.tr _ (s _).rat (h.strict _).rat,b,W.score.tr_clear _ (W.clear_aid _)]
  · exact (s _).tr _

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
