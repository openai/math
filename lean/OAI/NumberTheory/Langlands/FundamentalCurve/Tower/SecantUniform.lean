module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ProductSecants
public import OAI.NumberTheory.Langlands.WireSys.Probe.Probe

/-!
# Uniform secant convergence
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections


open WireSys Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.SecantLaws]
  [RankQuotients.{0}] [T.unary.Complete]
  {I J K L : Type} [Finite J] [Finite L]
  {A : K → B.R.N} {X : B.R.N} {s : Set (∀ k, T.unary.pred (A k))}
  {l : Filter I} {z : I → J → T.Z}

theorem Escapes.uniform (h : T.Escapes z l) (t : Probe A X) (j : K → J)
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ s,
      |rk (t.eval T.unary (fun k => T.D.action.act (z i (j k)) (p k))) -
        rk (t.eval (T.prod J) (fun k => T.axis (j k) (p k)))| < ε := by
  apply t.uniform (fun i k => T.D.action.act (z i (j k))) (fun k => T.axis (j k)) _ _ hs hε
  intro U hu V Q
  have h' : T.Escapes z U.f := fun _ _ hne => (h _ _ hne).mono_left hu
  obtain ⟨e, he, -⟩ := h'.secant Q
  exact ⟨e, fun k => he (j k)⟩

theorem EscapesOn.uniform {f : J → L} (h : T.EscapesOn f z l) (t : Probe A X) (j : K → J)
    (hs : TotallyBounded s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∀ p ∈ s,
      |rk (t.eval (T.prod L)
        (fun k => T.axis (f (j k)) (T.D.action.act (z i (j k)) (p k)))) -
        rk (t.eval (T.prod J) (fun k => T.axis (j k) (p k)))| < ε := by
  apply t.uniform (fun i k => (T.axis (f (j k))).comp (T.D.action.act (z i (j k))))
    (fun k => T.axis (j k)) _ _ hs hε
  intro U hu V Q
  have h' : T.EscapesOn f z U.f := fun _ _ e hne => (h _ _ e hne).mono_left hu
  obtain ⟨e, he, -⟩ := h'.secant Q
  exact ⟨e, fun k => he (j k)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
