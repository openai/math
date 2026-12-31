module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Grid
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadChamber
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Local
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermDepth
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.ChamberTrace

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnWindow

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands
open Filter ArithmeticIntersections Arith
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {R : Arith} {P : PrimePlaces R} (γ : ReturnGerm P)

private theorem mark (A : R.B) (b s t c : ℝ) (hs : 0 < s)
    (hc : max c 0 = max t 0 * s) :
    (Probe.mark c).window γ b = γ.cutOf fun j =>
      (P.place j.2.1).redMark (depthLo j.2.1 b) 0 (deltaPrime j.2.1 * s * t) A := by
  erw [Probe.window]
  congr 1
  funext j
  have hd := deltaPrime_positive j.2.1
  have mt : max (deltaPrime j.2.1 * s * t) 0 = deltaPrime j.2.1 * s * max t 0 := by
    rw [mul_max_of_nonneg _ _ (mul_pos hd hs).le, mul_zero]
  have dep : depthLo j.2.1 (min b (max c 0)) =
      max (depthLo j.2.1 b) (0 - max (deltaPrime j.2.1 * s * t) 0) := by
    have neg_min (x y : ℝ) : - min x y = max (-x) (-y) := by grind
    rw [depthLo,hc,min_mul_of_nonneg _ _ hd.le, neg_min, zero_sub, mt, depthLo]
    ring_nf
  rw [Place.Eval.redMark_eq_ker, ← dep]

variable [RankQuotients.{0}]

private noncomputable abbrev red (b : ℝ) (j : PIndex P) := (P.place j.2.1).redPP (depthLo j.2.1 b) 0
private noncomputable abbrev cb (b : ℝ) (j : PIndex P) := j.2.2.chamber (depthLo j.2.1 b) 0

private def Pair (A : R.B) (b : ℝ) (x : γ.Cut A b) (y : ∀ j : PIndex P, (cb b j).pred A) : Prop :=
  ∃ u : ∀ j : PIndex P, (red b j).pred A, γ.cutOf u = x ∧ ∀ j, j.2.2.Q _ _ (u j) = y j

variable {γ} {A : R.B} {b : ℝ}

private theorem Pair.eval {ι : Type} {x : ι → γ.Cut A b}
    {y : ∀ j : PIndex P, ι → (cb b j).pred A}
    (h : ∀ i, Pair γ A b (x i) (fun j => y j i)) (t : LatExpr ι) :
    Pair γ A b (t.eval x) (fun j => t.eval (y j)) := by
  induction t with
  | leaf i => exact h i
  | sup _ _ l r =>
    obtain ⟨u,r₁,q₁⟩ := l
    obtain ⟨v,r₂,q₂⟩ := r
    exact ⟨_, (γ.cutOf_sup u v).trans (congrArg₂ (·⊔·) r₁ r₂), fun j =>
      ((j.2.2.Q ..).app_sup ..).trans (congrArg₂ (·⊔·) (q₁ _) (q₂ _))⟩
  | inf _ _ l r =>
    obtain ⟨u,r₁,q₁⟩ := l
    obtain ⟨v,r₂,q₂⟩ := r
    exact ⟨_, (γ.cutOf_inf u v).trans (congrArg₂ (·⊓·) r₁ r₂), fun j =>
      ((j.2.2.Q ..).app_inf ..).trans (congrArg₂ (·⊓·) (q₁ _) (q₂ _))⟩

variable [GermRankAPI]

private theorem Pair.tendsto {x : γ.Cut A b} {y}
    (h : Pair γ A b x y) :
    Tendsto (fun j => rk (y j) / deltaPrime j.2.1) γ.filter (𝓝 (rk x)) := by
  obtain ⟨u, rfl, q⟩ := h
  refine ((γ.depthValid A b).tendsto_rk u).congr fun j => ?_
  rw [← q]
  exact congrArg (· / _) ((j.2.2.Q ..).len_app _).symm

private theorem Pair.tendsto_void {x : γ.Cut A b} {y}
    (h : Pair γ A b x y) (s : ℝ) :
    Tendsto (fun j => gap ⊤ (y j) / (deltaPrime j.2.1 * s))
      γ.filter (𝓝 (gap ⊤ x / s)) := by
  have ht : Pair γ A b ⊤ (fun _ => ⊤) :=
    ⟨fun _ => ⊤, γ.cutOf_top, fun j => (j.2.2.Q ..).app_top⟩
  simp only [gap, top_inf_eq]
  refine ((ht.tendsto.sub h.tendsto).div_const s).congr fun j => ?_
  rw [← sub_div]
  ring

theorem tendsto_colen (γ : ReturnGerm P) {α β : Type} {X : C} {F : TFun C R.B}
    (e : S.Emb (R.wireOver F)) (d : ℝ) {s : ℝ} (hs : 0 < s)
    (h : α → S.pred X) (v : ℝ → β → S.pred X)
    (t : LatExpr (Grid α β)) (p : Grid α β → Probe (F.bundle X))
    (row : ∀ a, p (.row a) = .cut fun _ => e (h a))
    (col : ∀ a, p (.col a) = .cut fun n => e (v n a))
    (mrk : ∀ a, ∃ c, p (.mark a) = .mark c ∧ max c 0 = max a 0 * s) :
    Tendsto (fun j : PIndex P =>
      (WinRead.chamber j.2.2 (P.spec j.2.1) e (deltaPrime j.2.1 * s * d)).voids
        (deltaPrime j.2.1 * s) t h (v j.1))
      γ.filter (𝓝 (colen γ (d*s) t p / s)) := by
  let r (j : PIndex P) := WinRead.chamber j.2.2 (P.spec j.2.1) e (d*s*deltaPrime j.2.1)
  have hp (a) : Pair γ (F X) (d*s)
      ((p a).window γ (d*s)) (fun j => (r j).cell (deltaPrime j.2.1 * s) h (v j.1) a) := by
    cases a with
    | row a => rw [row]; exact ⟨_, rfl, fun _ => rfl⟩
    | col a => rw [col]; exact ⟨_, rfl, fun _ => rfl⟩
    | mark a =>
      obtain ⟨c,he,hc⟩ := mrk a
      rw [he]
      exact ⟨_, (mark γ (F X) _ _ _ _ hs hc).symm, fun _ => rfl⟩
  refine ((Pair.eval hp t).tendsto_void s).congr fun j => ?_
  rw [show deltaPrime j.2.1 * s * d = d*s*deltaPrime j.2.1 by ring]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
