module

public import OAI.NumberTheory.Langlands.LatticeModifications.DrawShadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.QuotedFundingAPI.QuoteAPI
public import OAI.NumberTheory.Langlands.Probe.Funded.VigilRecover
public import OAI.NumberTheory.Langlands.Probe.ProbeBudget

/-! Uniform budget applied on one tester pencil. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Test

open DG Lab
open Probe

variable {ι : Type} {S : Test ι} {C : DGCat.{0}} [Stable C]

/-- Cost of the marked arrow. -/
def Push.arrowCost (m : S.Push) (V : Price (S.Rep C).triCat) (X : (S.Rep C).Obj) :=
  V.cost ((m.mark C).arrow X)

variable {σ : Type} [Fintype σ] [FundingAPI]
    {n : ℕ} {s : Stencil σ ι}
    {u : σ → ℂ} {x : σ → ℝ} {e K : ℝ}
    {P : Price C.triCat} {V : Price (S.Rep C).triCat}

structure Reads (s : Stencil σ ι) (n : ℕ) (u : σ → ℂ) (x : σ → ℝ)
    (S : Test ι) (p : S.Packet) : Prop where
  rank : S.rank p = 1
  label : ∃ t ∈ queries n u x, S.label p = s.label t

structure Column (s : Stencil σ ι) (n : ℕ) (u : σ → ℂ) (x : σ → ℝ)
    (e K : ℝ) (P : Price C.triCat) (V : Price (S.Rep C).triCat) : Prop where
  charged : 0 ≤ e
  budget : Budget n u x e K
  pencil : ∃ (g : σ → ℕ), (∀ i, g i ≤ n) ∧
    ∃ α : S.Pencil g s, Funded g (gauge g) (α.evals C) P V u

lemma Rich.column [QuotedFundingAPI] (h : S.Rich n)
    (c : P.Complete) (full : s.Full) (dir : ∀ i, S.cone.Pos (qr (s.dir i)))
    (p : u ∈ upper) (q : S.QuotedAt P (s.route u) V)
    (ce : 0 ≤ e) (b : Budget n u x e K) : Column s n u x e K P V := by
  obtain ⟨g,t,⟨α⟩⟩ := h.pencil s dir
  exact ⟨ce,b,g,t,α,QuotedFundingAPI.funded α h full dir c p q⟩

namespace Column

private lemma reads {g : σ → ℕ} (low : ∀ i, g i ≤ n) (α : S.Pencil g s)
    (f : Funded g (gauge g) (α.evals C) P V u) (t)
    (m : t ∈ (gauge g).tests u x 1 1) :
    Reads s n u x S (α.f.obj (bundle g t)) :=
  ⟨α.rank t,t,⟨f.near x zero_lt_one zero_lt_one t m,g,low,m⟩,α.label t⟩

variable (h : Column s n u x e K P V)
    {X : (S.Rep C).Obj}
include h

lemma band (b : ∀ p, Reads s n u x S p →
    P.Ioc (-1/2) (-1/2+1) ((S.atPacket C p).h.obj X)) :
    V.Ioc (-K) K X := by
  obtain ⟨g,low,α,f⟩ := h.pencil
  have m := f.recover_band zero_lt_one zero_lt_one (X := X)
    (fun t i => b _ (reads low α f t i))
  exact ⟨V.high_mono m.1 (h.budget.lower _ low),
    V.low_mono m.2 (h.budget.upper _ low)⟩

lemma mass (b : ∀ p, Reads s n u x S p →
    P.mass ((S.atPacket C p).h.obj X) ≤ e) :
    V.mass X ≤ K := by
  obtain ⟨g,low,α,f⟩ := h.pencil
  exact (f.recover_total zero_lt_one zero_lt_one h.charged
    (fun t i => b _ (reads low α f t i))).trans (h.budget.mass _ low)

lemma cost {δ : ℝ} (d : 0 ≤ δ) (m : S.Push)
    (b : ∀ p, Reads s n u x S p → m.evalCost P X p ≤ 2 * (δ*e)) :
    m.arrowCost V X ≤ K * δ := by
  obtain ⟨g,low,α,f⟩ := h.pencil
  have nn : 0 ≤ 2 * (δ*e) := mul_nonneg (by norm_num) (mul_nonneg d h.charged)
  have k := f.recover_arrow zero_lt_one zero_lt_one
    (fun t => (S.atPacket C _).exact)
    (a := (m.mark C).arrow X) nn
    (fun t i => b _ (reads low α f t i))
  rw [mul_comm δ, ← mul_assoc (2:ℝ), ← mul_assoc _ (2*e)] at k
  exact k.trans (mul_le_mul_of_nonneg_right (h.budget.cost _ low) d)

end Column
end OAI.NumberTheory.Langlands.LatticeModifications.Test
