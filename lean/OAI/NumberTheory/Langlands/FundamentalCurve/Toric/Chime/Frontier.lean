module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Chime.ChimeOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Admit.AdmitBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Support.SupportOps
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Lower.SupportStart
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSMetric

/-!
# Peak selection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {N P : ℕ}
variable {rep : ι → Fin N → Fin N}

namespace Chime

open Optimization.Langlands
open Link BS
variable (base x y : Chime R rel N)

/-- Every support at rate v on words in `base` is near-admissible
on the word sizes of interest. -/
def Frontier (p : Bank R rel) (P : ℕ) (rep : ι → Fin N → Fin N) (v δ : ℝ) :=
  ∀ {z : Chime R rel N}, z.Good P rep → Word base z → z.time ≤ Thermal.horizon P →
    ∀ {E : Reg R} {F : BS (E ⊗ᵣ z.a)},
      Support p z.cell F (z.time*v) →
        ∃ (E' : Reg R) (G : BS (E' ⊗ᵣ z.a)), Admit p z.cell G ∧ F.apart G ≤ δ

private def rates (p : Bank R rel) (P : ℕ) (rep : ι → Fin N → Fin N) : Set ℝ :=
  {u | ∃ z : Chime R rel N, z.Good P rep ∧ Word base z ∧ z.time = 1 ∧ Lower p z.cell u}

variable {base} [Fintype ι] (api : AdmitEstimates p)
include api

private lemma upper : ((P:ℝ)/4)^2 ∈ upperBounds (rates base p P rep) := by
  rintro u ⟨z,g,_,t,l⟩
  apply le_of_forall_pos_le_add
  intro ε e
  have b := g.bound
  rw [t, mul_one] at b
  obtain ⟨_,_,a,q⟩ := api.small g.legal (sq_nonneg _) b ε e
  exact (l a).trans q

variable {x}

private lemma reach (g : x.Good P rep) (e : Word base x)
    (ε : ℝ) (h : 0 < ε) :
    ∃ (E : Reg R) (F : BS (E ⊗ᵣ x.a)), Admit p x.cell F ∧
      F.sq ≤ x.time * sSup (rates base p P rep) + ε := by
  rcases x.time_nonneg.eq_or_lt with t|t
  · have b := g.bound
    rw [← t, mul_zero] at b
    rw [← t, zero_mul]
    exact api.small g.legal le_rfl b ε h
  by_contra! k
  let r := (√x.time)⁻¹
  have pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr t)
  have q : r^2 = x.time⁻¹ := by unfold r; rw [inv_pow, Real.sq_sqrt t.le]
  let m := sSup (rates base p P rep)
  have l : m + ε/x.time ∈ rates base p P rep := by
    refine ⟨x.scale r, g.scale pos.le, e.scale pos.le,
      by rw [time_scale _ pos.le, q, inv_mul_cancel₀ t.ne'], ?_⟩
    intro E F a
    have b := k _ _ (a.unscale pos)
    rw [sq_scale _ (inv_pos.mpr pos).le, inv_pow, q, inv_inv] at b
    change x.time * m + ε < x.time * F.sq at b
    refine (mul_le_mul_iff_right₀ t).mp ?_
    rw [mul_add, mul_div_cancel₀ _ t.ne']
    exact b.le
  have : m + ε/x.time ≤ m := le_csSup ⟨_, upper api⟩ l
  linarith [div_pos h t]

lemma frontier (g : base.Good P rep) (t : base.time = 1)
    {δ : ℝ} (d : 0 < δ) :
    ∃ (v : ℝ) (_ : Frontier base p P rep v δ)
      (z : Chime R rel N) (_ : z.Good P rep) (_ : Word base z)
      (_ : z.time = 1) (E : Reg R) (F : BS (E ⊗ᵣ z.a)),
      Admit p z.cell F ∧ Support p z.cell F v ∧ F.sq ≤ ((P:ℝ)/4)^2 + 1 := by
  let H := Thermal.horizon P
  have hp : 0 ≤ H := by unfold H Thermal.horizon; positivity
  let η := min 1 ((δ^2/4)/(1+H))
  have pos : 0 < η := lt_min zero_lt_one (by positivity)
  let m := sSup (rates base p P rep)
  have w : Frontier base p P rep (m-η) δ := by
    intro z a b h E F s
    obtain ⟨_,G,u,l⟩ := reach api a b (δ^2/4) (by positivity)
    refine ⟨_,G,u, ?_⟩
    have q : z.time * η ≤ δ^2/4 := calc
      _ ≤ (1+H)*η := mul_le_mul_of_nonneg_right (h.trans
        (show H ≤ 1+H by linarith)) pos.le
      _ ≤ δ^2/4 := by rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact min_le_right ..
    change G.sq ≤ z.time * m + _ at l
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) d.le
    linarith [s.bound u]
  have ne : (rates base p P rep).Nonempty :=
    ⟨0,base,g,.letter,t,fun _ _ _ => sq_nn _⟩
  obtain ⟨u, ⟨z,a,b,c,l⟩, r⟩ := exists_lt_of_lt_csSup ne
    (show m-η/3 < m by linarith)
  obtain ⟨_,F,f,n⟩ := reach api a b (η/3) (by positivity)
  rw [c, one_mul] at n
  change F.sq ≤ m + _ at n
  refine ⟨_, w, z,a,b,c,_,F,f,(l.support a.legal f).mono (by linarith),?_⟩
  have o : m ≤ ((P:ℝ)/4)^2 := csSup_le ne (upper api)
  have : η ≤ 1 := min_le_left ..
  linarith

end Chime
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
