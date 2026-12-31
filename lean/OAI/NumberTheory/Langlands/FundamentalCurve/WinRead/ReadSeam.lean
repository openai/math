module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
import Mathlib.Tactic.Linarith

/-!
# Prefix identification
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

/-- Identification of a reading with the prefix of another: drop the
end segment of duration a. -/
structure Seam (p q : WinRead S) (a : ℝ) where
  up : ∀ {X}, q.pred X → p.pred X
  sp {X} (x : S.pred X) : up (q.sp x) = p.sp x ⊓ p.mark a X
  mark (X) (t : ℝ) : up (q.mark t X) = p.mark (a + t) X ⊓ p.mark a X
  bot {X} : up (⊥ : q.pred X) = ⊥
  top (X) : up (⊤ : q.pred X) = p.mark a X
  inf {X} (x y : q.pred X) : up (x ⊓ y) = up x ⊓ up y
  sup {X} (x y : q.pred X) : up (x ⊔ y) = up x ⊔ up y
  map {X Y} (f : Mor X Y) (x) : up (q.map f x) = p.map f (up x)
  pre {X Y} (f : Mor X Y) (x) : up (q.pre f x) = p.pre f (up x) ⊓ p.mark a X
  rank {X} (x : q.pred X) : rk (up x) = rk x

/-- Length of a specialization through a mark. -/
def Layered (p : WinRead S) (d : ℝ) : Prop :=
  ∀ (c : ℝ), 0 ≤ c → c ≤ d → ∀ {X} (x : S.pred X),
    rk (p.sp x ⊔ p.mark c X) = c * rk x + (d - c) * S.mass X

/-- A coherent family along one place. -/
structure Lines (p : ℝ → WinRead S) : Prop where
  good (d : ℝ) : (p d).Good d
  seam {a b : ℝ} : 0 ≤ a → a ≤ b → Nonempty (Seam (p b) (p (b-a)) a)

theorem Lines.layered {p : ℝ → WinRead S} (h : Lines p) (d : ℝ) : (p d).Layered d := by
  intro c hc hcd X x
  obtain ⟨s⟩ := h.seam hc hcd
  have hsub := sub_nonneg.mpr hcd
  have e := rk_sup_add_rk_inf ((p d).sp x) ((p d).mark c X)
  rw [← s.sp, s.rank, (h.good _).rk_sp, (h.good _).rk_sp,
    (h.good _).rk_mark, max_eq_left hsub, max_eq_left hc,
    max_eq_left (hc.trans hcd), max_eq_left hsub] at e
  linarith only [e]

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
