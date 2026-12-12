module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FRun
import OAI.NumberTheory.Transcendence.Shared.TateJet

/-!
# Moving the center

Apply uniqueness of the formal matrix differential system after
translation of any run.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open PowerSeries

attribute [local instance] radiusPos

variable {k : Type} [Field k] {l : Line k} {a b : Point k l.R}
  {p : ℕ} [Fact p.Prime] {v : k →+* ℂ_[p]}
  {D I α : Type} {ω : α → Ω[l.R⁄k]}
  {ε : ℝ}

section
variable {K : Type} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {R : ℝ} [Fact (0 < R)] {δ : K}

/-- Translate and forget. -/
def pivot (hd : ‖δ‖ ≤ R) : Tate K R →ₐ[K] PowerSeries K :=
  Tate.forget.comp (Tate.translate hd)

lemma pivot_match [CharZero k] {Y : Cover l} {v : k →+* K} {x y : K}
    (hd : ‖δ‖ ≤ R) (he : δ = y-x) {p : Y.Fiber v x} {q : Y.Fiber v y}
    (match_ : Y.DiskMatch p q) {f : Tate K R} {u : Y}
    (hf : Tate.forget f = Y.taylor p.val u) :
    pivot hd f = Y.taylor q.val u := by
  subst δ
  ext n
  refine (TateJet.hasSum_translate hd f n).unique ?_
  rw [hf]
  exact match_.coeff_shift u n

lemma pivot_eqn [Fintype I] (hd : ‖δ‖ ≤ R)
    (Y U : Matrix I I (Tate K R))
    (h : (Y.map Tate.forget).map (PowerSeries.derivative (R := K)) = U.map Tate.forget * Y.map Tate.forget) :
    (Y.map (pivot hd)).map (PowerSeries.derivative (R := K)) = U.map (pivot hd) * Y.map (pivot hd) := by
  have e : Y.map Tate.derivation = U * Y := by
    apply Matrix.map_injective Tate.forget_injective
    beta_reduce
    rw [Matrix.map_mul, ← h]
    exact Matrix.ext fun _ _ => Tate.forget_derivation _
  rw [← Matrix.map_mul, ← e]
  ext i j : 1
  simp [pivot, ← Tate.derivation_translate]

end

variable [Fintype α] {M : α → Matrix I I k}

lemma pivot_form [CharZero k] [Cover.DiskKit]
    (disk : Disk ω a b v) (hε : 0 < ε) (hd : ‖v (a l.t - b l.t)‖ ≤ exp (-ε)) :
    ∃ U : Matrix I I (Tate ℂ_[p] (exp (-ε))),
      U.map Tate.forget = Stops.form (A := Cover.unit l) ω M (b.extend v) ∧
      U.map (pivot hd) = Stops.form (A := Cover.unit l) ω M (a.extend v) := by
  choose f hf _ using fun i =>
    tate_uniform (s := series b v (ω i)) (b := 0) hε (by simpa using disk.forms_b i)
  let U := ∑ i, f i • (M i).map ((algebraMap ℂ_[p] (Tate ℂ_[p] (exp (-ε)))).comp v)
  have aux (g : Tate ℂ_[p] (exp (-ε)) →ₐ[ℂ_[p]] PowerSeries ℂ_[p])
      (c : Point k l.R) (hg : ∀ i, g (f i) = series c v (ω i)) :
      U.map g = Stops.form (A := Cover.unit l) ω M (c.extend v) := by
    ext i j : 1
    simp [U, Stops.form, Matrix.sum_apply, hg, series]
  exact ⟨U, aux _ _ hf, aux _ _ (fun i =>
    pivot_match hd (_root_.map_sub ..) disk.matched.symm (hf i))⟩

variable [Fintype I] [DecidableEq I] {r : ℕ} {d : Stops M r}
  {G : Coord I I (Tate ℂ_[p] (exp (-ε)))}
  [CharZero k] [Cover.DiskKit]

lemma Run.moved (h : Run d ω b v G) (disk : Disk ω a b v) (hε : 0 < ε)
    (hd : ‖v (a l.t - b l.t)‖ ≤ exp (-ε))
    {T : Coord I I ℂ_[p]} (hT : Carries ω M a b v T.mat) :
    d.center ω a v = (G.map (pivot hd)).comp (T.symm.map C) := by
  have te : T = G.map (Tate.eval hd) := Coord.ext (Carries.unique d hT (h.carries hd))
  obtain ⟨U,hb,ha⟩ := pivot_form (M := M) disk hε hd
  have eqn := pivot_eqn hd G.mat U (by rw [h.mat, hb]; exact d.solution.deriv)
  rw [ha] at eqn
  have constant : (G.mat.map (pivot hd)).map constantCoeff = T.mat := by
    rw [te]
    exact Matrix.ext fun _ _ => Tate.constantCoeff_translate hd _
  apply Coord.ext
  change _ = G.mat.map _ * T.inv.map C
  rw [d.factor (A := Cover.unit l) ω (a.extend v) eqn, constant, Matrix.mul_assoc,
    ← Matrix.map_mul, T.mat_inv]
  simp; rfl

end OAI.NumberTheory.Transcendence.Exponential.RR.F
