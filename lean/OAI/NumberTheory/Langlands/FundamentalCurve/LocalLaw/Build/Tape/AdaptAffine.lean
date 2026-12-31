module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Unbiased
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Curve.AdaptMeans
import Mathlib.Tactic.Ring

/-!
# Affine mean induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}

namespace Tape
variable (T : Tape E B)

private theorem factor (i : Fin B.n) {r : ℕ} (hi : i.val ≤ r) (s) :
    ∃ ψ : (Early B r → ℝ) → ℝ, Continuous ψ ∧
      ∀ z ∈ B.zone, ∀ x, ψ (fun k => T.echo s i.val z k x) = T.price s i x := by
  refine T.derive (fun f => ∃ ψ : (Early B r → ℝ) → ℝ, Continuous ψ ∧
    ∀ z ∈ B.zone, ∀ x, ψ (fun k => T.echo s i.val z k x) = f s x) i ?_ ?_ ?_ ?_
  · exact fun _ _ => ⟨_,continuous_const,fun _ _ _ => rfl⟩
  · rintro _ _ ⟨_,c,f⟩ ⟨_,d,g⟩
    exact ⟨_, c.add d, fun _ hz _ => congrArg₂ _ (f _ hz _) (g _ hz _)⟩
  · rintro a _ ⟨_,c,f⟩
    exact ⟨_, c.const_mul a, fun _ hz _ => congrArg _ (f _ hz _)⟩
  · exact fun k hk _ => ⟨_, continuous_apply ⟨k,lt_of_lt_of_le hk hi⟩,
      fun _ hz _ => congrFun (T.early s hk hz) _⟩

private def error (a b : ℝ) (k : B.K) (s) (n : ℕ)
    (w : (Early B (B.stage k) → ℝ) → ℝ) (z x) :=
  w (fun j => T.echo s n z j x) *
    (T.echo s n z k x - (a * T.paint s n z x (B.src k) + b * T.paint s n z x (B.dst k)))


variable [Finite B.I]

private theorem adapt (ok : E.Ordinary) {a b : ℝ} (k : B.K)
    (h : ∀ z ∈ B.zone, avgTest (z (B.src k)) (z (B.dst k)) (B.f k) =
      a*z (B.src k) + b*z (B.dst k))
    (s) (n : ℕ) (hn : n ≤ (B.stage k).val + 1)
    {w : (Early B (B.stage k) → ℝ) → ℝ} (cw : Continuous w)
    {z} (hz : z ∈ B.zone) :
    B.mean.expect (T.error a b k s n w z) = 0 := by
  induction n generalizing w z with
  | zero =>
    unfold error echo paint
    simpa using T.orthogonal_at ok k hz cw (h _ hz)
  | succ n ih =>
    let i : Fin B.n := ⟨n, lt_of_le_of_lt (Nat.le_of_succ_le_succ hn) (B.stage k).isLt⟩
    let atT (t) := Function.update z i t
    have c : Curve (T.price s i) (B.lo i) (B.hi i)
        (fun t => T.error a b k s i w (atT t)) := by
      obtain ⟨p,e⟩ := T.sweep s i hz
      exact ⟨T.cp s i,T.range s i,
        (cw.comp (continuous_pi fun j => e j.val)).mul ((e k).sub
          ((((continuous_apply _).comp p).const_mul a).add
            (((continuous_apply _).comp p).const_mul b)))⟩
    have eq : T.error a b k s (n+1) w z =
        fun x => T.error a b k s i w (atT (T.price s i x)) x := by
      funext x; simp only [error,atT,T.change,T.flip]; rfl

    rw [eq]
    apply c.expect_zero
    intro φ cφ t ht
    have hzt := update i hz ht
    obtain ⟨ψ,cψ,e⟩ := T.factor i (Nat.le_of_succ_le_succ hn) s
    have z0 := ih (le_of_lt hn) ((cφ.comp cψ).mul cw) hzt
    refine (B.mean.congr ?_).trans z0
    intro x
    rw [← e _ hzt x,error,← mul_assoc]
    rfl


theorem adapted_mean (ok : E.Ordinary) (k : B.K) :
    ∃ a b : ℝ, ∀ s, B.mean.expect (T.reading s k) =
      a*B.mean.expect (T.price s (B.src k)) + b*B.mean.expect (T.price s (B.dst k)) := by
  obtain ⟨a,b,h⟩ := T.forecast k
  refine ⟨a,b, fun s => ?_⟩
  rw [← Mean.expect_const_mul,← Mean.expect_const_mul,← Mean.expect_add,
    ← sub_eq_zero, ← Mean.expect_sub]
  refine (B.mean.congr ?_).trans
    (T.adapt ok k h s _ le_rfl (continuous_const (y := 1)) T.lo)
  intro x
  have early := T.early (k := k) s (Nat.lt_succ_self _) T.lo
  rw [error, early, one_mul, paint, paint,Book.stage,
    ite_eq_left (Nat.lt_succ_of_le (Fin.le_def.mp (le_max_left (B.src k) (B.dst k)))),
    ite_eq_left (Nat.lt_succ_of_le (Fin.le_def.mp (le_max_right (B.src k) (B.dst k))))]

private def affine (f : Side → B.space → ℝ) : Prop :=
  B.mean.expect (f .m) =
    (1-T.t.val)*B.mean.expect (f .l) + T.t.val*B.mean.expect (f .r)

private theorem step (ok : E.Ordinary) (k : B.K)
    (p : ∀ j ≤ B.stage k, T.affine (T.price · j)) :
    T.affine (T.reading · k) := by
  obtain ⟨a,b,h⟩ := T.adapted_mean ok k
  unfold affine
  rw [h,h,h, p _ (le_max_left ..), p _ (le_max_right ..)]
  ring


theorem affine_mean (ok : E.Ordinary) (k : B.K) :
    B.mean.expect (T.reading .m k) =
      (1-T.t.val)*B.mean.expect (T.reading .l k) + T.t.val*B.mean.expect (T.reading .r k) := by
  refine T.step ok k (fun i _ => T.derive T.affine i ?_ ?_ ?_ (fun j _ => T.step ok j))
  · intro a b
    simp [affine, Side.aff, Side.pick]
  · intro f g hf hg
    unfold affine
    have e s : B.mean.expect ((f+g) s) = _ := B.mean.expect_add (f s) (g s)
    rw [e,e,e,hf,hg]
    ring
  · intro t f hf
    unfold affine
    have e s : B.mean.expect ((t • f) s) = _ := B.mean.expect_const_mul t (f s)
    rw [e,e,e,hf]
    ring

end Tape
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
