module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Ray

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

variable {p : Nat.Primes} {S : Scene} {α : Type}

open Pane
variable {K : Type} [Field K] [NumberField K]
  {ν : FinEmb K p} {J : ℤ} {P : WPrism ν J}
variable {ι : Type} [Fintype ι]

lemma Pane.turn (D : P.Pane) {X Y H : Subspace P ι}
    (x : D.floor ι ≤ X) (h : D.floor ι ≤ H) (a : P.R)
    (e : ∀ z, z ∈ Y ↔ a • z ∈ X) :
    D.dual Y ≤ H ↔ ∀ r ∈ D.dual X, a • r ∈ H := by
  constructor
  · intro l r hr
    refine l (fun y hy => ?_)
    rw [smul_dotProduct, ← dotProduct_smul]
    exact hr _ ((e y).mp hy)
  · intro l
    rw [← D.dual_dual h,D.dual_flip]
    refine le_trans ?_ (D.dual_flip.mpr le_rfl : Y ≤ D.dual (D.dual Y))
    intro y hy
    rw [e, ← D.dual_dual x]
    intro r hr
    rw [smul_dotProduct, ← dotProduct_smul]
    exact hy _ (l _ hr)

namespace Ray
variable (R : Ray P S) {h : ℝ}

variable {w : World S p α} {x : α → ι → ℤ}

lemma heard_u (d : ℕ) (r : ι → P.R) :
    P.u^d • r ∈ R.hears h w x ↔
      w.Hit R.label (0-d*P.μ) h (P.tone x r) := by
  rw [R.heard,tone_smul,map_pow,hit_teich (P.teich.power d)
    (by rw [map_pow,norm_pow,P.teich_norm, ← Real.exp_nat_mul,mul_neg])]


variable {t : ℝ} {d : ℕ} {r : ι → P.R}

lemma played_lo (ht : 0 ≤ t) (l : t * R.c.b ≤ d * P.μ) :
    r ∈ R.hears (h-t) w x → P.u^d • r ∈ R.hears h w x := by
  rw [R.heard_u,R.heard, hit_def, hit_def]
  intro hit V c s b k
  exact hit V c s b (fun q m => by
    linarith [k q m, mul_le_mul_of_nonneg_left (s m).2.le ht])

lemma played_hi (ht : 0 ≤ t) (l : d * P.μ ≤ t * R.c.a) :
    P.u^d • r ∈ R.hears h w x → r ∈ R.hears (h-t) w x := by
  rw [R.heard_u,R.heard, hit_def, hit_def]
  intro hit V c s b k
  exact hit V c s b (fun q m => by
    linarith [k q m, mul_le_mul_of_nonneg_left (s m).1.le ht])


end Ray
end OAI.NumberTheory.RankCircuits.WPrism
