module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Beat
public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Mix
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Tower
import OAI.NumberTheory.Langlands.RowsFrame
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Gain

/-!
# Program from Frobenius
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField Word RankMotion

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows (AbsGal ℚ) K) (S : Slate E)
variable {m N n : ℕ}
local notation "G" => AbsGal ℚ
local notation "I" => Fin (m ^ 2)
variable {L₀ L : GField} {le : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable {μ T q l : ℝ} (P : Chart le bad (m^2) μ T q l X)
variable {ν α H : ℝ} {a : FinPlace ℚ → ℂ}
variable (lanes : Lanes α a (m^2) ν T q l)


@[expose] public section

/-- Arithmetic inputs. -/
structure Vault (bad : Set (FinPlace ℚ)) (α : ℝ) (a : FinPlace ℚ → ℂ) (H : ℝ) where
  high : |α| + 2 ≤ H
  size : ∀ p, ‖a p‖ ≤ H * exp (α * log p.q)
  x : FinPlace ℚ → 𝓞 E
  local_eq : ∀ p ∉ bad, R.coeff p.aFrob = c.emb (x p)
  factor : ℂ
  nz : factor ≠ 0
  arch : ∀ p ∉ bad, S.emb (x p) = factor * a p
  height : ∀ p ∉ bad, house (x p : E) ≤ exp (H * (1 + log p.q))

def mag (m : ℕ) (H α μ T : ℝ) := H * exp (α*T + |α| * arc m μ)
def shellSize (m : ℕ) (H μ T : ℝ) := exp (H * (1+T+arc m μ))
def bulk (m : ℕ) (α μ T q l U : ℝ) (t : Tempo) :=
  2 * (U / t.steps * (arc m μ * cap α T q l)) + 2

structure Fidelity (m : ℕ) (H α μ T q l U : ℝ) (t : Tempo) : Prop where
  steps : 0 < t.steps
  pos : 0 < U
  size : bulk m α μ T q l U t * shellSize m H μ T ≤ t.size
  read : bulk m α μ T q l U t * mag m H α μ T / U ≤ t.read
  accurate : t.steps * (2 * mag m H α μ T / U) + jitter m μ T q l (mag m H α μ T) ≤ t.err

end

variable {c R S}
variable (V : Vault c R S bad α a H)

include V
private lemma href : 0 ≤ H := by linarith [abs_nonneg α,V.high]

private lemma product (cov : CP.Covers R n L) {x y : L.G} {p} (h : Frob bad x y p) :
    redVec n (R.row (CP.lift y)) ⬝ᵥ redVec n (R.col (CP.lift x)) =
      c.red n (V.x p) := by
  obtain ⟨good,g,e⟩ := h
  rw [R.dot_red, (cov (y := g * p.aFrob * g⁻¹) (by
    rw [map_mul, map_inv, CP.proj, CP.proj, ← e, mul_inv_cancel_right])).coeff,
    R.coeff_comm, inv_mul_cancel_left, V.local_eq p good]
  exact (global_red ..).eq

public lemma view_exists (le : L₀ ≤ L) [NeZero N] (cov : CP.Covers R n L)
    (base : CP.Covers R 1 L₀) {b : ℕ} (room : exp (H*(1+200*q)) * N ≤ c.base ^ b) :
    Nonempty (View c R le bad q (hide c R S n N ∘ CP.lift) b 0) := by
  refine ⟨{
    lift := CP.lift
    paid := ?_
    side := fun i => L₀.proj (R.frame i)
    f := fun i => R.row (R.frame i)
    basis := by simpa using R.row_frame_left 1 0
    close := fun j y h => (CP.lifted base h).row_dist
  }⟩
  intro x y p h near i
  refine ⟨V.x p * S.puck i, ?_, ?_⟩
  · rw [Function.comp_apply, hide, dotProduct_smul, product V cov h, map_mul]
    exact mul_comm ..
  · rw [show (↑(_ * _ : 𝓞 E) : E) = _ from map_mul (algebraMap (𝓞 E) E) _ _]
    refine (house_mul_le ..).trans (le_trans ?_ room)
    exact mul_le_mul ((V.height p h.1).trans (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by linarith) (href V))))
      (S.small i) (house_nonneg _) (exp_pos _).le

variable (hμ : 1 ≤ μ) (hq : 0 ≤ q)
include hμ hq

private lemma loudness (i : Idx P.low) (j : P.far.I) (hp : P.prob i j ≠ 0) :
    ‖a (P.prime i j)‖ ≤ mag m H α μ T := by
  apply (V.size _).trans
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (href V)
  have r := distance P hμ hq i j hp
  have d := le_abs_self (α * (log (P.prime i j).q - T))
  rw [abs_mul] at d
  linear_combination d + |α| * r

variable {U : ℝ} {t : Tempo}
variable (h : Fidelity m H α μ T q l U t)
include h lanes

public lemma cue (cov : CP.Covers R n L) (hm : halo m ν ≤ μ) :
    Nonempty (Cue c R S P (V.factor*U) CP.lift n t) := by
  have up := h.pos
  have tp : 0 < (t.steps:ℝ) := by exact_mod_cast h.steps
  let target j k := ((U:ℂ) / t.steps) * aim P lanes j k
  let z j k := S.stone (target j k)
  have low (j k) : house (z j k : E) ≤ bulk m α μ T q l U t := by
    refine (S.bulk _).trans ?_
    unfold target bulk
    rw [norm_mul, norm_div, Complex.norm_of_nonneg up.le, Complex.norm_natCast]
    gcongr
    exact aim_le P lanes hμ ..
  have nn j k := (house_nonneg _).trans (low j k)
  choose phase unit tune using fun i => mix P lanes hμ hq hm i (loudness P V hμ hq i)
  let signal i j k := S.emb (z j k) * a (P.prime i j) / U
  refine ⟨{
    phase := phase
    unit := unit
    kick := fun j k => c.red n (z j k) • redVec n (R.row (CP.lift (P.far.label j)))
    pitch := signal
    stamp := ?_
    bound := ?_
    accurate := ?_
  }⟩
  · intro i j hp k
    have link := (P.link i j hp).1
    refine ⟨z j k * V.x (P.prime i j), ?_, ?_, ?_⟩
    · unfold stamped node
      dsimp
      rw [smul_dotProduct,product V cov link,map_mul]
      rfl
    · rw [show (↑(_ * _ : 𝓞 E) : E) = _ from map_mul (algebraMap (𝓞 E) E) _ _]
      refine (house_mul_le ..).trans ((mul_le_mul (low j k)
        ((V.height _ link.1).trans ?_) (house_nonneg _) (nn j k)).trans h.size)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by linarith [abs_le.mp (distance P hμ hq i j hp)]) (href V))
    · simp only [Slate.ear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul,
        norm_le_zero_iff, sub_eq_zero,signal,V.arch _ link.1]
      field_simp [V.nz]
  · intro i j hp k
    unfold signal
    rw [norm_div,norm_mul,Complex.norm_of_nonneg up.le]
    exact le_trans (div_le_div_of_nonneg_right
      (mul_le_mul ((norm_embedding_le_house ..).trans (low j k))
        (loudness P V hμ hq i j hp) (norm_nonneg _) (nn j k)) up.le) h.read
  · intro i k
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      ((add_le_add ?_ (tune i k)).trans h.accurate)
    rw [Finset.smul_sum]
    simp only [smul_comm t.steps (P.prob i _)]
    refine meanBound P i _ _ fun j hp => ?_
    have value : t.steps • signal i j k - aim P lanes j k * a (P.prime i j) =
        (t.steps:ℂ) * ((S.emb (z j k) - target j k) * a (P.prime i j) / U) := by
      have u : (U:ℂ) ≠ 0 := by exact_mod_cast up.ne'
      have t' : (t.steps:ℂ) ≠ 0 := by exact_mod_cast h.steps.ne'
      rw [nsmul_eq_mul]
      unfold signal target
      field_simp
    rw [value,norm_mul,Complex.norm_natCast,norm_div,norm_mul,Complex.norm_of_nonneg up.le]
    gcongr
    · exact S.accuracy _
    · exact loudness P V hμ hq i j hp

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
