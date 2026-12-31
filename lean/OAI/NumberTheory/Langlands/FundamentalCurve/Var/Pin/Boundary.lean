module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Coarse

/-!
Limit along strictly positive rays.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Pin
open Kite
open scoped ENNReal

variable {M : ModeAlg} {ι L : Type} [Fintype ι]
variable [CompleteLattice L] [Ranked L] [CutOK L] {n : ℕ}

lemma fuel_ray {p : L → Prop} {d e : L → ℝ} (h : FiniteFuel p d) (g : FiniteFuel p e)
    {u : ℝ} (hu : 0 < u) :
    (fuel p (fun x => d x + u * e x)).toReal ≤
      (1+u) * ((fuel p d).toReal + u * (fuel p e).toReal) := by
  have hz : 0 < 1+u := by positivity
  let f := fun x => d x + u * e x
  have hf : FiniteFuel p f := h.add (g.mul hu.le)
  have q := h.isRaw.fuel_convex g.isRaw (a := 1/(1+u)) (b := u/(1+u))
    (by positivity) (by positivity) (by rw [← add_div, div_self hz.ne'])
  have eq : (fun x => 1/(1+u) * d x + u/(1+u) * e x) = (fun x => 1/(1+u) * f x) := by
    funext x; unfold f; ring
  rw [eq, hf.isRaw.fuel_mul (by positivity)] at q
  have l := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1/(1+u))) h.ne
  have r := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := u/(1+u))) g.ne
  have qr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨l,r⟩) q
  rw [ENNReal.toReal_add l r, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at qr
  field_simp at qr
  unfold f at qr
  linarith only [qr]

namespace Room

namespace Valid

variable {r : Room M ι L} (h : r.Valid)
variable {G : FlagChain L n} (hg : r.regular G)
variable {A Z : M.Sq ι}

omit [CutOK L] in
lemma v_add (r : Room M ι L) (G : FlagChain L n) (A Z : M.Sq ι) (u : ℝ) (i) :
    (r.bench G (A + u • Z) i).v =
      fun x => (r.bench G A i).v x + u * (r.bench G Z i).v x := by
  funext x
  simp [bench, d]
  ring

include h

omit [CutOK L] in
lemma e_add (G : FlagChain L n) (A Z : M.Sq ι) (u : ℝ) :
    r.residualEuler G (A + u • Z) =
      r.residualEuler G A + u * r.residualEuler G Z := by
  simp only [residualEuler, h.e_linear, M.cost_add, M.cost_smul, mul_add,
    mul_left_comm (G.mass _) u, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

include hg

lemma step (hz : M.PD Z) (hw : r.w G Z ≠ ∞) (hx : r.w G r.X ≠ ∞)
    {u : ℝ} (hu : 0 < u) :
    M.PD (r.X + u • Z) ∧ M.PD (r.X + u • Z - r.X) ∧
    r.w G (r.X + u • Z) ≠ ∞ ∧
    (r.w G (r.X + u • Z)).toReal ≤
      (1+u) * ((r.w G r.X).toReal + u * (r.w G Z).toReal) := by
  have pp := hz.smul hu
  have a (i) : FiniteFuel (r.bench G r.X i).reg (r.bench G r.X i).v :=
    ⟨h.raw_X hg i, ENNReal.sum_ne_top.mp hx i (Finset.mem_univ _)⟩
  have b (i) := (h.ready hg hz hw i).finite
  have ne (i) : (r.bench G (r.X + u • Z) i).w ≠ ∞ := by
    rw [Bench.w, v_add]
    exact ((a i).add ((b i).mul hu.le)).ne
  refine ⟨(M.psd_square _).add_pd pp, by simpa, ENNReal.sum_ne_top.mpr (fun i _ => ne i), ?_⟩
  unfold w
  rw [ENNReal.toReal_sum (fun i _ => ne i),
    ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hx), ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hw),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Bench.w, v_add]
  exact fuel_ray (a i) (b i) hu

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Room.Valid
