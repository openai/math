module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Crate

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

variable [Fintype α]
open Classical

namespace Ray
variable (R : Ray P S) {h : ℝ}

def soot (h : ℝ) (w : World S p α) :=
  R.hears h w (fun a => Pi.single a (1 : ℤ))

lemma soot_mem {w : World S p α} {s} :
    s ∈ R.soot h w ↔ w.Hit R.label 0 h (P.map ∘ s) := by
  rw [soot,R.heard]
  congr! 1
  funext a
  simp [tone,dotProduct,Pi.single_apply]

/-- Blending coefficients annihilating hit payloads mod rectangle -/
def palette (h : ℝ) (w : World S p α) := R.D.dual (R.soot h w)

lemma dual_palette (fit : R.Fits h) (w : World S p α) :
    R.D.dual (R.palette h w) = R.soot h w :=
  R.D.dual_dual (R.hear_floor fit w _)

lemma heard_iff (fit : R.Fits h) {w : World S p α} {x : α → ι → ℤ} {r} :
    r ∈ R.hears h w x ↔
      ∀ c ∈ R.palette h w,
        (∑ a, c a • (fun i => (x a i : P.R))) ⬝ᵥ r ∈ R.D.ideal := by
  have eq : P.tone x r = P.map ∘ (fun a => r ⬝ᵥ fun i => (x a i : P.R)) := rfl
  rw [R.heard,eq,← R.soot_mem,← R.dual_palette fit, R.D.in_dual]
  congr! 3
  rw [sum_dotProduct]; simp_rw [smul_dotProduct, ← dotProduct_comm r]

  rw [dotProduct_comm]
  rfl

lemma hears_iff (fit : R.Fits h) {X : Subspace P ι} (hx : R.D.floor ι ≤ X)
    (w : World S p α) (x : α → ι → ℤ) :
    R.D.dual X ≤ R.hears h w x ↔
      ∀ c ∈ R.palette h w, (∑ a, c a • (fun i => (x a i : P.R))) ∈ X := by
  constructor
  · intro l c m
    rw [← R.D.dual_dual hx]
    exact fun r k => (R.heard_iff fit).mp (l k) c m
  · intro l r k
    exact (R.heard_iff fit).mpr (fun c m => dotProduct_comm _ r ▸ k _ (l c m))

end Ray

variable {L : Type}

def ink (P : WPrism ν J) (c : α → P.R) (x : α → L → 𝓞 K) : L → P.T :=
  ∑ a, c a • (fun i => Over.ofR _ (x a i))

def blend (P : WPrism ν J) (c : α → P.R) (x : α → L → 𝓞 K) : L → P.F :=
  P.push (P.ink c x)

variable (P)

lemma ink_coord (b : Module.Basis ι ℤ (𝓞 K)) (c : α → P.R) (x : α → L → 𝓞 K) :
    xray b (P.ink c x) = ∑ a, c a • (fun i => (stave b (x a) i : P.R)) := by
  simp only [ink,map_sum,map_smul]
  congr! 2
  ext; simp [xray_apply,stave]


lemma blend_apply (c : α → P.R) (x : α → L → 𝓞 K) (i) :
    P.blend c x i =
      ∑ a, P.ι (Over.ofL K (c a)) * P.κ (x a i) := by
  change P.ι (P.ink c x i) = _
  rw [ink,Finset.sum_apply,map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [P.κ_of, ← map_mul, Pi.smul_apply]
  exact congrArg P.ι (Algebra.smul_def (c a) (Over.ofR P.R (x a i)))

lemma blend_add (c : α → P.R) (x y : α → L → 𝓞 K) :
    P.blend c (x+y) = P.blend c x + P.blend c y := by
  ext; simp [blend_apply, mul_add, Finset.sum_add_distrib]

lemma blend_mul [Fintype L] (c : α → P.R) (A : Matrix L L K)
    (x y : α → L → 𝓞 K)
    (e : ∀ a, A.mulVec (fun i => x a i) = fun i => (y a i : K)) :
    P.blend c y = (A.map P.κ).mulVec (P.blend c x) := by
  ext i
  simp only [blend_apply,Matrix.mulVec,dotProduct,Matrix.map_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [← congrFun (e a) i, Matrix.mulVec,dotProduct,map_sum,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by rw [map_mul,mul_left_comm])

lemma blend_O (c : α → P.R) (x : α → L → 𝓞 K) : P.blend c x ∈ lanes L P.O :=
  P.push_range ▸ (show P.blend c x ∈ P.push.range from ⟨_,rfl⟩)
end OAI.NumberTheory.RankCircuits.WPrism
