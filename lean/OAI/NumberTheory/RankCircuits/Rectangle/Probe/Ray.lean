module
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Dual
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.ScalarHit
public import OAI.NumberTheory.RankCircuits.W.Branch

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

/-- Integer-wire payload. -/
def tone (P : WPrism ν J) (x : α → ι → ℤ) (r : ι → P.R) : α → Ainf p :=
  fun a => P.map (r ⬝ᵥ (fun i => x a i))

lemma tone_zero (x : α → ι → ℤ) : P.tone x 0 = 0 := by ext; simp [tone]

lemma tone_add (x : α → ι → ℤ) (r s) :
    P.tone x (r+s) = P.tone x r + P.tone x s := by funext; simp [tone,add_dotProduct]

lemma tone_smul (x : α → ι → ℤ) (c) (r) :
    P.tone x (c • r) = P.map c • P.tone x r := by
  funext; simp [tone,smul_dotProduct,smul_eq_mul]

structure Ray (P : WPrism ν J) (S : Scene) where
  D : P.Pane
  E : Frame S
  c : Band

namespace Ray
variable (R : Ray P S) {h : ℝ}

abbrev label := bandLabel R.E R.c R.D.k

/-- Depth allowed for rectangle. -/
def Fits (h : ℝ) : Prop := R.c.b * h ≤ R.D.d * P.μ


/-- Rows already detected. -/
def hears (h : ℝ) (w : World S p α) (x : α → ι → ℤ) : Subspace P ι where
  carrier := {r | w.Hit R.label 0 h (P.tone x r)}
  zero_mem' := by simp only [Set.mem_ofPred, tone_zero]; exact hit_zero
  add_mem' := by simp only [Set.mem_ofPred, tone_add]; exact fun {_ _} => World.Hit.add
  smul_mem' := by
    simp only [Set.mem_ofPred, tone_smul]
    exact fun _ _ h => hit_smul h _

lemma heard {w : World S p α} {x : α → ι → ℤ} {r} :
    r ∈ R.hears h w x ↔ w.Hit R.label 0 h (P.tone x r) := Iff.rfl

def imageTone (w : World S p α) (x : α → ι → ℤ) (i : ι) : W p w.M.A :=
  w.proj R.label.F R.label.U (fun a => x a i)

lemma proj_tone (w : World S p α) (x : α → ι → ℤ) (r) :
    w.proj R.label.F R.label.U (P.tone x r) =
      (fun i => (P.wmap w.M.A) (r i)) ⬝ᵥ R.imageTone w x := by
  rw [show P.tone x r = ∑ i, P.map (r i) • (fun a => (x a i : Ainf p)) by
    funext; simp [tone,dotProduct]]
  rw [map_sum]; simp_rw [proj_smul]; rfl


lemma hear_of_proj (fit : R.Fits h) {w : World S p α} {x : α → ι → ℤ} {r}
    (mem : ((fun i => (P.wmap w.M.A) (r i)) ⬝ᵥ R.imageTone w x) ∈
      R.D.ideal.map (P.wmap w.M.A)) : r ∈ R.hears h w x := by
  rw [R.heard]
  refine World.hit_of_deep (b := R.D.d * P.μ) ?_ ?_
  · rw [R.proj_tone, W.deep_ideal (P.teich.power R.D.d)
      (by rw [map_pow,norm_pow,P.teich_norm,← Real.exp_nat_mul,mul_neg])]
    refine (Ideal.map_le_iff_le_comap.mpr (box_le ?_ ?_)) mem
    · rw [Ideal.mem_comap, map_pow, map_pow, map_natCast]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    · rw [Ideal.mem_comap, map_pow, map_pow]
      exact Ideal.subset_span (Set.mem_insert _ _)
  · intro q hq
    rw [zero_add]
    by_cases s : 0 ≤ h
    · exact (mul_le_mul_of_nonneg_right hq.2.le s).trans fit
    exact (mul_nonpos_of_nonneg_of_nonpos (R.label.pos.fst_pos hq).le (not_le.mp s).le).trans
      (mul_nonneg (by positivity) P.μ_pos.le)

lemma hear_floor (fit : R.Fits h) (w : World S p α) (x : α → ι → ℤ) :
    R.D.floor ι ≤ R.hears h w x :=
  fun _ m => R.hear_of_proj fit (sum_mem fun i _ =>
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_lanes.mp m i)))

end Ray
end OAI.NumberTheory.RankCircuits.WPrism
