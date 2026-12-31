module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Nest
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Twine

/-!
# Rows of flags on staircases
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Filter Topology UL

variable {I : Type} {A : I → Ground} {B C : ℝ × I → Ground} {u : Ultrafilter I}

structure Rail (A : I → Ground) (B C : ℝ × I → Ground) where
  age : ℝ → ℕ → ℝ
  mono (r) : Monotone (age r)
  nonneg (r n) : 0 ≤ age r n
  n : ℝ → ℕ
  stair (j : ℝ × I) : Stair (A j.2) (B j) (C j)
  size (j) : (stair j).n = n j.1

structure Row (A : I → Ground) where
  shelf : ℝ → ℕ → ∀ i, Flag (A i)
  anti (r) : Antitone (shelf r)

def Row.move (b : Move) (x y : Row A) : Row A where
  shelf r n i := b.pos (x.shelf r n i) (y.shelf r n i)
  anti r := by
    intro _ _ k i
    have p := x.anti r k i
    have q := y.anti r k i
    cases b with
    | up => exact sup_le_sup p q
    | down => exact inf_le_inf p q
    | mix => exact blend_mono _ p q
    | shift c => exact (roll c).monotone p

namespace Rail

variable (R : Rail A B C)

def cat (x : Row A) (j) : Flag (C j) :=
  (R.stair j).assemble fun n => x.shelf j.1 n j.2


theorem cat_move (b : Move) (x y : Row A) :
    R.cat (.move b x y) = fun j => b.pos (R.cat x j) (R.cat y j) := by
  funext j
  have p (z : Row A) : Antitone (fun n => z.shelf j.1 n j.2) :=
    fun _ _ h => z.anti _ h _
  cases b with
  | up => exact Stair.assemble_sup _ _ _
  | down => exact Stair.assemble_inf _ (p _) (p _)
  | mix => exact Stair.assemble_blend _ (p _) (p _) _
  | shift => exact Stair.assemble_roll _ _ _

open Finset
private theorem average (s : Finset ℕ) (w f : I → ℕ → ℝ) (c : ℝ)
    (w0 : ∀ i n, 0 ≤ w i n) (w1 : ∀ i, ∑ n ∈ s, w i n = 1)
    (h : ∀ n, Tendsto (fun i => f i n) u (𝓝 c)) :
    Tendsto (fun i => ∑ n ∈ s, w i n * f i n) u (𝓝 c) := by
  refine tendsto_def.mpr (fun t ht => ?_)
  obtain ⟨a,b,-,ha,m⟩ := exists_Icc_mem_subset_of_mem_nhds ht
  have k : ∀ᶠ i in u, ∀ n ∈ s, f i n ∈ Set.Icc a b :=
    (eventually_all_finset _).mpr fun n _ => (h n).eventually ha
  filter_upwards [k] with i hi
  have e (d) : ∑ n ∈ s, w i n * d = d := by rw [← sum_mul,w1,one_mul]
  exact m ⟨(e a).symm.le.trans (sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hi n hn).1 (w0 i n))),
    le_trans (sum_le_sum (fun n hn =>
      mul_le_mul_of_nonneg_left (hi n hn).2 (w0 i n))) (e b).le⟩

theorem gaps (x y : Row A) (c : ℝ) (h : ∀ r n,
    Tendsto (fun i => gap (x.shelf r n i) (y.shelf r n i)) u (𝓝 c)) :
    Tendsto (fun j => gap (R.cat x j) (R.cat y j)) (nest u) (𝓝 c) := by
  refine nest_lim _ (fun r => ?_)
  refine (average (range (R.n r+1)) (fun i => (R.stair (r,i)).weight) _
    c (fun i => (R.stair (r,i)).weight_nonneg) (fun i => ?_) (h r)).congr (fun i => ?_)
  · simpa [R.size] using (R.stair (r,i)).weight_total
  · rw [cat,cat,Stair.assemble_gap,R.size]
    · exact fun _ _ k => x.anti _ k _
    · exact fun _ _ k => y.anti _ k _

theorem approx (x y : Row A) (h : ∀ r n, Approx u (x.shelf r n) (y.shelf r n)) :
    Approx (nest u) (R.cat x) (R.cat y) :=
  ⟨R.gaps _ _ _ (fun _ _ => (h _ _).1),R.gaps _ _ _ (fun _ _ => (h _ _).2)⟩

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
