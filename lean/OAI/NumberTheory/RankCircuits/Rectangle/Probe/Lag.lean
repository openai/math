module
public import OAI.NumberTheory.RankCircuits.Rectangle.Probe.Clip
public import OAI.NumberTheory.RankCircuits.Analytic.Local

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism

open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)

open Real
variable {p : Nat.Primes}

namespace Mesh
variable (g : Mesh p)

variable {A B : Band}

def dropWeight (B : Band) (i) := (g.cell i).mu / rho p (g.lap B i)

lemma dropWeight_pos (B i) : 0 < g.dropWeight B i :=
  div_pos (g.cell i).mu_pos (rho_pos ..)

open Classical
def lag (B A : Band) (n : ℕ) :=
  (g.active B).filter (fun i => g.At A i (g.lap B i - n))

lemma in_lag {n i} : i ∈ g.lag B A n ↔ i ∈ g.active B ∧ g.At A i (g.lap B i - n) :=
  Finset.mem_filter

lemma lag_disjoint (s : Slim p A) {n m} (ne : n ≠ m) :
    Disjoint (g.lag B A n) (g.lag B A m) := by
  refine Finset.disjoint_left.mpr (fun _ h k => ?_)
  have := (g.in_lag.mp h).2.unique (g.in_lag.mp k).2 s
  omega

lemma overlap (A : Band) (s : Slim p B) (n : ℕ) :
    A.overlapMu B ((p.val : ℝ)^n) - g.err*(2/B.a) ≤
      ∑ i ∈ g.lag B A n, g.dropWeight B i := by
  let a := max (rho p n*A.a) B.a
  let b := min (rho p n*A.b) B.b
  rw [← zpow_natCast]
  change max 0 (a⁻¹ - b⁻¹) - _ ≤ _
  rcases lt_or_ge a b with h|h

  · have lo : B.a ≤ a := le_max_right ..
    let I : Band := ⟨a,b,B.pos.trans_le lo,h⟩
    have si : Slim p I :=
      (min_le_right ..).trans (s.trans (mul_le_mul_of_nonneg_left lo (prime_pos p).le))
    have r : I ⊆ B := Band.subset_iff.mpr ⟨lo,min_le_right ..⟩
    have l : I ⊆ A.scale (rho p n) := Band.subset_iff.mpr (by
      rw [Band.a_scale _ (rho_pos ..),Band.b_scale _ (rho_pos ..)]
      exact ⟨le_max_left ..,min_le_left ..⟩)
    have sub : g.active I ⊆ g.lag B A n := by
      intro i m
      have d := (lap_at m).mono r
      refine g.in_lag.mpr ⟨d.active,?_⟩
      rw [d.lap s, ← g.at_scale _ _ _ n, sub_add_cancel]
      exact (lap_at m).mono l
    change max 0 I.mu - _ ≤ _
    rw [max_eq_right I.mu_pos.le]
    calc
      _ ≤ I.mu - 2*(g.err/I.a) := by
        rw [show g.err*(2/B.a) = 2*(g.err/B.a) by ring]
        exact sub_le_sub_left (by have := g.err_pos; have := B.pos; gcongr) _
      _ ≤ ∑ i ∈ g.active I, g.dropWeight I i := sub_le_comm.mp (g.clip_mu si).2
      _ ≤ _ := by
        refine (Finset.sum_le_sum (fun i m => ?_)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (g.dropWeight_pos ..).le))
        rw [dropWeight,dropWeight,((lap_at m).mono r).lap s]

  · have bp : 0 < b := lt_min (mul_pos (rho_pos ..) A.pos') B.pos'
    rw [max_eq_left (sub_nonpos.mpr (inv_anti₀ bp h))]
    have := B.pos
    have := g.err_pos
    exact (sub_nonpos.mpr (by positivity)).trans
      (Finset.sum_nonneg (fun _ _ => (g.dropWeight_pos ..).le))


def catchTiles (B A : Band) (s : Finset ℕ) := s.biUnion (g.lag B A)

lemma in_catch {s i} : i ∈ g.catchTiles B A s ↔ i ∈ g.active B ∧
    ∃ n ∈ s, g.At A i (g.lap B i - n) := by
  simp only [catchTiles,Finset.mem_biUnion,g.in_lag]; grind

lemma caught (u : Slim p A) (v : Slim p B) (s : Finset ℕ) :
    ∑ n ∈ s, (A.overlapMu B ((p.val : ℝ)^n) - g.err*(2/B.a)) ≤
      ∑ i ∈ g.catchTiles B A s, g.dropWeight B i := by
  rw [catchTiles,Finset.sum_biUnion (fun _ _ _ _ ne => g.lag_disjoint u ne)]
  exact Finset.sum_le_sum (fun _ _ => g.overlap A v _)


variable {L : Type} [Fintype L]

def hooks (B : Band) (A : L → Band) (s : L → Finset ℕ) (i : g.Tile) :=
  Finset.univ.filter (fun j => i ∈ g.catchTiles B (A j) (s j))

lemma hooked {A : L → Band} {s i j} (m : j ∈ g.hooks B A s i) :
    ∃ n ∈ s j, g.At (A j) i (g.lap B i - n) :=
  (g.in_catch.mp (Finset.mem_filter.mp m).2).2

lemma gathered (A : L → Band) (u : ∀ j, Slim p (A j)) (v : Slim p B)
    (s : L → Finset ℕ) (m : L → ℕ) :
    (∑ j, (m j : ℝ) * ∑ n ∈ s j, (A j).overlapMu B ((p.val : ℝ)^n)) -
      g.err * (∑ j, (m j : ℝ) * ∑ _n ∈ s j, (2/B.a)) ≤
      ∑ i ∈ g.active B, g.dropWeight B i * ∑ j ∈ g.hooks B A s i, (m j : ℝ) := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  conv_rhs =>
    simp only [hooks, Finset.sum_filter, Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]

  refine Finset.sum_le_sum (fun j _ => ?_)
  have e : ((g.active B).filter (fun i => i ∈ g.catchTiles B (A j) (s j))) =
      g.catchTiles B (A j) (s j) := by
    ext; rw [Finset.mem_filter,g.in_catch]; simp
  rw [mul_left_comm g.err, ← mul_sub, Finset.mul_sum (a := g.err),
    ← Finset.sum_sub_distrib, ← Finset.sum_filter, e, ← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_left (g.caught (u j) v (s j)) (by positivity)).trans
    (mul_comm ..).le

end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
