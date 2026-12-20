module

public import OAI.NumberTheory.ShaFiniteness.Terminal.Loss
public import OAI.NumberTheory.ShaFiniteness.Terminal.Link

/-!
# Cost from a batch of rebated probes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Terminal
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory

universe u v
variable {L : Type u} [RankLat L] {ι : Type*}

/-- Probe pair at each position. The two probes have the same sorting loss,
and that loss is paid for, in sum, by the sorting discount on height. -/
structure Probe (D : Set L) (e : Finset ι) where
  lattice : IsSublattice D
  bot_mem : ⊥ ∈ D
  top_mem : ⊤ ∈ D
  ne : e.Nonempty
  g : ℝ
  hn : 0 ≤ g
  ht : L → ℝ
  nn {x} : x ∈ D → 0 ≤ ht x
  ht_bot : ht ⊥ = 0
  ht_top : ht ⊤ = 0
  M : ι → Type v
  [rankLat (i) : RankLat (M i)]
  q : (i : ι) → L → M i
  r : (i : ι) → L → M i
  p : ℝ
  pos : 0 < p
  gradeQ (i) : Grade p (q i)
  gradeR (i) : Grade p (r i)
  inv (i) {x y} : x ∈ D → y ∈ D → dist (q i x) (q i y) = dist (r i x) (r i y)
  rebate {x y} : x ∈ D → y ∈ D →
    ∑ i ∈ e, loss (r i) x y ≤ g * ((ht x + ht y) - (ht (x ⊓ y) + ht (x ⊔ y)))

attribute [instance] Probe.rankLat

namespace Probe
variable {D : Set L} {e : Finset ι} (b : Probe D e)

def den := (e.card : ℝ) * b.p

lemma den_pos : 0 < b.den := mul_pos (by exact_mod_cast b.ne.card_pos) b.pos

def gap (i) (x y : L) := dist (b.q i x) (b.r i y)

lemma gap_bot (i) : b.gap i ⊥ ⊥ = 0 := by
  rw [gap, (b.gradeQ i).bot, (b.gradeR i).bot, dist_self]

lemma gap_top (i) : b.gap i ⊤ ⊤ = 0 := by
  rw [gap, (b.gradeQ i).top, (b.gradeR i).top, dist_self]

def link : Link D where
  lattice := b.lattice
  bot_mem := b.bot_mem
  top_mem := b.top_mem
  fee x y := (2 * b.g * (b.ht x + b.ht y) + ∑ i ∈ e, b.gap i x y) / b.den
  bot := by rw [b.ht_bot]; simp [b.gap_bot]
  top := by rw [b.ht_top]; simp [b.gap_top]
  bound {x y} hx hy := by
    rw [le_div_iff₀ b.den_pos]
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg zero_le_two b.hn)
      (add_nonneg (b.nn hx) (b.nn hy))) ?_
    rw [den, mul_comm _ ((e.card : ℝ) * _), mul_assoc, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum (fun i _ => ?_)
    have h := abs_sub_le_d1 (b.q i x) (b.r i y)
    rwa [(b.gradeQ i).len_eq, (b.gradeR i).len_eq, ← mul_sub, abs_mul, abs_of_pos b.pos,
      ← dist_eq_d1] at h
  submod {x y X Y} hx hy hX hY := by
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ b.den_pos.le
    have h (i : ι) : b.gap i (x ⊓ X) (y ⊓ Y) + b.gap i (x ⊔ X) (y ⊔ Y) ≤
        b.gap i x y + b.gap i X Y + 2 * loss (b.r i) x X + 2 * loss (b.r i) y Y := by
      rw [← loss_invariant (b.gradeQ i) (b.gradeR i) (b.inv i hx hX)]
      exact sort_le (b.gradeQ i) (b.gradeR i) x y X Y
    have h' := Finset.sum_le_sum (s := e) (fun i _ => h i)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h'
    linarith only [h', b.rebate hx hX, b.rebate hy hY]

lemma free {x y} (hx : x ∈ D) (hy : y ∈ D) (hz : b.ht x = 0) (hz' : b.ht y = 0)
    (h : ∀ i ∈ e, b.q i x = b.r i y) : b.link.Free x y := by
  refine ⟨hx,hy,?_⟩
  unfold link
  dsimp only
  rw [hz, hz', Finset.sum_eq_zero (fun i hi => by rw [gap, h i hi, dist_self])]
  simp

lemma cost_eq [FlagTheory.{u}] {x y : F L} (hx : Simple x) (hy : Simple y) :
    b.link.cost x y =
      (2 * b.g * ((∫ t, b.ht (cut x t)) + ∫ t, b.ht (cut y t)) +
        ∑ i ∈ e, ∫ t, b.gap i (cut x t) (cut y t)) / b.den := by
  have ix := hx.integrable b.ht_bot b.ht_top
  have iy := hy.integrable b.ht_bot b.ht_top
  have ig (i) := hx.integrable₂ hy (b.gap_bot i) (b.gap_top i)
  unfold Link.cost link
  dsimp only
  rw [integral_div, integral_add ?_
      (integrable_finsetSum _ (fun i _ => ig i)), integral_const_mul,
    integral_add ix iy, integral_finsetSum _ (fun i _ => ig i)]
  exact (ix.add iy).const_mul _

end Probe
end Terminal
end OAI.NumberTheory.ShaFiniteness
