module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep.Course
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.ClockOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LayoutOps

/-!
# Sweep slot placements
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
open Logic.Langlands.Pulse Real ArithmeticGeometry.Langlands.Pack

variable {N : ℕ}

/-- Full set for sending. -/
abbrev zone (T : ℝ) := band (T/2) (2*T)

variable [Scope] [Clock]

namespace Map

abbrev lo [Tick] (m : Map) (i : Fin N) (r : Row) := (m.low i).cell r

abbrev hi [Tick] (m : Map) (i : Fin N) (r : Row) : Band :=
  ⟨(m.lo i r).t + m.z, (m.lo i r).w, m.mass⟩

namespace Good

variable {m : Map} {T : ℝ} (h : m.Good T) (i j : Fin N)
include h

section
omit [Scope] [Clock]

theorem low : (m.low i).Good :=
  ⟨h.width,h.small.trans (by norm_num),one_pos⟩

theorem scale : 0 ≤ (m.low i).t ∧ (m.low i).t + (m.low i).w ≤ N := by
  unfold Map.low; dsimp
  have b : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have := h.width
  constructor
  · positivity
  · nlinarith [h.small]

private lemma ordered (g : i < j) : Disjoint (m.low i).times (m.low j).times := by
  apply Set.disjoint_left.mpr
  intro t a b
  have : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast g
  have : (m.low i).t + (m.low i).w ≤ (m.low j).t := by
    unfold Map.low; dsimp; nlinarith [h.width]
  exact b.1.not_ge (a.2.trans this)

end

variable [Tick] (r s : Row)

lemma lo : (m.lo i r).Good := (h.low i).cell r

lemma hi : (m.hi i r).Good :=
  ⟨(h.lo i r).wp, (h.lo i r).ws, one_pos.trans_le h.fee⟩

lemma disjoint (g : (i,r) ≠ (j,s)) : Disjoint (m.lo i r).times (m.lo j s).times := by
  by_cases e : i = j
  · subst j
    exact (h.low i).disjoint (fun a => g (by rw [a]))
  apply Disjoint.mono ((h.low i).within r).subset ((h.low j).within s).subset
  rcases lt_or_gt_of_ne e with g|g
  · exact h.ordered i j g
  · exact (h.ordered j i g).symm

lemma loc : (m.lo i r).t ∈ Set.Icc (0:ℝ) N :=
  ⟨(h.scale i).1.trans ((h.low i).within r).left,
    ((le_add_of_nonneg_right (h.lo i r).wp.le).trans ((h.low i).within r).right).trans
      (h.scale i).2⟩

lemma loc' : (m.hi i r).t ∈ Set.Icc T (T + N + 1) := by
  change (m.lo i r).t + m.z ∈ _
  obtain ⟨a,b⟩ := h.loc i r
  obtain ⟨c,d⟩ := h.time
  constructor <;> linarith [h.small]

lemma apart (t : 2*N+4 ≤ T) : Disjoint (m.lo j s).times (m.hi i r).times := by
  apply Set.disjoint_left.mpr
  intro x a b
  linarith [a.2,b.1,(h.loc j s).2,(h.loc' i r).1,(h.lo j s).ws]

lemma region (p : Nat.Primes) {L : Mill} (w : L.Works)
    (a : 0 < (shot .low p).area ((m.lo j s).shape L.D .low) ((m.hi i r).shape L.D .high)) :
    p ∈ m.region T i j := by
  obtain ⟨x,y,hx,hy,⟨k,e⟩⟩ := w.law.witness _ _ _ a
  obtain ⟨x₁,x₂⟩ := ((h.low j).within s).subset (Band.mem_support hx).1
  obtain ⟨y₁,y₂⟩ := (Band.mem_support hy).1
  have time : x.1.toAdd + log p.val = y.1.toAdd := by rw [← e]; simp [shot,Sky.disp]
  change (m.lo i r).t + m.z < _ at y₁
  change _ ≤ (m.lo i r).t + m.z + (m.lo i r).w at y₂
  have hi : _ ≤ (m.low i).t + m.w := ((h.low i).within r).right
  change _ ≤ (m.low j).t + m.w at x₂
  apply mem_band.mpr
  change log p.val ∈ _
  unfold center
  constructor <;> linarith [h.time.1,h.time.2,((h.low i).within r).left]

end Good
end Map

variable {T : ∀ [Tick], ℝ} {m : ∀ [Tick], Map}
  {L : ∀ [Tick], Mill} {K : Type} [NormedField K] {s : Seq K}

namespace Track

open Analysis.Langlands

variable (t : Track T m) (i : ∀ [Tick], Fin N) (r : ∀ [Tick], Row)
include t

lemma ample (N : ℕ) : Often (2*N + 4 ≤ T) := by
  pulse [(limited_std (2*(N:ℝ)+4)).lt t.big] with h; exact h.le

lemma low : Docked (2*T) (m.low i) := by
  refine ⟨⟨?_,t.width⟩,?_⟩
  · pulse [t.good] with g; exact g.low i
  · pulse [t.good,t.ample N] with g h
    obtain ⟨a,b⟩ := g.scale i
    refine ⟨by linarith,by linarith,?_⟩
    change |log 1| ≤ _
    rw [log_one,abs_zero]
    linarith

lemma lo : Docked (2*T) (m.lo i r) := (t.low i).row r

lemma hi : Docked (2*T) (m.hi i r) := by
  refine ⟨⟨?_,(t.lo i r).width⟩,?_⟩
  · pulse [t.good] with g; exact g.hi i r
  · pulse [t.good,t.ample N] with g h
    obtain ⟨a,b⟩ := g.loc' i r
    refine ⟨by linarith,by linarith [(g.hi i r).ws],?_⟩
    change |log m.mass| ≤ _
    rw [abs_of_nonneg (log_nonneg g.fee)]
    linarith [(log_le_iff_le_exp (one_pos.trans_le g.fee)).mpr g.fee']

lemma fast (j : ∀ [Tick], Fin N) (u : ∀ [Tick], Row)
    (g : Ground T s L) :
    Fast L .low .high (m.lo j u) (m.hi i r) (zone T) where
  opp := by pulse; rfl
  left := by
    refine ((limited_std (exp N)).moderate.mul_negligible t.rise).mono (leO_of_abs_le ?_)
    pulse [t.good] with h
    change |(exp (m.lo j u).t * 1) / m.mass| ≤ _
    have := one_pos.trans_le h.fee
    rw [mul_one, abs_of_pos (by positivity), ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right (exp_le_exp.mpr (h.loc j u).2) this.le).trans (le_abs_self _)
  right := by
    refine t.duty.mono (leO_of_abs_le ?_)
    pulse [t.good] with h
    change |(exp (-(m.hi i r).t) * m.mass) / 1| ≤ _
    have := one_pos.trans_le h.fee
    rw [div_one,abs_of_pos (by positivity),exp_neg,inv_mul_eq_div]
    exact (div_le_div_of_nonneg_left this.le (exp_pos _)
      (exp_le_exp.mpr (h.loc' i r).1)).trans (le_abs_self _)
  threshold := by
    pulse [t.good,t.ample N,g.threshold] with h u' v
    unfold Band.gap
    linarith [(h.loc j u).2,(h.loc' i r).1]
  covers := by
    pulse [t.good,t.ample N,g.good] with h u' v
    refine ⟨fun p a => (v p a).1, ?_⟩
    unfold Band.gap
    rintro p ⟨lo,hi⟩
    apply mem_band.mpr
    change log p.val ∈ _
    obtain ⟨a,b⟩ := h.loc j u
    obtain ⟨c,d⟩ := h.loc' i r
    constructor <;> linarith

lemma station : Often (m.station ⊆ zone T) := by
  pulse [t.good,t.ample 0] with h g
  intro p hp
  obtain ⟨a,b⟩ := mem_band.mp (h.zone hp)
  apply mem_band.mpr
  constructor <;> linarith [h.small]

end Track

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Sweep
