module

public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
public import OAI.NumberTheory.ShaFiniteness.Flags.Calculus

/-!
# Paving a bounded flag by bins

A uniform grid of scores for a flag `x`: `x` need not be supported on
these scores, but they give us a finite chain of level cuts *from top to
bottom*. A bin is a gap between consecutive chain elements. We index
bins in order of increasing scores. We give basic formulas for grading
a cut along the chain and assigning bin scores.

In the application `x` is a price flag. We use this both to prove
the support inequality and to construct the bins for twisting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ops
open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X]

/-- Uniform paving of a flag. -/
structure Paving (x : X) where
  grid : Levels
  top : cut x grid.lo = ⊤
  bot : cut x grid.hi = ⊥
  regular : ∀ i, grid.jump i = grid.mesh

namespace Paving
variable {x : X} (p : Paving x)

abbrev mesh := p.grid.mesh

def chain (i : Fin (p.grid.n+1)) : Obj X := cut x (p.grid i)

abbrev Index := Fin p.grid.n

def left (i : p.Index) : ℝ := p.grid i.castSucc
def right (i : p.Index) : ℝ := p.grid i.succ
def lo (i : p.Index) : Obj X := p.chain i.succ
def hi (i : p.Index) : Obj X := p.chain i.castSucc

/-- Grade a cut into the bin interval. -/
def gr (i : p.Index) (W : Obj X) : Obj X := (W ⊓ p.hi i) ⊔ p.lo i

def mass (i : p.Index) (W : Obj X) : ℝ := len (p.gr i W) - len (p.lo i)

/-- Assign left endpoint scores. -/
def lower : X := p.grid.round x

/-- Assign right endpoint scores. -/
def upper : X := shift p.lower p.mesh

lemma exists_fine {a b ε : ℝ} (hab : a ≤ b) (ha : cut x a = ⊤) (hb : cut x b = ⊥)
    (he : 0 < ε) :
    ∃ p : Paving x, p.grid.lo = a ∧ p.grid.hi = b ∧ p.mesh ≤ ε := by
  obtain ⟨g, rfl, rfl, h, k⟩ := Levels.exists_uniform hab he
  exact ⟨⟨g,ha,hb,k⟩,rfl,rfl,h⟩

lemma exists_of_capped (hx : Capped x) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Paving x, p.mesh ≤ ε := by
  obtain ⟨a,b,ha,hb⟩ := hx
  obtain ⟨p,_,_,hp⟩ := exists_fine (le_max_left a (b+1)) (anchor_le_iff.mp ha)
    (le_anchor_iff.mp hb _ ((lt_add_one b).trans_le (le_max_right ..))) he
  exact ⟨p,hp⟩

lemma cap : InCap p.grid.lo p.grid.hi x :=
  ⟨anchor_le_iff.mpr p.top, le_anchor_iff.mpr fun _ h =>
    bot_unique ((antitone_cut x h.le).trans_eq p.bot)⟩

lemma lower_le : p.lower ≤ x := p.grid.round_le p.cap.1

lemma le_upper : x ≤ p.upper := p.grid.le_shift_round p.cap.2

lemma dist_upper : dist p.upper x ≤ √(rate X) * p.mesh := by
  refine (dist_comm ..).trans_le ((dist_mono_right p.lower_le p.le_upper).trans_eq ?_)
  rw [upper, dist_comm, dist_to_shift, abs_of_nonneg p.grid.mesh_nonneg]

lemma chain_zero : p.chain 0 = ⊤ := p.top
lemma chain_last : p.chain (.last _) = ⊥ := p.bot

lemma antitone : Antitone p.chain :=
  (antitone_cut x).comp_monotone p.grid.strictMono.monotone

lemma right_eq (i) : p.right i = p.left i + p.mesh := by
  rw [add_comm]
  exact sub_eq_iff_eq_add.mp (p.regular i)

lemma lo_le_hi (i) : p.lo i ≤ p.hi i := p.antitone Fin.castSucc_lt_succ.le

lemma gr_mono (i) : Monotone (p.gr i) :=
  fun _ _ h => sup_le_sup (inf_le_inf h le_rfl) le_rfl

lemma lo_le_gr (i) (W) : p.lo i ≤ p.gr i W := le_sup_right
lemma gr_le_hi (i) (W) : p.gr i W ≤ p.hi i := sup_le inf_le_right (p.lo_le_hi i)

lemma mass_nonneg (i) (W) : 0 ≤ p.mass i W :=
  sub_nonneg.mpr (len_mono (p.lo_le_gr i W))

lemma slice (i) (W) : W ⊓ p.hi i ⊓ p.lo i = W ⊓ p.lo i := by
  rw [inf_assoc, inf_eq_right.mpr (p.lo_le_hi i)]

lemma mass_eq (i) (W) :
    p.mass i W = len (W ⊓ p.hi i) - len (W ⊓ p.lo i) := by
  rw [mass, gr, ← gap_eq_sup, gap, p.slice]

lemma sum_through (f : Obj X → ℝ) :
    ∑ i, (f (p.hi i) - f (p.lo i)) = f ⊤ - f ⊥ :=
  (sum_steps (f ∘ p.chain)).trans (by rw [Function.comp_apply, Function.comp_apply,
    p.chain_zero, p.chain_last])

lemma sum_mass (W) : ∑ i, p.mass i W = len W := by
  simp_rw [mass_eq]
  simpa using p.sum_through (fun U => len (W ⊓ U))

lemma pair_lower (W) :
    pair p.lower (ind W) = ∑ i, p.left i * p.mass i W := by
  have h (i : p.Index) :
      p.left i * p.mass i W =
        p.grid i.castSucc * len (W ⊓ p.chain i.castSucc) -
          p.grid i.succ * len (W ⊓ p.chain i.succ) +
          p.grid.jump i * len (cut x (p.grid i.succ) ⊓ W) := by
    rw [p.mass_eq, inf_comm (cut x _)]
    unfold left Levels.jump lo hi chain
    ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,
    sum_steps (fun j => p.grid j * len (W ⊓ p.chain j)), lower,
    (p.grid.supports_round x).pair_ind_eq]
  simp only [Levels.cut_round, chain_zero, inf_top_eq, chain_last, inf_bot_eq,
    len_bot, mul_zero, sub_zero, Levels.val_zero]

lemma pair_upper (W) :
    pair p.upper (ind W) = ∑ i, p.right i * p.mass i W := by
  simp_rw [right_eq, add_mul]
  rw [upper, pair_shift_left, len_ind, pair_lower, Finset.sum_add_distrib,
    ← Finset.mul_sum, sum_mass]

end Paving
end OAI.NumberTheory.ShaFiniteness.Ops
