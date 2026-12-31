module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Glaze
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.OpMat.Meridian
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Wagers
import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Scaled

/-!
# Meridian column in the power wager

Use the power relation and distinguished term of a wager with the
meridian construction. In power mode all columns are purely first
side. From one song, we can find tag coefficients in the stamp range
picking a column on that side that hits a sub-idempotent of the
coinvariant prefix pane, with mass equal to the prefix fraction.

Assumes a digit-section through the distinguished term.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.PowerWager

open OpMat PageMatrix

variable {R : Type} [Ring R] {r : Run} {M : ℕ → Type} {p : Postal r.kit M R}
  (w : PowerWager r)

def coeff (M : ℕ → Type) (k : Fin r.C.m) : r.Tincture M false :=
  fun i _ => w.c i k

/-- Section through the distinguished term. -/
def Lifts (p : Postal r.kit M R) : Prop :=
  ∃ y ∈ p.prints, y * (1-p.fringe) = y ∧
    (1-p.fringe) * (p.coeff false (w.coeff M w.a) * p.hi false r.B * y) = 1-p.fringe

theorem late_hop :
    r.hop M false (Fin.last r.C.m) =
      ∑ k, w.coeff M k • r.hop M false k.castSucc := by
  ext1 u v
  funext i a
  rw [Matrix.sum_apply, Finset.sum_apply, Finset.sum_apply]
  simp only [Run.hop_early]
  have h := congrArg (fun X => X u v) (w.relation i)
  dsimp only at h
  rw [Matrix.sum_apply] at h
  change r.P.first.power (r.shift i (Fin.last r.C.m)) u v = _
  have hlate : r.shift i (Fin.last r.C.m) = r.c.late (r.t i) := by
    simp [Run.shift, Challenge.shift]
  rw [hlate]
  exact h

section

variable (l : Liquid p false)

theorem late_jump :
    l.jump (Fin.last r.C.m) =
      ∑ k, l.base (w.coeff M k) • l.jump k.castSucc := by
  rw [Liquid.jump, w.late_hop, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ext1
  exact map_mul l.base _ _

private theorem early_lands (k : Fin r.C.m) :
    proj r.P.first.co * l.jump k.castSucc = l.jump k.castSucc := by
  rw [l.jump_early, Sheet.power, map_mul, mapMatrix_proj, ← Matrix.mul_assoc]
  congr 1
  change proj _ * proj r.P.first.co = proj r.P.first.co
  rw [proj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp

private theorem dry_dot (k : Fin r.C.m) :
    (l.dry ∘ w.row) ⬝ᵥ (l.jump k.castSucc).vec =
      l.dry (w.row ⬝ᵥ (r.P.first.power k.val).vec) := by
  simp only [l.jump_early, dotProduct, map_sum, map_mul]
  rfl

private theorem pick :
    IsUnit (l.ev ((l.dry ∘ w.row) ⬝ᵥ (l.jump w.a.castSucc).vec)) := by
  rw [w.dry_dot]
  exact r.P.first.isUnit_of_nonzero (l.ev.comp l.dry) (p.unit false) _ w.dual_a

private theorem rest (k : Fin r.C.m) (hne : k ≠ w.a) :
    (l.dry ∘ w.row) ⬝ᵥ (l.jump k.castSucc).vec = 0 ∨ l.base (w.coeff M k) = 0 := by
  rcases w.dual k hne with h | h
  · left
    rw [w.dry_dot, h, map_zero]
  · right
    have hc : w.coeff M k = 0 := funext fun i => funext fun _ => h i
    rw [hc, map_zero]

end

local notation "ι" => inc (R := R)
local notation "π" => prj (R := R)

variable (z : Glaze p) (g : r.Face M)

include w in
private theorem left_song :
    ι (r.C.out false) * (π (r.C.out false) * z.song g) = z.song g := by
  apply r.C.out_lr false
  · rw [prj_inc_assoc]
  · have ha := r.C.apart_out (by decide : true ≠ false)
    rw [Bool.not_false, ha.prj_inc_assoc]
    apply columns
    intro k
    rw [Matrix.zero_mul, Matrix.mul_assoc, z.song_cell, Glaze.chord, p.cap_power w.rank,
      map_zero, Matrix.mul_zero]

theorem carries (lift : w.Lifts p) :
    ∃ t : Matrix r.C.Tags Unit R, (∀ i j, t i j ∈ p.prints) ∧
      Carries (π (r.C.out false) * z.song g * t)
        (pane r.P.first.co (1-p.fringe)) (1-p.fringe) := by
  obtain ⟨y, hy, support, split⟩ := lift
  let l := z.l false
  let c (k) := l.base (w.coeff M k)
  refine ⟨meridian (l.ev ∘ c) (p.hi false r.B) y, ?_, ?_⟩
  · refine meridian_mem _ (fun k => ?_) (p.prints_hi ..) hy
    simp only [Function.comp_apply, c, l.compat]
    exact p.prints_coeff ..
  · refine carries_meridian l.ev (Q := fun k => l.jump k.castSucc) ?_ ?_
      z.prefix_eq (early_lands l) ((z.good false).tr_act g) support
      ?_ (w.pick l) (w.rest l)
    · intro k
      rw [Matrix.mul_assoc, z.song_cell, Glaze.chord, Matrix.mul_assoc, p.cap_early]
      rfl
    · rw [Matrix.mul_assoc, z.song_cell, Glaze.chord, Matrix.mul_assoc,
        p.cap_late, w.late_jump]
      rfl
    · change (1-p.fringe) * (l.ev (l.base _) * _ * _) = _
      rwa [l.compat]

/-- A prefix shard of full one-cell prefix mass, recoverable from the
song. -/
theorem shard (lift : w.Lifts p)
    {S : Type*} [MetricSpace S] [Zero S]
    (Q : SplitBook (Matrix r.C.I r.C.I R) S) (i : r.C.I) :
    ∃ (e : Matrix r.C.Ax r.C.Ax R) (t : Matrix r.C.Tags Unit R),
      SubIdem e (pane r.P.first.co (1-p.fringe)) ∧ (∀ j k, t j k ∈ p.prints) ∧
      Hits (z.song g * t) (box (r.C.out false) e) ∧
      Q.rk (box r.C.dst (box (r.C.out false) e)) =
        Q.rk (Matrix.single i i (1-p.fringe)) := by
  obtain ⟨t, ht, hc⟩ := w.carries z g lift
  obtain ⟨e, sub, hit, mass⟩ := hc.shard (pane_idem _ p.fringe_idem.one_sub)
    Q ((r.C.out false).trans r.C.dst) i
  refine ⟨e, t, sub, ht, ?_, ?_⟩
  · have h := hit.out (r.C.out false)
    rwa [← Matrix.mul_assoc, w.left_song] at h
  · rwa [box_box]

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.PowerWager
