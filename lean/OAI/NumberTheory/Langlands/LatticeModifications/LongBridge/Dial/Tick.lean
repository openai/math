module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Short

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! Depth operators in the fog and through short layers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Dial

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {g : Fog I} (d : Dial g)
variable {s t : ℝ} {X Y : g.world}

def τ (s : ℝ) (X : g.world) : Mor X X :=
  (g.descAT fun i => d.tick i s).app X

lemma τ_F (s : ℝ) (X : g.sky) :
    d.τ s (g.F X) = g.F.map (Ac.piMor fun i => (d.tick i s).app (X i)) := rfl

lemma τ_nonpos (hs : s ≤ 0) (X) : d.τ s X = aid X := by
  change d.τ s (g.F (g.repr X)) = aid (g.F _)
  rw [τ_F, ← g.F.map_aid]
  exact congrArg _ (Mor.pi_ext fun i => d.tick_nonpos i hs _)

lemma τ_zero (X) : d.τ 0 X = aid X := d.τ_nonpos le_rfl X

lemma τ_add (hs : 0 ≤ s) (ht : 0 ≤ t) (X) :
    d.τ (s+t) X = d.τ s X ≫ₐ d.τ t X := by
  let x := g.F (g.repr X)
  change d.τ _ x = d.τ _ x ≫ₐ d.τ _ x
  dsimp only [x]
  erw [τ_F, τ_F, τ_F, ← g.F.map_seq]
  exact congrArg _ (Mor.pi_ext fun i => d.tick_add i hs ht _)

lemma natural (s : ℝ) (f : Mor X Y) :
    d.τ s X ≫ₐ f = f ≫ₐ d.τ s Y :=
  ((g.descAT fun i => d.tick i s).natural f).symm

lemma natural_apply (s : ℝ) (f : Mor X Y) (x : El X) :
    f (d.τ s X x) = d.τ s Y (f x) := by
  rw [← Mor.seq_apply, natural, Mor.seq_apply]

abbrev worldTau : Tau g.world where
  tau := d.τ
  tau_nonpos := d.τ_nonpos
  tau_add := d.τ_add
  tau_nat s _ _ := d.natural s

instance : Tau d.D where
  tau s X := d.stock.liftMor (d.τ s (d.ι X))
  tau_nonpos hs _ := d.τ_nonpos hs _
  tau_add hs ht _ := d.τ_add hs ht _
  tau_nat s _ _ f := d.natural s (d.ι.map f)

lemma incl_tau (s : ℝ) (X : d.D) :
    d.ι.map (tau s X) = d.τ s (d.ι X) := rfl

variable {d}

lemma Valid.τ_key (hd : d.Valid) (hs : 0 ≤ s) (X : g.sky) :
    d.τ s (g.F X) = g.fuse.map (fun i => (d.key i s).app (X i)) := by
  refine g.map_congr (f := fun i => (d.tick i s).app (X i)) ?_
  filter_upwards [hd.ae] with i hi
  rw [hi.tick_eq hs]

lemma Valid.τ_W (hd : d.Valid) (X) : d.τ d.W X = g.depth X := by
  refine (hd.τ_key hd.pos.le (g.repr X)).trans ?_
  refine g.map_congr (k := fun i => (g.p i).τ.app (g.repr X i)) ?_
  filter_upwards [hd.ae] with i hi
  exact hi.key_W _

lemma Valid.beat_eq (hd : d.Valid) (n : ℕ) (X) :
    beat g.τ n X = d.τ (n*d.W) X := by
  induction n with
  | zero => rw [Pulse.zero, Nat.cast_zero, zero_mul, τ_zero]
  | succ n ih =>
    rw [Pulse.succ, ih, Nat.cast_succ, add_mul, one_mul, add_comm _ d.W,
      d.τ_add hd.pos.le (mul_nonneg (Nat.cast_nonneg _) hd.pos.le), hd.τ_W]

omit [Serre.Available.{0}] in
lemma Valid.exists_mul (hd : d.Valid) (s : ℝ) : ∃ n : ℕ, s ≤ n * d.W :=
  exists_nat_ge (s / d.W) |>.imp (fun _ h => (div_le_iff₀ hd.pos).mp h)

end Dial

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
