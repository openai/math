module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Candle
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerSlow
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Lighting horizontal candles

Horizontal presses are paid on fixed subdivisions. Make this into candles
on slow rays from the brand at the mesh fee, using batch-marked chips when
the fee isn't zero.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Filter

variable {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}
variable {a : ℚ} {b d : ℕ} {D : Duplex p ℚ} {punch : Brand M} {x : Qty} {c : ℚ}

lemma Live.scale {F : Face} {t : ℚ} (h : Live F a x c) (ht : 0 < t) :
    Live F a (t • x) (t * c) where
  white := {
    supports := fun i hi => by simp [h.white.supports i hi]
    nonneg := fun i => mul_nonneg ht.le (h.white.nonneg i)
    positive := fun r hr => by
      obtain ⟨i,hi⟩ := h.white.positive r hr
      exact ⟨i,mul_pos ht hi⟩
  }
  nonneg := mul_nonneg ht.le h.nonneg
  le := by
    apply (mul_le_mul_of_nonneg_left h.le ht.le).trans
    simp [cap, ← Finset.mul_sum, mul_left_comm]

@[instance_reducible]
def pace (x : Qty) (c : ℚ) : ℚ →+ Entry I ℚ where
  toFun t := ⟨t • x,fun _ => t • x,t * c⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp [add_mul]

@[instance_reducible]
def chandler (punch : Brand M) (d b : ℕ) (x : Qty) (c : ℚ) : Forge M where
  n := d
  x := x
  mark := if 0 < c then some b else none
  allow i k _ := punch i (mesh k * c)

lemma chandler_axis (h : Live s.F a x c) :
    (chandler punch d b x c).Axis s (pace x c) :=
  ⟨h.white.nonneg, h.white.supports, one_smul ℚ _, funext fun _ => one_smul ℚ _⟩

lemma chandler_early (h : b < s.batch) :
    (chandler punch d b x c).Early s := by
  rintro b' e
  change (if 0 < c then some b else none) = some b' at e
  split at e <;> cases e
  exact h

lemma Mints.chandler_stock (h : Mints s punch) (E k) :
    (chandler punch d b x c).Stock s (Guard.any M) E k := by
  filter_upwards [h] with i hi _ A hA
  obtain ⟨v,hv,r⟩ := hi (mesh (k i) * c) A hA.legal hA.fits hA.plain
  exact ⟨v,r, trivial,hv⟩

lemma Mints.chandler_stocks [s.U.CI] (h : Mints s punch) :
    (chandler punch d b x c).Stocks s (Guard.any M) := by
  obtain ⟨k,hk⟩ := UFrame.CI.exists_tendsto s.U
  exact fun _ _ => ⟨k,hk,fun _ _ _ => h.chandler_stock ..⟩

lemma Pledge.candles [s.U.CI] (h : Pledge s b punch d a D)
    (hs : s.Adjusted) (peer : D.Peer s (head s.F a)) (live : Live s.F a x c) :
    (chandler punch d b x c).Candles s D (head s.F a) (pace x c) := by
  apply Forge.candles_of_walks hs peer h.rates
  intro R _ t ht
  filter_upwards [eventually_ge_atTop t.den] with k hk Y E f setup presses
  have e : (count k t : ℚ) * mesh k = t := (Aligned.den hk).floor ht.le
  have pos : 0 < count k t := by
    have : 0 < (count k t : ℚ) :=
      pos_of_mul_pos_left (e.symm ▸ ht) (mesh_pos k).le
    exact_mod_cast this
  change WalksFee _ _ _ (t • x) (t * c) _
  rw [← e, mul_smul, mul_assoc, Nat.cast_smul_eq_nsmul, ← nsmul_eq_mul]
  apply h.pitch (count k t) _ _ pos (live.scale (mesh_pos k))
  refine ⟨?_,setup.disj,setup.usage.spare.roleSpare⟩
  filter_upwards [presses] with i hi
  apply hi.mono
  rintro _ A v ⟨_,chip,r,ok⟩
  refine ⟨chip.legal,chip.fits,chip.plain,chip.width,fun h => chip.batch ?_,r,ok⟩
  exact ite_eq_left (pos_of_mul_pos_right h (mesh_pos k).le)

end OAI.NumberTheory.Langlands.LatticeModifications.XP
