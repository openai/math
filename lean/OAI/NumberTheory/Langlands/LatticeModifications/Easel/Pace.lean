module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Reserve
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Calendar

/-!
# Unary pace
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


open Vacuum Filter Finset
open scoped Topology

variable {I : Type} {U : UFrame I} {D E : Deck U} {t : Tempo U}

lemma z_le (d : Draft) : ((dials d).z : ℝ) ≤ crumb d 1 := by
  rw [Dials.z,Rat.cast_inv,Rat.cast_natCast,crumb_eq]
  exact inv_anti₀ (by exact_mod_cast count_pos d 1)
    (by exact_mod_cast (Nat.lt_two_pow_self (n := d.count 1)).le)

lemma wob_small {d : Design U} (v : d.Valid) (f : ℕ → ℝ) (p : ∀ n, 0 < f n) :
    ∀ᶠ i in U.f, ((dials (d.seq i)).wob : ℝ) < f (d.seq i).n := by
  have s := diagonal v 1 (fun n _ b g => b + g < f n) (by
    intro n _
    have r := p n
    have : 0 < f n / 4 := by positivity
    exact ⟨_,this,fun _ _ _ => ⟨_,this,by intros; linarith⟩⟩)
  filter_upwards [s] with i e
  rw [Dials.wob,Rat.cast_add]
  exact lt_of_le_of_lt (add_le_add le_rfl (z_le _)) e

def lots (D : Deck U) (n : ℕ) : Tokens :=
  D.biUnion fun p => Lane.tokens ⟨n,p.name,p.shape⟩

namespace Scheme.Choir

variable {S : Scheme} (h : S.Choir D t)
include h

lemma inventory (i) : (D.kit i).tokens = lots D (t.design.seq i).n := by
  simp only [Deck.kit,Tray.kit,Deck.tray,image_biUnion]
  refine biUnion_congr rfl ?_
  intro p k
  rw [← h.tempo _ k]; rfl

lemma lot_wob (f : ℕ → ℝ) (p : ∀ n, 0 < f n) :
    ∀ᶠ i in U.f, (D.kit i).tokens.card * ((dials (t.design.seq i)).wob : ℝ) <
      f (t.design.seq i).n := by
  filter_upwards [wob_small h.valid_tempo.design (fun n => f n / ((lots D n).card + 1))
    (fun n => div_pos (p n) (by positivity))] with i e
  rw [lt_div_iff₀' (by positivity),← h.inventory,add_mul,one_mul] at e
  exact lt_of_le_of_lt (le_add_of_nonneg_right (Rat.cast_nonneg.mpr (Dials.wob_pos _).le)) e

lemma lot_drift :
    Tendsto (fun i => (D.kit i).tokens.card * ((dials (t.design.seq i)).drift : ℝ)) U.f
      (𝓝 0) := by
  have w : Tendsto (fun i => (D.kit i).tokens.card * ((dials (t.design.seq i)).wob : ℝ)) U.f
      (𝓝 0) := by
    exact tendsto_order.2
      ⟨fun _ e => Eventually.of_forall fun _ => lt_of_lt_of_le e (mul_nonneg (by positivity)
          (Rat.cast_nonneg.mpr (Dials.wob_pos _).le)),
       fun _ e => h.lot_wob (fun _ => _) (fun _ => e)⟩
  have z := w.add h.valid.slack
  rw [add_zero] at z
  apply z.congr'
  filter_upwards [h.legible] with i g
  have s : (D.kit i).tokens.slack = (D.kit i).tokens.card * thin (t.design.seq i).n := by
    rw [Tokens.slack,← nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun _ m => by rw [g.n m]
  rw [s,Rat.cast_mul,Rat.cast_natCast,Dials.drift,Rat.cast_add,←mul_add]
  rfl

end Scheme.Choir
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
