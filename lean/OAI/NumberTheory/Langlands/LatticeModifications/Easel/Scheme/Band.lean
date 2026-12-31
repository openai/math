module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Pace
public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Fee

/-!
# Coarse design bounds and grain scale
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

/-- A coarse width bound even on full inventories. -/
def roof (S : Scheme) (A : Tokens) : ℝ := S.fan.val + 3 * A.card

lemma roof_pos (S : Scheme) (A) : 0 < S.roof A := by unfold roof; positivity

lemma one_fan (S : Scheme) : (1 : ℝ) ≤ S.fan.val := by exact_mod_cast (Nat.succ_le_of_lt S.fan.2)

set_option backward.isDefEq.respectTransparency.types false in
lemma grain_bound {Y} (k : Y ∈ S.dust d A) :
    S.tune.width Y ≤ S.fan.val * crumb d 1 := by
  obtain ⟨t,_,m⟩ := mem_biUnion.mp k
  obtain ⟨i,f,rfl⟩ := mem_image.mp m
  have u : S.width _ = _ := Brush.grain_width (S.valid (dials d) t) i
  rw [tune]
  dsimp only
  rw [u,Rat.cast_mul,Rat.cast_natCast]
  cases e : t.kind with
  | mark | step => simp [brush,e] at f
  | dust =>
    rw [brush]; simp only [e]
    split
    · exact mul_le_mul_of_nonneg_left (z_le d) (by change 0 ≤ (S.fan.val : ℝ); positivity)
    · simp only [oldDust]
      simpa [crumb_eq,dials] using
        mul_le_mul_of_nonneg_right S.one_fan (crumb_pos d 1).le

private lemma foot_bound (S : Scheme) (h : Dials) (t : Token) :
    (S.brush h t).p.foot ≤ 3 := by
  have b : h.beta ≤ 1 :=
    inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  have z : h.z ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast (Nat.succ_le_of_lt h.M_pos))
  have g : (1 : ℚ) ≤ 3 := by norm_num
  cases e : t.kind with
  | step =>
    simp [brush,e,Pigment.foot,Dials.step]
    split
    · exact (mesh_le_one _).trans g
    · linarith [h.enlarged_hi,mesh_le_one h.n]
  | dust =>
    rw [brush]; simp only [e]; split
    · rw [literal_foot]; exact g
    · rw [old_foot]; exact b.trans g
  | mark =>
    simp [brush,e,Pigment.foot]
    split
    · exact z.trans g
    · exact le_trans (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le
        (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_left (by positivity)))) g

lemma base_bound (a : A ⊆ B) : (S.width (S.base d A) : ℝ) ≤ S.roof B := by
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [width,base_width,Rat.cast_sum,mul_comm,←nsmul_eq_mul]
  calc
    _ ≤ ∑ _ ∈ A, (3 : ℝ) := sum_le_sum fun _ _ => by exact_mod_cast foot_bound ..
    _ ≤ _ := by rw [sum_const]; exact nsmul_le_nsmul_left (by positivity) (card_le_card a)

/-- Tiny enough for gates at all sizes. -/
def Fine (S : Scheme) (d : Draft) (T : Tray) (t : Tune) (e : ℝ) :=
  let r := S.roof T.kit.tokens
  S.fan.val * crumb d 1 ≤ min r (t.grain r e (dials d).beta)

open Filter in
lemma Choir.fine
    {I : Type} {U : UFrame I} {D : Deck U} {t : Tempo U} (h : S.Choir D t)
    (w : Tune) {e} (p : 0 < e) :
    ∀ᶠ i in U.f, S.Fine (t.design.seq i) (D.tray i) w e := by
  have k := diagonal h.valid_tempo.design 1
    (fun n _ b z => let r := S.roof (lots D n); S.fan.val * z ≤ min r (w.grain r e b))
    (fun n _ => ⟨1,one_pos,fun b bp _ => by
      have r := S.roof_pos (lots D n)
      have m := lt_min r (w.pos _ _ _ r p bp).1
      exact ⟨_,div_pos m (by positivity),fun _ z => (le_div_iff₀' (by positivity)).mp z⟩⟩)
  filter_upwards [k] with i g
  rw [← h.inventory i] at g
  exact g

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
