module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-! # Width clearance for booths -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Clearance Mandate Wall Peak PIT Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Rees
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
  {D : Domain S.clock} {ps : PriceSheet D} {tc : TariffCard}
  {I : Type} {M : Machine I}

structure Satin (L : Layout P) (ps : PriceSheet D) (tc : TariffCard) : Prop
    extends Silk P ps tc where
  price : L.C = tc.C
  hubX : D.σ ≤ L.wx P.i
  hubY : D.σ ≤ L.wy P.j

variable {R : Roster} {Z : Wall.Shape R}
  {X Y : Pod Z M} {v : Arena Z M}

structure Fitted (L : Layout P) (c : Duo X Y v) : Prop where
  arena : v.F = P.F
  hx : X.F.extend X.H = P.X.extend L.hx
  hy : Y.F.extend Y.H = P.Y.extend L.hy
  price : c.C = L.C
  left : X.P.ledger.Valid
  right : Y.P.ledger.Valid

variable {L : Layout P} {c : Duo X Y v} {h : ℚ}

theorem Satin.velvet (s : Satin L ps tc) (g : Fitted L c)
    (j : Window h) (a : Bracket X Y) (ha : Bracket.Open c h a) :
    Velvet P tc (a.left.width + a.right.width) j := by
  have hw : ((tc.C + 1) * h) • (P.X.extend L.hx + P.Y.extend L.hy) ≤
      a.left.width + a.right.width := by
    rw [← s.price,← g.price, ← g.hx, ← g.hy,smul_add]
    exact add_le_add (sub_nonneg.mp (g.left.live_nonneg ha.left))
      (sub_nonneg.mp (g.right.live_nonneg ha.right))
  have hj : 0 < ((j : ℚ) : ℝ) := by exact_mod_cast j.property.1
  have hj' : ((j : ℚ) : ℝ) ≤ h := by exact_mod_cast j.property.2
  have bound i (hi : D.σ ≤ (((P.X.extend L.hx + P.Y.extend L.hy) i : ℚ) : ℝ)) :
      2 * (tc.g * ((j : ℚ) : ℝ)) ≤ (a.left.width + a.right.width) i := by
    apply le_trans _ (Rat.cast_le.mpr (hw i))
    have hC : (0:ℝ) < tc.C := by exact_mod_cast s.offers.C_pos
    have hg : (0:ℝ) < tc.g := by exact_mod_cast s.offers.g_pos
    have hσ : 0 < D.σ :=
      pos_of_mul_pos_right ((mul_pos (by norm_num) hg).trans s.offers.wide) hC.le
    have hh := hj.trans_le hj'
    rw [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,Rat.cast_mul,Rat.cast_add,
      Rat.cast_one,← mul_assoc]
    apply le_trans (mul_le_mul_of_nonneg_right s.offers.wide.le hj.le)
    rw [mul_right_comm]
    gcongr
    simp
  refine ⟨g.arena ▸ ha.swarm.white,hj,bound _ ?_,bound _ ?_⟩
  · rw [Pi.add_apply,Face.extend_val, Face.extend_apply,dite_eq_right
      (Finset.disjoint_left.mp s.good.disjoint P.i.property),add_zero]
    exact s.hubX
  · rw [Pi.add_apply,P.Y.extend_val, Face.extend_apply,dite_eq_right
      (Finset.disjoint_right.mp s.good.disjoint P.j.property),zero_add]
    exact s.hubY

theorem Satin.red (g : P.Good) (r : L.Red D) (h : ps.Good) (o : ps.Offers tc)
    (hc : L.C = tc.C) : Satin L ps tc :=
  ⟨⟨g,r.blue,r.colors,h,o⟩,hc,r.left.base _,r.right.base _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
