module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Loaf
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Carry

/-!
# Carrying two blanks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum

open Finset Filter Dust
open scoped Topology


namespace Road

variable {I : Type} {U : UFrame I} {N : I → Ac.{0}} [∀ i, Tensor (N i)]
variable {P : Settings} {T : Tray} {F : Face}

variable (d : Road U N P T F)
  {X A B C : Tokens} {s : ℕ} {t : Token} {p : Ticket}

def fare (t : Token) (i : I) := P.δ * (d.r i).rate t.pay

lemma fare_pos (t i) : 0 < d.fare t i := mul_pos P.δpos (RateCard.pos ..)

lemma fare_low (k : Rise T F s p t P.R X A C) :
    ∀ᶠ i in U.f, (d.c i).loss ((d.w i).gate (T.base (X ∪ A)) (T.cell C)
      (d.wheel _ i)) ≤ d.fare t i := by
  filter_upwards [d.toll_low (k.base d.cal P.Rpos).panel] with i l
  exact l.trans (mul_le_mul_of_nonneg_right (P.ε_le _) (RateCard.pos ..).le)

private lemma spend {a b f : ℝ} {m n : ℕ} (k : m < n) (p : 0 < f) (h : b ≤ f) :
    a - n*f ≤ (a - m*f) - b := by
  have d := mul_le_mul_of_nonneg_right (show (m:ℝ)+1 ≤ n by exact_mod_cast k) p.le
  linarith

variable [ColKit]

lemma stairs (h : Balloon T F s t P.R X) (a : Stow T s t X A) (b : Stow T s t X B)
    (e : Disjoint A B) :
    ∀ᶠ i in U.f, Carry T (d.w i) (d.c i) (X ∪ A) B (X ∪ (A ∪ B))

      (d.weight X i - ((steps T s A + steps T s B : ℕ) : ℝ) * d.fare t i) := by
  induction hn : steps T s A + steps T s B using Nat.strong_induction_on
      generalizing A B with
  | h n ih =>
   have u := union_subset h.valid (union_subset a.valid b.valid)
   rcases chop_two a.toBlank b.toBlank T s with ⟨rfl,rfl⟩ | ⟨p,C,k,c⟩ | ⟨p,C,k,c⟩
   · simp only [union_empty]
     filter_upwards [d.stock] with i g
     exact Tall.mono (g.carry_empty d.names h.valid h.plain)
       (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (d.fare_pos ..).le))
   · have r := a.sdiff k.sub k.blank
     have f := e.mono_left (sdiff_subset (t:=C))
     have l : steps T s (A \ C) + steps T s B < n := by rw [←hn]; gcongr; exact k.drop
     have w : Rise T F s p t P.R X ((A \ C) ∪ B) C :=
       ⟨h, r.union b f, a.sub k.sub k.blank, k.early.cap.union c,k.peel,
         disjoint_union_left.mpr ⟨sdiff_disjoint,e.symm.mono_right k.sub⟩⟩
     filter_upwards [d.stock, ih _ l r b f rfl,d.fare_low w,
         d.wheel_rotor (T.cell C)] with i g j m v
     refine Tall.mono (g.carry_left d.names ?_ ⟨w.dis,?_⟩ ?_ u _ v.rank j)
       (spend l (d.fare_pos ..) m)
     · exact ⟨disjoint_union_left.mpr ⟨b.disj,f⟩,union_assoc ..⟩

     · rw [union_assoc, union_assoc (A \ C),union_comm B,← union_assoc (A \ C),
         sdiff_union_of_subset k.sub]
     · exact ⟨disjoint_union_left.mpr ⟨w.pay.disj,sdiff_disjoint⟩,
         by rw [union_assoc,sdiff_union_of_subset k.sub]⟩
   · have r := b.sdiff k.sub k.blank
     have f := e.mono_right (sdiff_subset (t:=C))
     have l : steps T s A + steps T s (B \ C) < n := by rw [←hn]; gcongr; exact k.drop
     have w : Rise T F s p t P.R X (A ∪ (B \ C)) C :=
       ⟨h,a.union r f, b.sub k.sub k.blank,c.union k.early.cap,k.peel,
         disjoint_union_left.mpr ⟨e.mono_right k.sub,sdiff_disjoint⟩⟩
     filter_upwards [d.stock, ih _ l a r f rfl,d.fare_low w,
         d.wheel_rotor (T.cell C)] with i g j m v
     refine Tall.mono (g.carry_right d.names ?_ ⟨w.dis,?_⟩ ?_ u _ v.rank j)
       (spend l (d.fare_pos ..) m)
     · exact ⟨disjoint_union_left.mpr ⟨r.disj,f⟩,union_assoc ..⟩
     · rw [union_assoc,union_assoc,sdiff_union_of_subset k.sub]
     · exact ⟨sdiff_disjoint,sdiff_union_of_subset k.sub⟩

variable [Couple]

lemma blank_high (h : Balloon T F s t P.R X)
    (a : Stow T s t X A) (b : Stow T s t X B)
    (e : Disjoint A B) :
    ∀ᶠ i in U.f, High (d.c i) ((d.b i).mul (X ∪ A) B (X ∪ A ∪ B))
      (((3*T.card + 1) * P.δ) * (d.r i).rate t.pay) := by
  filter_upwards [d.stock,d.upper h a,d.stairs h a b e] with i g z l
  rw [high_tall g.workshop.toMeter,union_assoc]
  refine (Tall.unpost g.workshop.toMeter l).mono ?_
  have v : ((steps T s A + steps T s B : ℕ) : ℝ) ≤ T.card + (T.card:ℝ) := by
    exact_mod_cast Nat.add_le_add (steps_le _ d.names a.valid) (steps_le _ d.names b.valid)
  have w := mul_le_mul_of_nonneg_right v (d.fare_pos t i).le
  unfold fare weight at *
  linarith

lemma blank_close (h : Balloon T F s t P.R X) (a : Stow T s t X A) :
    ∀ᶠ i in U.f, |d.weight (X ∪ A) i - d.weight X i| ≤
      (((3*T.card + 1) * P.δ) * (d.r i).rate t.pay) := by
  filter_upwards [d.stock,d.upper h a,
    d.blank_high h (Stow.empty ..) a (disjoint_empty_left _)] with i g l k
  rw [union_empty,high_tall g.workshop.toMeter] at k
  rw [abs_le]
  constructor
  · have w := k.rank g.workshop.toMeter
    unfold weight
    linarith
  · refine l.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ P.δpos.le) (RateCard.pos ..).le)
    linarith

end Road


end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum
