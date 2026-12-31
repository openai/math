module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Reed
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Command
import Mathlib.Tactic.Linarith

/-!
# Playing sends one row to another
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

section
variable {C : Ac.{0}} {S : RankPP C} {X : C} (r : Reed S X)

lemma Reed.move {x y w} (rank : rk x = rk y) (n)
    (near : ∀ i, (r.near i).Splits x) (far : ∀ i, (r.far i).Splits w)
    (cone : ∀ i, x ⊓ r.hi i ≤ w ⊔ r.hi (i+1)) :
    rdist (r.play n x) y ≤ 2*(rk (r.dst 0) + rk (r.hi n) + gap w y) := by
  have le : r.play n x ≤ (r.dst 0 ⊔ r.hi n) ⊔ w := by
    rw [← Turn.le_symm]
    apply r.test near (n:=n)
    · intro i h
      rw [Turn.le_symm,r.play_bin h inf_le_right]
      apply le_sup_of_le_right
      let a := x ⊓ r.bin i
      have e : a ≤ w ⊔ (r.far (i+1)).no :=
        (inf_le_inf le_rfl inf_le_left).trans (cone i)
      exact (((r.far _).proj_mono e).trans (by
        rw [Event.proj,sup_assoc,sup_idem]; exact (far _).proj_le))
    · rw [Turn.le_symm,r.play_low n inf_le_right]
      exact le_sup_of_le_left (le_sup_of_le_left inf_le_right)
    · rw [Turn.le_symm,r.play_high inf_le_right]
      exact le_sup_of_le_left (le_sup_of_le_right inf_le_right)

  have e : rdist (r.play n x) y = 2 * gap (r.play n x) y := by
    rw [rdist, gap, gap,Turn.rank,rank,inf_comm,two_mul]
  have add (a b : S.pred X) : rk (a ⊔ b) ≤ rk a + rk b := by
    rw [← rk_sup_add_rk_inf]
    exact le_add_of_nonneg_right (S.rk_nonneg _)
  have h := gap_mono_left le y
  rw [gap_eq ((r.dst 0 ⊔ _) ⊔ w), sup_assoc] at h
  rw [e,gap_eq w]
  linarith [add (r.dst 0) (r.hi n), add (r.dst 0 ⊔ r.hi n) (w ⊔ y)]

end

open ArithmeticIntersections.Packet
variable {P Q : Palette}

abbrev ReedOne (P : Palette) := Reed P.toRankPP Mat.one

namespace Reed

def copyOne (r : ReedOne P) (e : P.Emb Q) : ReedOne Q where
  hi i := e (r.hi i)
  src i := e (r.src i)
  dst i := e (r.dst i)
  left i := (r.left i).map (e.hom _).toBoundedLatticeHom
  right i := (r.right i).map (e.hom _).toBoundedLatticeHom
  step i := e.toHom.mono (r.step i)

def breath (r : ℕ → ReedOne P) (n : ℕ → ℕ) : Command P where
  act i e := ((r i).copyOne e).play (n i)
  natural _ _ f _ := play_map _ f (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) _ _
  central _ _ z hz := fixed _
    (fun _ => Event.Comm.symm_yes (e:=z) ⟨hz _,hz _⟩)
    (fun _ => Event.Comm.symm_yes (e:=z) ⟨hz _,hz _⟩) _

end Reed

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
