module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Prize
public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Vectors
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Burn
import OAI.NumberTheory.Langlands.LatticeModifications.Modify

/-! # Transfer along an equivariant display -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.CategoryTheory GhostSystem.Lat Hasse Hasse.Action

variable {p n b D : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n} (T : IntegralRelPic p k)
  (F : Action s 1) {Q : Action s D} {M : s.Lat} {σ : Sig b n}

open Finset

private lemma tel {A : Type*} [AddCommGroup A] {n : ℕ} (f : Fin (n+1) → A) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  rw [sum_sub_distrib, sub_eq_sub_iff_add_eq_add, add_comm, ← Fin.sum_univ_succ,
    Fin.sum_univ_castSucc, add_comm]

variable [PerfectLocal p X] [PerfectLocal p G.arr] (z : Q.Display M σ)

private lemma stamp (i j) :
    (z.stamp i j).line.cls =
      T.get (z.U i j) (Q.rail M j.succ) -
      T.get (z.C i j.castSucc) (z.C i j.succ) := by
  rw [T.down (z.C_step i j), T.down (z.U_step i j), sub_eq_neg_add]
  rfl

variable [IntegralRelPicAPI p k] (h : M.Near (F.back M)) (kq : Q.Margin M b)
  (sq : F.back (Q.back M) = Q.back (F.back M))

def gap (i) := prize T F (z.R i) - prize T F M

include h

private lemma output (i j) :
    p^D • ((p-1) • T.get (z.U i j) (Q.rail M j.succ)) =
      -gap T F z (σ.go i j) := by
  have e : Q.rail M j.succ =
      (Q.back (M.shrink 1)).shrink (j.val - (b : ℤ)) :=
    GhostSystem.Lat.ext fun _ _ x => ((Q.pair M x).lift_floor j).symm
  have l := (z.R_step (σ.go i j)).near
  rw [e, Display.U, T.shrink (Q.back_near l), smul_comm, back _ _ l,
      change_prize T F (rebase F h ((near_shrink ..).trans l.symm)) l,
      prize_shrink _ _ h, gap, neg_sub]

private lemma ends : gap T F z ⊤ = 0 ∧ gap T F z ⊥ = 0 := by
  have d := z.R_step ⊥
  rw [σ.rank_bot] at d
  have bot : z.R ⊥ = M.shrink 1 :=
    GhostSystem.Lat.ext fun _ _ x => Lat.down_zero.mp (d x)
  simp [gap, z.R_top, bot, prize_shrink _ _ h]

include kq sq

private lemma sources (i) :
    p^D • (∑ j : Fin (2*b), (p-1) • T.get (z.C i j.castSucc) (z.C i j.succ)) =
      prize T F M - p^D • prize T F (z.R i) := by
  simp_rw [fun j => change_prize T F (rebase F h (z.C_near i _)) (z.C_step i j).near]
  rw [tel (fun j => prize T F (z.C i j)), z.C_zero, z.C_last, rail,
      prize_shrink _ _ (rebase F h kq.near), smul_sub, prize_back _ _ h sq]

lemma relay (i) :
    (∑ j, (p^D*(p-1)) • (z.stamp i j).line.cls) =
      debt (p^D) (gap T F z) i + (p^D-1) • prize T F M := by
  simp only [stamp T, mul_smul, smul_sub, output T F z h, sum_sub_distrib, sum_neg_distrib]
  rw [← smul_sum, sources _ _ _ h kq sq, debt]
  unfold gap
  rw [smul_sub, sub_nsmul _ (one_le_pow₀ (Fact.out : p.Prime).one_lt.le), one_smul]
  abel

lemma earned (hq : 1 < p^D) (w : Loads σ (p^D)) :
    (∑ i, w.v i • ∑ j, (p^D*(p-1)) • (z.stamp i j).line.cls) =
      (2*exponent (p^D) n) • prize T F M := by
  obtain ⟨top, bot⟩ := ends T F z h
  simp_rw [relay T F z h kq sq, smul_add]
  rw [sum_add_distrib, w.cancel _ top bot, zero_add, ← sum_smul,
      w.mass, ← mul_smul, exponent_eq hq, mul_assoc, mul_comm _ (p^D-1)]

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
