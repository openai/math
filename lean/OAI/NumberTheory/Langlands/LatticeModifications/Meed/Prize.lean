module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralRelPic.Rate
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Display

/-! # Prizes of states -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.CategoryTheory GhostSystem.Lat Hasse Hasse.Action

variable {p n b D : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n} (T : IntegralRelPic p k)
  (F : Action s 1) {Q : Action s D} {M : s.Lat} {σ : Sig b n}

/-- Class of ℒ(R) from negative action data. -/
def prize (R : s.Lat) := p • T.get (F.back R) R

variable [PerfectLocal p X] [PerfectLocal p G.arr]

lemma prize_pull {Y : Space k} {H : GD Y} [PerfectLocal p Y] [PerfectLocal p H.arr]
    (h : M.Near (F.back M)) {f : Y ⟶ X} (u : H.Map G f) :
    EPic.pull u (prize T F M) = prize T (F.pull u) (M.pull u) := by
  rw [prize, map_nsmul, T.pull h.symm u]; rfl

variable [IntegralRelPicAPI p k]

lemma back (Q : Action s D) {L : s.Lat} (h : L.Near M) :
    p^D • T.get (Q.back L) (Q.back M) = T.get L M := by
  have e (L : s.Lat) : Q.back L = (L.fr (-(D:ℤ))).gauge Q.gaugeT := rfl
  rw [e, e, T.gauge (h.fr _), T.negFr h]

lemma back1 {L : s.Lat} (h : L.Near M) :
    p • T.get (F.back L) (F.back M) = T.get L M := by simpa using back T F h

lemma prize_back (h : M.Near (F.back M))
    (e : F.back (Q.back M) = Q.back (F.back M)) :
    p^D • prize T F (Q.back M) = prize T F M := by
  rw [prize, e, smul_comm, back _ _ h.symm]; rfl

omit [IntegralRelPicAPI p k] [PerfectLocal p X] [PerfectLocal p G.arr] [PerfectRing k p] in
lemma rebase (h : M.Near (F.back M)) {L : s.Lat} (l : M.Near L) :
    L.Near (F.back L) :=
  l.symm.trans (h.trans (F.back_near l))

lemma prize_shrink (h : M.Near (F.back M)) (i : ℤ) :
    prize T F (M.shrink i) = prize T F M := by
  rw [prize, F.back_shrink, T.shrink h.symm]; rfl

lemma change_prize (h : M.Near (F.back M)) {L : s.Lat} (l : M.Near L) :
    (p-1) • T.get M L = prize T F L - prize T F M := by
  have sq := (T.add h.symm l).trans ((T.add (F.back_near l) (rebase F h l).symm).symm)
  rw [sub_nsmul _ (Fact.out : p.Prime).one_lt.le, one_smul, ← sub_eq_add_neg,
    sub_eq_sub_iff_add_eq_add,
    add_comm, prize, ← smul_add, sq, smul_add, back1 T F l]
  exact add_comm ..

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
