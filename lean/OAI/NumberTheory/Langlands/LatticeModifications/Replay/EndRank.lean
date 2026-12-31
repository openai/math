module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Regular
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Move
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.Mass

/-! # Final rank computations -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

open Limits

/-- A discrepancy killed by passage through a small cone
has rank bounded by its mass. -/
lemma Remainder.rk_bound {D : TriCat.{0}} (Q : Price D) {X Y Z : D} {η : ℝ}
    {f g : X ⟶ Y} {b : Y ⟶ Z} (rem : Remainder b (fun W => Q.mass W ≤ η))
    (comm : f ≫ b = g ≫ b) (a : ℝ) : Q.rk a (f-g) ≤ η := by
  obtain ⟨W,_,t,m⟩ := rem
  obtain ⟨_,s⟩ := D.exists_loop W
  obtain ⟨_,t'⟩ := t.rot' s
  obtain ⟨i,e⟩ := t'.lift (show (f-g) ≫ b = 0 by rw [Preadditive.sub_comp,comm,sub_self])
  rw [← e]
  exact (Q.rk_comp_le_right ..).trans ((Q.rk_le_source ..).trans ((Q.r_le_mass ..).trans
    ((Q.mass_susp s).symm.le.trans m)))

variable {R : Route} {C δ ε μ : ℝ} {E : R.EdgeAt 0}

lemma Runs.presentRank (r : Runs R 0 E C δ) (sm : Small ε) (d : δ ≤ 1/65536)
    {F U M V H : (R.X 1).Act}
    {p : F ⟶ U} {c : U ⟶ M} {u : V ⟶ F} {v : F ⟶ H}
    (q : (R.X 1).Act.tri p c) (k : (R.X 1).Act.tri u v)
    (mist : Mist (R.Q 1) ε μ H) :
    let Q := R.Q 0
    Q.r R.f (E.S.obj U) ≤ Q.rk R.f (E.S.map (u ≫ p)) + Q.rk R.f (E.S.map c) + 2*μ := by
  intro Q
  have l : Q.r R.f (E.S.obj H) ≤ 2*μ := by
    obtain ⟨Y, Z, t, hi, m⟩ := mist
    apply (Q.r_triangle _ (t.map r.exactS)).trans
    have a : Q.r R.f (E.S.obj Y) = 0 := by
      apply Q.r_ge
      intro p e
      apply (r.glove.phase 0 (Nat.zero_le _)).ge hi
      unfold Route.f at e
      unfold wid
      linarith [sm.2,R.base_high]
    rw [a, zero_add]
    exact (Q.r_le_mass ..).trans
      (r.glove.mass_le (by linarith) (k := 0) (Nat.zero_le _) m)
  have y := (Q.rk_le_target R.f (E.S.map v)).trans l
  rw [E.S.map_comp]
  linarith only [y, Q.rk_add R.f (r.exactS q), Q.rk_add R.f (r.exactS k),
    Q.rk_le_comp_add R.f (E.S.map u) (E.S.map p)]

lemma Runs.entryRank (r : Runs R 0 E C δ) (sm : Small ε) (d : δ ≤ 1/65536)
    {X M} {v : X ⟶ M} (h : Remainder v ((R.Q 1).Low (R.base + 1 + ε))) :
    (R.Q 0).rk R.f (E.S.map v) = (R.Q 0).r R.f (E.S.obj X) := by
  obtain ⟨_, _, t, l⟩ := h
  exact (R.Q 0).rk_mono_of_low (r.exactS t) (r.glove.low l (by unfold Route.f; linarith [sm.2]))

lemma Runs.boundaryRank (r : Runs R 0 E C δ) (sm : Small ε) (d : δ ≤ 1/65536)
    {F A W} {u : F ⟶ A} {v : A ⟶ W}
    (t : (R.X 1).Act.tri u v) (l : (R.Q 1).Low (-1 + wid ε) F) :
    (R.Q 0).rk R.f (E.S.map v) = (R.Q 0).r R.f (E.S.obj A) := by
  obtain ⟨_, s⟩ := (R.X 0).Act.exists_susp (E.S.obj F)
  obtain ⟨_, t'⟩ := (r.exactS t).rot s
  apply (R.Q 0).rk_mono_of_low t'
  rw [(R.Q 0).low_susp s]
  exact r.glove.low l (by unfold Route.f wid; linarith [sm.2, R.base_low])

lemma shortFee {port : Port (R.X 0)} {J Y} {h : ℝ} (s : (R.X 0).Act.susp J Y)
    (last : OnTrack R.G port 0 (0-1) ε h Y) :
    (R.Q 0).mass ((R.Q 0).lower (-1/1024) J) ≤ ε := by
  rw [← (R.Q 0).mass_susp ((R.Q 0).lower_susp s _),
      show (-1:ℝ)/1024 + 1 = cutoff (0-1) by unfold cutoff; norm_num]
  exact last.tail

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
