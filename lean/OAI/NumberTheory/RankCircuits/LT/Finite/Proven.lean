module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Exit
public import OAI.NumberTheory.RankCircuits.LT.Finite.Cocenter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Flight
open GL2 Amp

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (t : Flight K L) {p : Nat.Primes} (good : Good L p)
    {v : Spot K (some p)} {w : Spot L (some p)}
    (h : w.under t.i = v) (hs : ¬ t.Split v)

include good h hs

lemma match_CS (n : ℕ) (hn : 0 < n) :
    t.Matches (w.CS 1 n) (v.CS t.d n) := by
  have cycu (A B : Amp (GL2 (Ade L))) (e : A.push (Ade.mapG t.job) = A) :
      (A*B).push t.castUp = (B*A).push t.castUp := by
    rw [push_rotate t.continuous_castUp (Ade.continuous_mapG _) t.castUp_mul, e]
  have cycd := push_cyclic t.continuous_castDown t.castDown_mul
  have u := t.nonsplit_job h hs
  unfold Matches
  refine Eq.trans
    (w.reel good (pushLinear t.castUp).toAddMonoidHom
      (fun x => cycu _ x (Spot.eK_auto _ u)) (fun x => cycu _ x (Spot.U_auto _ u)) _ _).symm
    (Eq.trans (t.match_CI good h hs n hn) ?_)
  exact v.reel (good.under t.i) (pushLinear t.castDown).toAddMonoidHom (cycd _) (cycd _) _ _

theorem finite_pair : t.FinitePair v w where
  eK := t.eK_inert good h hs
  CI := t.match_CI good h hs
  CS := t.match_CS good h hs
  escapeUp := t.escape_up good h hs
  escapeDown := t.escape_down h hs

end Flight

theorem finiteLaw : FiniteLaw where
  pair t _ good _ _ h hs := t.finite_pair good h hs

end OAI.NumberTheory.RankCircuits.LT
