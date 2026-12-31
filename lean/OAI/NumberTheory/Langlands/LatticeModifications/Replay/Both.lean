module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.State
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Positive
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Move
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Regular
import OAI.NumberTheory.Langlands.Price.Mass

/-! # Finishing the long sweep and turning to short -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {R : Route} {s : Show R} {C : ℝ}

private lemma loopMist {D : TriCat.{0}} {H E : D} (P : Price D) (s : D.susp H E)
    {ε μ : ℝ} (ep : 0 ≤ ε)
    (h : P.mass (P.lower (cutoff (-2)) E) ≤ μ) : Mist P ε μ H := by
  let p : ℝ := 1 - 1/1024
  rw [show cutoff (-2) = p + 1 by unfold cutoff p; norm_num,
    P.mass_susp (P.lower_susp s p)] at h
  have c := P.cut p H
  exact ⟨_,_,c.ext, P.high_ge
    (P.high_mono c.high (by dsimp [wid,p]; linarith)), h⟩

private lemma turns (sig : Signals s) (p : Program s C) (re : Detect.Signal.Reseed) :
    Ready s True 2 (1/2/C) (turn R.G) := by
  intro ε sm μ mp
  let i := turn R.G
  have lo : 0 < i := by dsimp [i,turn]; omega
  have hi : i+1 < dawn R.G := by unfold dawn i; omega
  obtain ⟨e,se,g⟩ := p.fits lo (by omega) (ε := min ε μ)
    ⟨lt_min sm.1 mp,(min_le_left ..).trans sm.2⟩
  obtain ⟨d,sd,f⟩ := p.fits (by omega) hi se
  obtain ⟨w,wp,h⟩ := positiveLong sig p re d sd
  obtain ⟨E,δ,K,r,k,v⟩ := f w wp
  obtain ⟨E',δ',K',r',k',v'⟩ := g K k.work
  have cost := k'.cost.trans (min_le_left ..)
  have le : e + δ' ≤ ε := by linarith only [cost,k'.pos]
  obtain ⟨_,_,freq⟩ := h 1 zero_lt_one
  refine ⟨(E'.S.obj '' stock R _ E K, stock R i E' K'),
    (freq.and_eventually (v.and v')).mono ?_⟩
  rintro t ⟨⟨X,x,hx,D,u,rad,_⟩,⟨_,a⟩,_,a'⟩
  obtain ⟨_,hy,_⟩ := hx.send (by norm_num) (sd.2.trans (by norm_num))
    k.pos.le k.cost r.exactS r.glove a
  obtain ⟨_,hz,_⟩ := hy.send (by norm_num) (se.2.trans (by norm_num))
    k'.pos.le cost r'.exactS r'.glove a'
  obtain ⟨A,_,aq,m,_,D',_,att,bud⟩ := k.attach rad.budget
  obtain ⟨B,_,bq,n,_,D'',_,att',last⟩ := k'.attach bud
  refine ⟨_,_,hz,fun _ => ⟨_, E'.S.map (E.S.map u), ?_, ?_⟩⟩
  · refine ⟨(r.stocked (n := i) (by omega) K se.1.le).move r'.glove le (turn_le _),
      r'.stocked le_rfl K' sm.1.le, ?_⟩
    rw [Int.cast_zero, neg_zero] at aq
    obtain ⟨B₀,o⟩ := (R.X (i+1)).Coef.exists_loop B
    have pure := (band_susp (R.X (i+1)).Q o 0 0).mp
      (by norm_num at bq ⊢; exact bq)
    have n₀ := ((R.X (i+1)).Q.mass_susp o).symm.le.trans n
    obtain ⟨F,lo⟩ := (R.X (i+1)).Act.exists_loop D'
    obtain ⟨H,lo'⟩ := (R.X i).Act.exists_loop D''
    exact ⟨_, ⟨_,⟨A,⟨aq,m⟩,rfl⟩,rfl⟩, _, ⟨B₀,⟨pure,n₀⟩,rfl⟩, _,H,
      (att.ext.rot' lo).map r'.exactS,
      ((o.map r'.exactL).ext_iff (lo.map r'.exactS) lo').mp att'.ext,
      loopMist _ lo' sm.1.le (last.tail.trans (min_le_right ..)),
      loopMist _ lo' sm.1.le (last.gap_tail.trans (min_le_right ..))⟩
  · obtain ⟨_,_,v₀,l,_⟩ := rad.bound
    refine ⟨_,_,r'.exactS (r.exactS v₀), r'.glove.low (r.glove.low l le_rfl) ?_⟩
    unfold wid
    push_cast
    linarith only [le,k.cost,k.pos,R.base_low]

lemma positive (sig : Signals s) (p : Program s C) (re : Detect.Signal.Reseed) :
    Vaulted s True 4 (1/2/C/C) 1 0 :=
  positiveShort sig p re (turns sig p re)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
