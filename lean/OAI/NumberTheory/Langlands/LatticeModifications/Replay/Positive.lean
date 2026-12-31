module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.State
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Open
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RouteSquare
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Move
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! # Sweeping through positive degrees -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open ArithmeticShtukas

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {R : Route} {s : Show R} {i : ℕ}
  {need : Prop} {a b C : ℝ}

private lemma step {k : ℤ} (h : Vaulted s need a b (i+1) k)
    (p : Program s C) (lo : 0 < i) (hi : i < dawn R.G)
    (short : need → i < turn R.G)
    (pos : 0 < k) (cap : a ≤ 4) :
    Vaulted s need a b i (k-1) := by
  intro ε sm
  obtain ⟨e,se,buy⟩ := p.fits lo hi sm
  obtain ⟨w,wp,f⟩ := h e se
  obtain ⟨E,δ,H,r,fit,send⟩ := buy w wp
  refine ⟨H,fit.work,?_⟩
  intro η ep
  have d : δ ≤ 1 := by linarith [fit.cost, se.1, sm.2]
  obtain ⟨μ,mp,le,cross⟩ := r.cross (p.law _ hi) d se ep
  obtain ⟨B,L,g⟩ := f μ mp
  refine ⟨moved E.S B, stock R i E H, (g.and_eventually send).mono ?_⟩
  rintro t ⟨⟨X,x,hx,D,u,rad,vault⟩,_,rel⟩
  obtain ⟨y,hy,signs⟩ := hx.send cap (by linarith [se.2]) fit.pos.le fit.cost
    r.exactS r.glove rel
  obtain ⟨A,q,aq,m,_,D',g,att,bud⟩ := fit.attach rad.budget
  refine ⟨_,y,hy,D',_,rad.next r fit lo sm.1.le aq m att bud, ?_⟩
  intro req
  obtain ⟨M,v,i₀,comp⟩ := vault req
  refine ⟨_, E.S.map v,
    i₀.move r.exactS r.glove d (by linarith [fit.cost, fit.pos]) le, ?_⟩
  intro j ok
  obtain ⟨a,m,o,_,e⟩ := signs j ok
  obtain ⟨_,_,_,sq,tiny⟩ := comp a o
  obtain ⟨_,_,veil⟩ := i₀.vault.veil
  obtain ⟨N,w',b',l,sq',tiny',z,kz⟩ := cross (short req) sq tiny veil m pos.le aq q
  rw [kz pos, r.exactL.map_zero, Limits.zero_comp] at z
  obtain ⟨w,h⟩ := att.desc z
  exact ⟨N,w,b',by rw [Category.assoc,h,sq',e],tiny'⟩

private lemma steps (k i : ℕ)
    (p : Program s C) (cap : a ≤ 4)
    (lo : 0 < i) (hi : i+k ≤ dawn R.G)
    (short : need → i+k ≤ turn R.G)
    (h : Vaulted s need a b (i+k) k) :
    Vaulted s need a b i 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    have sh (n : need) := short n
    have v := step (i := i+k) h p (by omega) (by omega)
      (fun n => by have := sh n; omega) (by omega) cap
    rw [Nat.cast_succ, add_sub_cancel_right] at v
    exact ih (by omega) (fun n => by have := sh n; omega) v

lemma positiveLong (sig : Signals s) (p : Program s C) (re : Detect.Signal.Reseed) :
    Vaulted s False 2 (1/2/C) (turn R.G + 2) 0 := by
  apply steps (R.G.d+3) _ p (by norm_num) (by omega) (by unfold dawn; omega) False.elim
  have d : turn R.G + 2 + (R.G.d+3) + 1 = dawn R.G := by unfold dawn; omega
  have h := sig.ready
  rw [← d] at h
  simpa [Grid.start] using h.opened sig p re (by norm_num) (.inr d)

lemma positiveShort (sig : Signals s) (p : Program s C) (re : Detect.Signal.Reseed)
    (h : Ready s True 2 (1/2/C) (turn R.G)) :
    Vaulted s True 4 (1/2/C/C) 1 0 := by
  have d : 1 + (R.G.d+3) + 1 = turn R.G := by unfold turn; omega
  apply steps (R.G.d+3) _ p (by norm_num) (by omega)
    (by unfold dawn; omega) (fun _ => by omega)
  rw [← d] at h
  simpa [Grid.start, show (2:ℝ)*2 = 4 by norm_num] using
    h.opened sig p re le_rfl (.inl d)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
