module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Trial
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Margin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

variable {K : Type} [Field K] [NumberField K] {N : Type}

theorem refocus {I : Type} [Fintype I] (mail : α → A)
    (r s : I → α → B) {D : ℝ} {d : I → ℝ} (h : ∀ i, d i ≤ D)
    (e : ∀ i a b, mail a = mail b → s i a = s i b → r i a = r i b) :
    (Test.exact D mail + ∑ i, Test.exact (d i) (r i) : Exact α) ≤
      Test.exact D mail + ∑ i, Test.exact (d i) (s i) :=
  Test.add_le.mpr ⟨Test.fst_le,Test.sum_le.mpr fun i hi => Test.exact_le.mpr fun _ _ t =>
    e i _ _ (t.eq ((Test.exact_mono (h i)).trans Test.fst_le))
      (t.eq ((Test.le_sum (T := fun j => Test.exact (d j) (s j)) hi).trans Test.snd_le))⟩

namespace Plan
variable (p : Plan K)

def toll := p.C + 10
def readDepth (i) := p.toll - p.price i
def quote := if p.soft then p.t.q + p.eps else p.toll
def charge (extra) := 100 * p.C * p.eps + p.eps + extra

theorem depth_le (i) : p.readDepth i ≤ p.toll := by unfold readDepth; cash only
theorem safe (i) : p.price i ≤ p.toll := by unfold toll; cash only

namespace Trial

variable {p} [Laws P] {ι : K →+* F} [Fintype N]
variable (s : p.Trial P ι N)


theorem shift (i a b) (m : s.msg a = s.msg b) :
    s.read i a = s.read i b ↔ s.rig.sensor i a = s.rig.sensor i b := by
  have e : s.center i a = s.center i b := by unfold center; rw [m]
  rw [s.add,Pi.add_apply,Pi.add_apply,e]
  exact add_right_inj _

theorem free (h : p.soft = true) :
    Encoder.Free s.rig.y (s.rig.test p.toll p.readDepth) s.rig.Y (p.toll - p.quote) := by
  rw [quote,ite_eq_left h]
  intro γ z f c u b
  apply s.run.free h z f c u
  refine le_trans (Test.pull_mono ?_ f) b
  rw [Encoder.Design.sends,Test.add_pull,Test.sum_pull]
  simp_rw [Test.exact_pull]
  exact refocus s.msg s.read s.rig.sensor p.depth_le fun i a b m => (s.shift i a b m).mpr

variable [Nonempty N] [Spectrum.WAPI] [IsGalois ℚ K] (c : p.Comfortable P ι)
include c

theorem cold_estimate (h : p.soft = true) :
    p.t.eu K N * cold s.rig.y (s.rig.test p.toll p.readDepth) ≤
    p.toll * p.cap + ∑ i, p.readDepth i * p.limit i :=
  cold_cap (by unfold toll; cash only) (fun i => sub_nonneg.mpr (p.safe i)) (by lcash only)
    s.mail (fun i => c.cap (s.soft h i) (s.marked i))
    (refocus s.msg s.rig.sensor s.read p.depth_le fun i a b m => (s.shift i a b m).mp)

variable {extra : ℝ} (m : p.Margin P ι extra)

def bid : Bid s.rig (p.t.eu K N) (p.t.hu N) p.quote p.toll p.spread (10*p.eps)
    (p.charge extra) where
  M := p.cap
  v := p.limit
  θ := p.θ
  p := p.price
  r := m.r
  units := ⟨by lcash only, by lcash only, by unfold toll; cash only, by unfold spread; cash only⟩
  postage := p.postage_units
  spread := by unfold spread; cash only
  prices := p.safe
  mail := s.mail
  sensors i _ _ f h := c.cap ((s.noise i).comp f).fits (s.gone i h)
  entropy := s.entropy
  liquid := by
    apply s.liquid.trans
    have b := m.cost
    rw [Finset.sum_sub_distrib] at b
    rw [charge,Finset.sum_add_distrib,Finset.sum_add_distrib]
    cash only [b]
  free := by
    by_cases h : p.soft = true
    · refine .inr ⟨?_,s.free h,s.cold_estimate c h⟩
      rw [quote,ite_eq_left h,toll]
      cash only
    · exact .inl (ite_eq_right h)

theorem settled : (s.bid c m).Settled := by
  intro i γ f t h
  have n := (s.noise i).comp f
  have tag := s.gone i h
  exact m.withdraw i tag n (c.cap n.fits tag) t.reveal

end Trial
end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
