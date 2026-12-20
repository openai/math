module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Trial
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Dock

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

namespace Plan

variable (p : Plan K)

/-- Budget in nats per lane for protective pads. -/
def pads := p.pad.card * log 2
def unprotected := ∑ i ∈ p.d.unpad, (p.band i).ell

theorem effective :
    p.t.fuel K p.v ≤ p.cap - p.u * (p.unprotected + p.pads) + p.eps := by
  have g : dimℚ K * (p.v - rdLog K / 2 - p.t.L * p.eps) - p.t.m*p.t.b.ell ≤
      p.size - (p.unprotected + p.pads) := p.good.entropy
  rw [cap,u,Wing.fuel]
  have d : 0 < dimℚ K := by lcash only
  have l : 0 < (p.t.L:ℝ) := by lcash only
  field_simp
  cash only [g]

def inner := p.v + p.t.L * p.eps
def outer := p.v + p.t.L * if p.soft then p.C * p.g else p.eps

namespace Trial

variable {p} {ι : K →+* F} [Fintype N]
variable (s : p.Trial P ι N)

def delta (z : s.β) (i) := (s.read i - s.goal i) z

variable [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] [Nonempty N] (c : p.Comfortable P ι)
include c


theorem pin {z : Desk P s.β}
    (h : Holds s.y z id) (pad : ∀ i ∈ p.pad, Mark ι (p.band i) 1 z (s.goal i)) :
    p.t.eu K N * z.H s.delta ≤ ∑ i, p.limit i + p.u * p.unprotected := by
  classical
  let e (i) := if i ∈ p.d.unpad then (p.band i).ell else 0
  have b (i) : z.H (s.read i - s.goal i) ≤ lanes N * (p.shelf i + e i) := by
    unfold e
    split
    · exact c.plain (s.aim i)
    · rename_i f
      have hi : i ∈ p.pad := by simpa [Encoder.Design.unpad,Plan.d] using f
      rw [add_zero]
      exact c.marked (s.aim i) (((s.marked i).holds h).sub (pad i hi))
  apply (mul_le_mul_of_nonneg_left
    ((joint_cap z (fun i => s.read i - s.goal i)).trans
      (Finset.sum_le_sum fun i _ => b i)) (by lcash only)).trans
  have sum : ∑ i, e i = p.unprotected := by simp [e,unprotected]
  simp_rw [limit]
  rw [←Finset.mul_sum,p.emul,Finset.sum_add_distrib,sum,mul_add,Finset.mul_sum]


theorem slim :
    ∃ H, s.rig.Slim p.inner H ∧ p.t.fuel K p.v - 12*p.eps ≤ p.t.eu K N * H := by
  obtain ⟨b,z,band,d,h,f,m⟩ :=
    land ι s.y p.pad s.goal p.band p.good.ratio p.eps_pos.1
  let r := z.reveal s.delta
  have special (x : Desk P s.β) (hx : r.k.Carries id x id) :
      x.Vanish (s.Y - s.Z) ∧ (x.Vanish s.Z → x.e = 0) := by
    have hz := r.kernel.carry.trans hx
    refine s.run.specialize x (h.trans hz) (fun i => ?_) (fun i hi l => ⟨_,(band i).2,?_⟩)
    · exact (r.kernel.vanish.carry (hx.comp s.delta)).comp (fun a => a i)
    · exact (m i hi l).carry (hz.comp (fun a => s.goal i a l))
  have rich : r.k.H s.Z = r.k.e := full_signal (fun x hx => (special x hx).2)
  refine ⟨_,⟨r.k,r.kernel.dom.trans d,s.Z,(special _ (.refl _ _)).1,s.run.slim,rich.ge⟩,?_⟩
  have loss := s.pin c (.of_dom h d) (fun i hi => (m i hi).narrow (band i).1)
  have e := mul_le_mul_of_nonneg_left f (p.t.eu_pos (K := K) N).le
  rw [mul_add,p.emul] at e
  change _ ≤ _ + p.u * (p.pads + p.eps) at e
  have tiny : p.u * p.eps ≤ p.eps := by unfold u; lcash only
  rw [r.kernel.e]
  cash only [s.entropy,p.effective,loss,e,tiny]

end Trial
end Plan

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
