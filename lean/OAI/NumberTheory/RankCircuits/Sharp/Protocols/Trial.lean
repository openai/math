module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Tally
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Ticketed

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

/-- Perturbation trial. -/
structure Trial (P : Setup F S) (ι : K →+* F) (N : Type) [Fintype N] where
  a : p.Raw P ι N
  β : Type
  y : Desk P β
  prev : β → a.alphabet
  Y : β → N → 𝓞 K
  Z : β → N → 𝓞 K
  run : Encoder.Design.Runs (d := p.d) ι p.soft p.t.m p.t.L p.t.a p.t.b p.g p.C
    a.x a.msg a.reading y prev Y Z

def Works (P : Setup F S) (ι : K →+* F) :=
  p.d.Works P ι p.soft p.t.m p.t.L p.t.a p.t.b p.g p.C

variable {p} {ι : K →+* F} [Fintype N]

theorem trial (av : p.Available P ι) (works : p.Works P ι)
    (div : p.period ∣ Fintype.card N) : Nonempty (p.Trial P ι N) := by
  obtain ⟨a⟩ := av N div
  obtain ⟨β,y,r,Y,Z,h⟩ := works a.x a.msg a.reading a.inj_reading a.marked a.bound
  exact ⟨a,β,y,r,Y,Z,h⟩

namespace Trial

variable (s : p.Trial P ι N)

def msg := s.a.msg ∘ s.prev
def read (i) := s.a.reading i ∘ s.prev
def center (i) (z) (l) := p.center i (s.msg z l)
def goal (i) := p.aim i ∘ s.msg

variable [Laws P]

theorem holds : Holds s.a.x s.y s.prev := upgrade_holds s.run.upgrade


abbrev rig : Rig P (N → 𝓞 K) p.I (N → 𝓞 K) :=
  equip s.run.upgrade s.Y (p.refund ι s.a.msg) s.a.hum s.a.inj

theorem add (i) : s.read i = s.center i + s.rig.sensor i := rfl

theorem noise (i) : p.Noise i (s.rig.sensor i) := (s.a.noise i).comp s.prev

theorem soft (h : p.soft = true) (i) : p.Fits i (s.read i) := by
  refine (s.noise i).close ?_
  intro z l σ
  rw [s.add,Pi.add_apply,Pi.add_apply,add_sub_cancel_right]
  exact p.good.tiny h i σ _

theorem aim (i) : p.Fits i (s.read i - s.goal i) := by
  refine (s.noise i).close ?_
  intro z l σ
  simp only [s.add,Pi.add_apply,Pi.sub_apply]
  rw [sub_right_comm,add_sub_cancel_right, ←neg_sub (s.goal i z l)]
  change ‖σ (- (↑(s.goal i z l - s.center i z l) : K))‖ ≤ _
  rw [map_neg,norm_neg]
  exact (p.good.close i σ (s.msg z l)).trans
    (one_le_exp_iff.mpr (sub_nonneg.mpr ((p.good.hi i σ).trans (p.roomy i))))

section
variable [Spectrum.WAPI] [IsGalois ℚ K]

theorem marked (i) : Mark ι (p.band i) 1 s.y (s.read i) := (s.a.marked i).holds s.holds

theorem gone (i) {z : Desk P γ} {f} (h : s.rig.Standby z f) :
    Mark ι (p.band i) 1 z (s.rig.sensor i ∘ f) := by
  have m : Mark ι (p.band i) 1 z (s.center i ∘ f) :=
    .blank (h.gone.comp (fun (m : N → p.M) l => p.center i (m l)))
  have d := ((s.marked i).holds h.holds).sub m
  change Mark ι _ _ _ ((s.center i ∘ f + s.rig.sensor i ∘ f) - _) at d
  rwa [add_sub_cancel_left] at d

end

variable [Nonempty N]

theorem mail : p.t.eu K N * s.rig.y.H s.rig.mail ≤ p.cap := by
  rw [cap,←p.emul (N := N),←p.log_card]
  exact mul_le_mul_of_nonneg_left (H_cap s.y s.msg) (by lcash only)

omit [Laws P] in
theorem entropy :
    p.cap + ∑ i, p.limit i ≤ p.t.eu K N * s.y.e + 10 * p.eps := by
  have loss := mul_le_mul_of_nonneg_left s.run.upgrade.loss (p.t.eu_pos (K := K) N).le
  rw [p.emul,p.mass,mul_sub] at loss
  change _ ≤ p.eps at loss
  cash only [s.a.entropy,loss]

theorem liquid :
    p.t.hu N * s.rig.y.liquid s.rig.ticket ≤
    p.θ * p.cap + ∑ i, (p.refCost i + p.price i * p.limit i) + 100 * p.C * p.eps :=
  (mul_le_mul_of_nonneg_left (s.run.upgrade.liquid (p.ticket ι s.a.msg))
    (by lcash only)).trans s.a.liquid

end Trial

end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
