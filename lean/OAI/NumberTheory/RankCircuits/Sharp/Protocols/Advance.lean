module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Slim
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Finance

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

/-- Plan ready to perturb. -/
structure Ready (P : Setup F S) (ι : K →+* F) (extra : ℝ) : Prop where
  available : p.Available P ι
  works : p.Works P ι
  comfortable : p.Comfortable P ι
  margin : Nonempty (p.Margin P ι extra)

/-- Charge for gain Δ (excluding coarse premium). -/
def feeFor (Δ : ℝ) :=
  100*p.C*p.eps + 2*p.eps + (p.quote - p.t.q)*Δ + p.toll*(10*p.eps) +
    p.spread*(Δ + 10*p.eps)

theorem shift {a b : ℝ} (gap : a ≤ b - p.g) :
    exp b + exp a ≤ exp (b + p.t.L*p.eps) := by
  have u : exp a ≤ exp b * p.eps := by unfold eps; lcash only [gap]
  rw [exp_add]
  have e : p.eps + 1 ≤ exp (p.t.L*p.eps) := by lcash only [add_one_le_exp (p.t.L*p.eps)]
  cash only [e,u,exp_pos b]

theorem fit_clip :
    exp p.inner + exp (p.v-p.g) ≤ exp (p.v+2*p.t.L*p.eps) := by
  rw [show p.v + 2*p.t.L*p.eps = p.inner + p.t.L*p.eps by unfold inner; ring]
  exact p.shift (by unfold inner; cash only)

variable {p} {ι : K →+* F} [Spectrum.WAPI] [IsGalois ℚ K] [Laws P] {extra : ℝ} {w w' : ℝ}


private theorem Trial.clipped [Fintype N] [Nonempty N] (s : p.Trial P ι N)
    {x : Batch.On P K N} (fx : p.t.Fly ι w x.batch)
    {H} (slim : s.rig.Slim p.inner H) (b : p.t.fuel K p.v - 12*p.eps ≤ p.t.eu K N * H)
    (big : 4 * HR.rad K / exp (p.v - p.g) ≤ p.eps) :
    ∃ y : Batch P K, p.t.Fly ι (p.v-p.g) y ∧ p.t.h y ≤ p.t.h x.batch ∧
      p.t.deficit (p.v-p.g) y ≤ p.t.gain x s.rig + 16 * p.eps := by
  obtain ⟨y,f,c,d⟩ := Wing.clip fx slim p.fit_clip (by lcash only [big])
  refine ⟨y,f,c,d.trans ?_⟩
  let v := p.v + 2*p.t.L*p.eps
  have fuel : p.t.fuel K v - p.t.fuel K p.v = 2*p.eps := by
    rw [Wing.fuel_sub]
    unfold v
    have l : 0 < (p.t.L:ℝ) := by lcash only
    field_simp; ring
  have big' : 4 * HR.rad K / exp v ≤ p.eps := by lcash only [big]
  have err : (4 * HR.rad K / exp v + 4 * HR.rad K / exp (p.v-p.g)) / p.t.L ≤ 2*p.eps := by
    lcash -zeta only [big,big']
  cash only [fuel,b,err]

/-- Perturbative improvement; also clipped packet if needed. -/
theorem advance (r : p.Ready P ι extra)
    (fit : exp w + exp p.outer ≤ exp w')
    (h : LP.Pair) (hh : h ∈ p.t.lot P ι w) :
    ∃ Δ : ℝ, 0 ≤ Δ ∧
    ∃ h' ∈ p.t.lot P ι w',
      h'.x ≤ h.x + p.feeFor Δ + extra ∧
      h'.d = h.d - Δ + (w'-w)/p.t.L ∧
      h'.d ≤ 12*p.eps + (w'-p.v)/p.t.L ∧
      (4 * HR.rad K / exp (p.v - p.g) ≤ p.eps →
        ∃ k ∈ p.t.lot P ι (p.v - p.g),
          k.d ≤ Δ + 16*p.eps ∧
          k.x ≤ h.x + p.t.q * ((w - (p.v-p.g))/p.t.L + k.d - h.d)) := by
  obtain ⟨x,fx,rfl⟩ := hh
  let N := x.I × Fin p.period
  let z := x.spread (Equiv.refl N)
  have cp : x.Copy z.batch := x.copy_spread _
  obtain ⟨s⟩ := trial (N := N) r.available r.works (by simp [N])
  obtain ⟨m⟩ := r.margin
  obtain ⟨H,slim,b⟩ := s.slim r.comfortable
  obtain ⟨j⟩ := Swap.make z.desk z.inj s.rig
  obtain ⟨u,fu,e,c⟩ := Wing.step (fx.copy cp) j (s.bid r.comfortable m)
    s.run.tag s.run.size fit p.eps_pos.1
  refine ⟨_,p.t.gain_nonneg z s.rig,_,⟨u,fu,rfl⟩,?_,?_,?_,?_⟩ <;>
    dsimp only [Wing.pair]
  · apply le_trans ((le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
      s.settled r.comfortable m i _ (j.shot i) (j.standby i))).trans c)
    unfold feeFor charge
    cash only [(p.t.copy cp).2.2]
  · rw [Wing.deficit,Wing.deficit,e,(p.t.copy cp).1,
      ←p.t.fuel_sub (K := K)]
    ring
  · rw [Wing.deficit,e,←p.t.fuel_sub (K := K)]
    cash only [b,(mul_le_mul_of_nonneg_left (Rig.income slim)
      (by lcash only)).trans (p.t.gain_lower z s.rig)]
  · intro big
    obtain ⟨y,f,q,d⟩ := s.clipped (fx.copy cp) slim b big
    refine ⟨_,⟨y,f,rfl⟩,d,?_⟩
    dsimp only [Wing.pair,Wing.deficit,Wing.cost]
    rw [←p.t.fuel_sub (K := K)]
    cash only [q,(p.t.copy cp).2.1]

end Plan
end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
