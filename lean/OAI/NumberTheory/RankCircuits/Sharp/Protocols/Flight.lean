module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Bid
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Staining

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

variable {I V : Type} [Fintype N] [Nonempty N]
variable [Laws P] {ι : K →+* F}

namespace Wing

variable (t : Wing) (x : Batch.On P K N) (g : Rig P (N → 𝓞 K) I V)

/-- Gain in the high entropy units. -/
def gain :=
  t.eu K N * combine x.desk x.signal g.y g.Y - t.e x.batch

theorem gain_eq :
    t.eu K N * combine x.desk x.signal g.y g.Y =
    t.eu K N * x.desk.e + t.gain x g := by rw [gain,energy]; ring

theorem gain_nonneg : 0 ≤ t.gain x g := by
  rw [gain,←energy,←x.desk.H_inj x.inj]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (combine.left ..) (by lcash))

theorem gain_lower :
    t.eu K N * g.y.H g.Y ≤ t.e x.batch + t.gain x g := by
  rw [←energy,←gain_eq]
  exact mul_le_mul_of_nonneg_left (combine.right ..) (by lcash)

variable [Spectrum.WAPI] [IsGalois ℚ K]
variable {t x g} {w : ℝ} (h : t.Fly ι w x.batch)
include h


theorem step [Fintype I] {q D L E C v w'}
    (s : Swap x.desk x.signal g)
    (b : Bid g (t.eu K N) (t.hu N) q D L E C)
    (tag : Mark ι t.high t.m g.y g.Y)
    (cube : Cubic v g.Y) (fits : exp w + exp v ≤ exp w')
    {ε : ℝ} (p : 0 < ε) :
    ∃ z : Batch P K,
      t.Fly ι w' z ∧
      t.e z = t.e x.batch + t.gain x g ∧
      t.cost z + ∑ i, b.credit i (s.shot i) ≤
      t.cost x.batch + C + (q - t.q) * t.gain x g + D*E + L*(t.gain x g + E) + ε := by
  have mx : Mark ι t.high t.m x.desk x.signal := h.marked
  have cx : Cubic w x.signal := h.cubic
  obtain ⟨z,o,e,c⟩ := cash_out (mx.joined tag) (cx.joined cube fits) s.sum p
  rw [←combine,t.gain_eq,energy] at e
  have a := b.payout s (t.gain_eq x g)
  rw [height] at a
  refine ⟨z,o,e,?_⟩
  rw [cost,e,cost]
  cash only [a,c]

end Wing

namespace Rig

/-- A specialization where Y becomes slim, retaining income at least H. -/
def Slim (g : Rig P (N → 𝓞 K) I V) (v H : ℝ) :=
  ∃ z : Desk P g.β, z.Dom id g.y id ∧
    ∃ S, z.Vanish (g.Y - S) ∧ Cubic v S ∧ H ≤ z.H S

variable {g : Rig P (N → 𝓞 K) I V} {v H : ℝ} (p : g.Slim v H)
include p

omit [NumberField K] [Fintype N] [Nonempty N] in
theorem income : H ≤ g.y.H g.Y := by
  obtain ⟨_,d,S,e,_,h⟩ := p
  exact h.trans ((combine.via_add e).trans ((d.comp g.Y).le_ent))

omit [Nonempty N] in
theorem gap (x : Batch.On P K N) {u : Batch.On P K N} {v' V' : ℝ}
    (w : Cubic v' u.signal) (fit : exp v + exp v' ≤ exp V') (big : 4 * HR.rad K ≤ exp V') :
    H + combine x.desk x.signal u.desk u.signal ≤
    combine x.desk x.signal g.y g.Y +
    lanes N * (dimℚ K * (V' - rdLog K/2 + 4 * HR.rad K / exp V')) := by
  obtain ⟨z,d,S,e,a,h⟩ := p
  apply le_trans (add_le_add h le_rfl)
  apply (combine.ruzsa ..).trans
  exact add_le_add ((combine.via_right e).trans (combine.dom_right (d.comp g.Y) _ _))
    ((a.neg.joined w fit).cap _ big)

end Rig


omit [Laws P] in
theorem Wing.eu_mass (t : Wing) (v : ℝ) :
    t.eu K N * (lanes N * (dimℚ K * v)) = v / t.L := by
  rw [Wing.eu]
  have d : 0 < dimℚ K := by lcash
  field_simp

theorem Wing.clip [Spectrum.WAPI] [IsGalois ℚ K]
    {x : Batch.On P K N} {g : Rig P (N → 𝓞 K) I V}
    {t : Wing} {w v v' V' H : ℝ} (h : t.Fly ι w x.batch)
    (p : g.Slim v H) (fits : exp v + exp v' ≤ exp V')
    (big : 4 * HR.rad K ≤ exp v') :
    ∃ y : Batch P K, t.Fly ι v' y ∧ t.h y ≤ t.h x.batch ∧
      t.deficit v' y ≤
        t.gain x g + (t.fuel K V' - t.eu K N * H) +
          (4 * HR.rad K / exp V' + 4 * HR.rad K / exp v') / t.L := by
  obtain ⟨u,f,e,c⟩ := full_cube P N big
  have mx : Mark ι t.high t.m x.desk x.signal := h.marked
  obtain ⟨y,tg,_,wait,e',c'⟩ := stain u mx
  have cube : Cubic v' y.signal := by
    intro a; obtain ⟨b,i⟩ := wait a; rw [i]; exact f _
  refine ⟨y.batch,⟨tg,cube⟩,?_,?_⟩
  · rw [←height,←height]
    rw [c,add_zero] at c'
    exact mul_le_mul_of_nonneg_left c' (by lcash)
  · have nn : 0 ≤ t.eu K N := by lcash
    have gap := mul_le_mul_of_nonneg_left (Rig.gap p x f fits (by lcash only [fits,big])) nn
    rw [mul_add,mul_add,gain_eq,eu_mass] at gap
    have lo : dimℚ K * (v' - rdLog K / 2 - 4 * HR.rad K / exp v') ≤
        log (chest K v').card := by cash only [(chest_exp big).2]
    have ub := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left lo (lane_pos N).le) nn
    rw [eu_mass,←e] at ub
    rw [deficit,←energy,e',mul_sub,mul_add]
    cash only [gap,ub,t.fuel_sub (K := K) v' V']

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
