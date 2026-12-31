module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.JetAperture


/-!
# Contact implies core stabilization
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Rotor

variable [Ambient R] (h : Rotor l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {a b f g : Profile G}
variable {p : Nat.Primes} {e : P.Eval p} {w x y : ℝ} {z z' : TimeGroup G}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "T" => t.T w
local notation:max "J" f:arg => jet l m port w f C Y
local notation:max "D" f:arg => port.D l w f C
local notation:max "S" => port.S t w
local notation:max "sp" => P.sp p x y (C.tensor (port.S t w))

variable (e) (hp : p ∈ t.uses)
include hp

local notation:max "F" => port.F l w

local notation "err" x:arg y:arg f:arg z:arg a:arg =>
  aperture e (P.spec p) x y C (port.S t w)
    (Specialization.spTensor (P.spec p) x y C (port.S t w) (jet l m port w f C Y)) z
    (P.sp p x y (port.S t w) (port.F l w a)) ⊤

variable [SpCylAPI]

theorem limit (fit : port.Fits w f) (hb : b ≤ f)
    (zero : e.tanGap s S (F a) (F b) = 0)
    {u v' : ℝ} {X Z : C.Cut}
    (hx : ∀ x y, err x y f X a ≤ width x y * u)
    (hz : ∀ x y, err x y f Z b ≤ width x y * v') :
    t.mult * b.mass * e.tanDist s C X Z ≤ u + v' := by
  have := h.good hp
  have rhs : Tendsto (fun d => u + 2 * (C.rank * e.winGap s S d (F a) (F b)) + v')
      (𝓝[>] 0) (𝓝 (u + v')) := by
    have q := e.tendsto_tanGap s S (F a) (F b)
    rw [zero] at q
    simpa using (((q.const_mul C.rank).const_mul (2 : ℝ)).const_add u).add_const v'
  apply le_of_tendsto_of_tendsto ((e.tendsto_tanDist ..).const_mul _) rhs
  filter_upwards [self_mem_nhdsWithin] with d hd
  have wd : width 0 d = d := by simp [width,(show 0 < d from hd).le]
  apply le_of_mul_le_mul_left _ (show 0 < d from hd)
  have low := aperture.compare e s 0 d C S ((s).spTensor 0 d C S (J f)) X Z (F b)
  rw [e.winDist_duration, wd,h.laws.packet.rank (fit.mono hb),sub_sub_cancel,
    mul_left_comm _ d] at low
  apply low.trans
  refine (add_le_add ((aperture.shift ..).trans (add_le_add (hx 0 d) le_rfl))
    (hz 0 d)).trans_eq ?_
  rw [e.winGap_duration,wd]
  ring

variable [EvalRank]

omit [SpCylAPI] in
theorem small (hy : m.Core C Y) (fit : port.Fits w f) (ha : a ≤ f)
    {X : C.Cut} {u : ℝ}
    (bound : dist (layer l m port w 0 a C Y)
      (grCut (D a) (D 0) ((tRight (S).gen).sub X)) ≤ u)
    (x y) : err x y f X a ≤ width x y * u := by
  have := h.good hp
  have z : 0 ≤ a := bot_le
  have k : P.sp p x y S (F 0) = ⊤ := by
    rw [h.laws.packet.zero fit.valid]
    exact (s).sp_top ..
  rw [← k]
  refine (aperture.le e s x y C S (h.laws.packet.anti fit.valid z)
    (h.grade hp hy fit z ha) X).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right ..))
  rw [← (h.laws.layers z (fit.mono ha)).grade hy ha fit] at bound
  exact bound

theorem touch (hz : TouchesPitch l p e z) :
    CoreStab m p e z := by
  have := h.good hp
  intro C Y hy
  refine le_antisymm (le_of_forall_pos_le_add ?_) (e.tanDist_nonneg ..)
  obtain ⟨A,hA,hz⟩ := hz
  intro ε pos
  let δ := ε / (A+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨_,u,_,c,thin⟩ := h.laws.thin hy δ hδ
  obtain ⟨a,b,ta,tb,pb,ratio,freq⟩ := hz _ u _ c
  obtain ⟨w,zero,fit⟩ := (freq.and_eventually (eventually_ge_atTop (a ⊔ b).mass)).exists
  change (Port.tape (L := L)).Fits w (a ⊔ b) at fit
  have posM := h.setup.tape.mult_pos
  apply le_of_mul_le_mul_left _ (mul_pos posM pb)
  have ea := thin (z := 1) (a := 0) bot_le (fit.mono le_sup_left) (by rwa [tsub_zero])
  have eb := thin (z := z) (a := 0) bot_le (fit.mono le_sup_right) (by rwa [tsub_zero])
  rw [hy.act_one,tsub_zero] at ea
  rw [tsub_zero] at eb
  refine (h.limit e hp fit le_sup_right zero (h.small e hp hy fit le_sup_left ea)
    (h.small e hp hy fit le_sup_right eb)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left ratio posM.le) hδ.le) le_rfl).trans_eq ?_
  rw [zero_add, show ε = (A+1) * δ by exact (mul_div_cancel₀ _ (by positivity)).symm]
  ring

end Rotor

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
