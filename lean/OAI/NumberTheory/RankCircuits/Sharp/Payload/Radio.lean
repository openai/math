module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Messages
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Beacon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


open DeskTheory.Coupon

lemma forecast_zero {M U : Type} (b : Band) (w g : ℝ) (z : M → ℂ) (d : ℝ)
    (cue : M → U) (h : ∀ m, ‖z m‖ ≤ exp (w-g)) : Forecast b w g z d cue :=
  ⟨fun _ => 0, fun m => ⟨by simpa using h m, by rw [norm_zero]; positivity⟩⟩

lemma forecast_exact {M U : Type} [Nonempty M] (b : Band) (w g : ℝ)
    (z : M → ℂ) (d : ℝ) (cue : M → U)
    (h : ∀ m m', cue m = cue m' → z m = z m')
    (bound : ∀ m, ‖z m‖ ≤ exp (w + d*b.a - 3*g)) : Forecast b w g z d cue := by
  refine ⟨fun u => z (invFun cue u), fun m => ⟨?_, bound _⟩⟩
  dsimp only
  rw [h (invFun cue (cue m)) m (invFun_eq ⟨m,rfl⟩), sub_self, norm_zero]
  positivity

namespace Stage

variable [NumberField K] (s : Stage K)

def height (j : s.Call) :=
  if s.thin j then s.A * (s.t j)^2 + 2*s.t j else -(2*s.t j)

def fee := if s.soft then exp (-s.g) else s.C * s.g^2

lemma fee_pos : 0 < s.fee := by
  have := s.C0
  have := s.g0
  unfold fee
  split <;> positivity

lemma t_pos (j) : 0 < s.t j := by linarith [s.precise j,s.g0]

lemma fee_covers {j} (hj : s.thin j = true) {r : ℝ} (hr : s.floor ≤ r) :
    s.height j + 3*(2*s.t j) ≤ s.fee/s.a*r := by
  obtain ⟨hard, ht⟩ := (s.thin_iff _).mp hj
  have htg : s.t j ≤ 120*s.g := by unfold t; linarith
  have ht0 := s.t_pos j
  have hg := s.g0
  have ha := s.A0
  have hc := s.C0
  have hap := s.a0
  rw [height, ite_eq_left hj, fee, ite_eq_right (by simp [hard])]
  calc
    _ ≤ s.A*(120*s.g)^2 + 2*(120*s.g) + 3*(2*(120*s.g)) := by gcongr
    _ ≤ 250000*s.A*s.g^2 := by
      have le : s.g ≤ s.A*s.g^2 := (le_self_pow₀ (by linarith [s.huge]) (by decide)).trans
        (le_mul_of_one_le_left (by positivity) s.hA)
      linarith
    _ = ((1000000*s.A*s.A)*s.g^2 / s.a) * s.floor := by
      unfold floor; field_simp; ring
    _ ≤ _ := mul_le_mul (by gcongr; exact s.hC) hr s.floor_pos.le (by positivity)

/-- One signal per call; width and signal do not depend on the prefix
depth or band. -/
structure Radio (j : s.Call) where
  u : 𝓞 K
  c : K
  w : ℝ
  pos : 0 ≤ w
  strong : s.A*(s.t j)^2 ≤ w + s.height j
  peak : j.1 u = exp (w + s.height j)
  half : Half c
  hit : c * u = 1
  even : 2 ∣ u
  weak (σ : Arch K) : row σ ≠ j.1 → ‖σ u‖ ≤ exp (w - s.far j)

lemma radios (w₀ : ℝ) : ∃ r : ∀ j, s.Radio j, ∀ j, w₀ ≤ (r j).w := by
  have h (j) : ∃ r : s.Radio j, w₀ ≤ r.w := by
    obtain ⟨w,u,c,hw,peak,half,hit,even,weak⟩ := beacon j.1 (s.height j)
      (max w₀ (max 0 (s.A*(s.t j)^2 - s.height j))) (s.far j)
    obtain ⟨h0,hp,hs⟩ : w₀ ≤ w ∧ 0 ≤ w ∧ s.A*(s.t j)^2 ≤ w + s.height j := by
      simpa only [max_le_iff, sub_le_iff_le_add] using hw
    exact ⟨⟨u,c,w,hp,hs,peak,half,hit,even,weak⟩, h0⟩
  choose r hr using h
  exact ⟨r,hr⟩

namespace Radio

variable {s} {j : s.Call} (r : s.Radio j) {k : ℕ}

def signal (m : s.Msg k) : 𝓞 K :=
  if m.digit j = 0 then 0 else r.u

lemma signal_even (m : s.Msg k) : 2 ∣ r.signal m := by
  unfold signal
  split
  · exact dvd_zero _
  · exact r.even

lemma decode (m : s.Msg k) : r.c * r.signal m = m.digit j := by
  rcases m.bits j with e|e
  · simp [signal, e]
  · simpa [signal,e] using r.hit

lemma level (m : s.Msg k) (σ : Arch K) :
    ‖σ (r.signal m)‖ ≤ ‖σ r.u‖ := by
  unfold signal
  split <;> simp

lemma tiny (σ : Arch K) (quiet : ¬(row σ = j.1 ∧ s.thin j = true)) (m : s.Msg k) :
    ‖σ (r.signal m)‖ ≤ exp (r.w - s.sensitivity j σ) := by
  apply (r.level ..).trans
  rw [sensitivity]
  split
  · rename_i e
    change row σ r.u ≤ _
    rw [e, r.peak, height, ite_eq_right (fun h => quiet ⟨e,h⟩)]
    exact le_rfl
  · exact r.weak _ ‹_›

lemma forecast (k : ℕ) (b : Band) (hb : s.floor ≤ b.a) (σ : Arch K) :
    Forecast b r.w (s.sensitivity j σ) (fun m : s.Msg k => σ (r.signal m))
      (s.fee/s.a) (s.post (row σ)) := by
  by_cases h : row σ = j.1 ∧ s.thin j = true
  · apply forecast_exact
    · intro m m' eqn
      rw [h.1] at eqn
      simp [signal, Msg.posted h.2 eqn]
    · intro m
      apply (r.level ..).trans
      change row σ r.u ≤ _
      rw [sensitivity, ite_eq_left h.1, h.1, r.peak, exp_le_exp]
      linarith [s.fee_covers h.2 hb]
  · exact forecast_zero _ _ _ _ _ _ (r.tiny σ h)

open scoped Classical in
def pool :=
  (HR.box (K := K) 0 (fun σ => 4*exp (r.w + s.sensitivity j σ))).image
    (fun x : 𝓞 K => r.c * x)

def address : Address K where
  focus := s.focus j
  t := s.t j
  thin := s.thin j
  pool := r.pool

lemma pool_mem (x : 𝓞 K) (hx : ∀ σ : Arch K, ‖σ x‖ ≤ exp (r.w + s.sensitivity j σ)) :
    r.c * x ∈ r.pool := by
  classical
  refine Finset.mem_image.mpr ⟨x,HR.mem_box.mpr (fun σ => ?_),rfl⟩
  rw [Pi.zero_apply, sub_zero]
  linarith [hx σ, abs_har_le σ x]

lemma calibrated (x : K) {a b : ℝ} (hx : ‖s.focus j x‖ ≤ exp a)
    (hab : a ≤ b + (r.w + s.height j)) :
    ‖s.focus j (r.c * x)‖ ≤ exp b := by
  have hu : ‖s.focus j r.u‖ = exp (r.w + s.height j) :=
    (InfinitePlace.norm_embedding_eq ..).trans r.peak
  rw [← mul_le_mul_iff_left₀ (exp_pos (r.w + s.height j)), ← exp_add, ← hu,
    ← norm_mul, ← map_mul, mul_right_comm, r.hit, one_mul]
  exact hx.trans (exp_le_exp.mpr hab)

lemma normal (x : 𝓞 K) (hx : ∀ σ : Arch K, ‖σ x‖ ≤ exp (r.w + s.sensitivity j σ)) :
    r.c * x ∈ r.pool ∧ ‖s.focus j (r.c * x)‖ ≤
      exp (if s.thin j then -s.A*(s.t j)^2 else 100*s.t j) := by
  refine ⟨r.pool_mem x hx, r.calibrated _ (hx _) ?_⟩
  rw [s.at_focus, height]
  split <;> linarith [s.t_pos j]

lemma special (x : 𝓞 K) (hx : ∀ σ : Arch K, ‖σ x‖ ≤ 1) :
    r.c * x ∈ r.pool ∧ ‖s.focus j (r.c * x)‖ ≤ exp (-s.A*(s.t j)^2) := by
  constructor
  · exact r.pool_mem x (fun σ => (hx _).trans (one_le_exp_iff.mpr (by
      linarith [s.sensitivity_ge j σ, r.pos])))
  · exact r.calibrated _ ((hx _).trans_eq exp_zero.symm) (by linarith [r.strong])

end Radio

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
