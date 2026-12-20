module
public import OAI.NumberTheory.ShaFiniteness.Jets.Coordinates
public import OAI.NumberTheory.ShaFiniteness.Jets.Moving

/-!
## Local Cauchy estimates for jets

For a regular function bounded on a disk, peeling off its constant term and
dividing by the local parameter gives a tail with a controlled bound. Hence
coefficient growth is at most geometric.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Disk

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Jet Filter

variable {E : Geo} {w : World} {D : Disk E w} {P : Pt}
  {L L' : Chart E P} {A B C : ℝ} {f : FF E} {n : ℕ}

structure Price (D : Disk E w) (L : Chart E P) (C : ℝ) : Prop where
  mem : P ∈ D
  nonneg : 0 ≤ C
  tail : ∀ {A f}, D.Holds f A → D.Holds (L.tail f) (A * C)

lemma Price.mono (h : D.Price L B) (u : B ≤ C) : D.Price L C :=
  ⟨h.mem, h.nonneg.trans u, fun hf =>
    (h.tail hf).mono (mul_le_mul_of_nonneg_left u hf.nonneg)⟩

lemma Price.change (h : D.Price L B) (h' : D.Holds (L.t / L'.t) C) :
    D.Price L' (B*C) := by
  refine ⟨h.mem, mul_nonneg h.nonneg h'.nonneg, ?_⟩
  intro A f hf
  rw [show L'.tail f = L.tail f * (L.t / L'.t) by rw [← mul_div_assoc, L.tail_eq]; rfl,
    ← mul_assoc]
  exact (h.tail hf).mul h'

lemma price_of_shell (hp : P ∈ D) (hj : ∀ Q ∈ D, Q ≠ P → L.t.Jump Q 0)
    (hc : 0 < C) (hl : ∀ b, b < C → ∀ᶠ X in D.shell, b ≤ w.v (L.t.eval X)) :
    D.Price L (w.loss 2 / C) := by
  refine ⟨hp, by mist only [hc], ?_⟩
  intro A f hf
  rw [← mul_div_assoc, mul_comm A]
  apply (hf.sub (holds_constant (hf.le hp))).over _ hc hl
  intro Q hq
  rcases eq_or_ne Q P with rfl|hne
  · exact L.tail_reg (hf.reg hp)
  · exact ((hf.reg hq).sub (reg_constant ..)).over (hj Q hq hne)

lemma Tiny.price (h : D.Tiny) :
    D.Price (Chart.std E D.center) (E.slack w ^ 13 / D.r) := by
  apply Price.mono (price_of_shell (C := D.r / E.slack w ^ 12) D.mem
    (fun _ hq => param_jump (h.lt hq)) (by mist only [D.pos]) _) (by mist only [D.pos])
  intro b hb
  have hb' : b * E.slack w ^ 12 < D.r := by mist only [hb]
  filter_upwards [D.near, D.far hb'] with X hx hx'
  rw [Chart.std_t]
  mist only [hx', (param_local (h.lt hx)).2.2]

lemma Holds.cauchy (hf : D.Holds f A) (h : D.Price L C) (i : Fin n) :
    w.v (cf i ((L.jet n).get f)) ≤ A * C ^ i.val := by
  obtain ⟨i, hi⟩ := i
  induction i generalizing A f with
  | zero =>
    rw [L.get_peel (hf.reg h.mem) n, map_add, cf_con,
      ← pow_one (ind : Jet n ℂ), cf_mul_ind_pow]
    simpa using hf.le h.mem
  | succ i ih =>
    rw [L.get_peel (hf.reg h.mem) n, map_add, cf_con,
      ← pow_one (ind : Jet n ℂ), cf_mul_ind_pow]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [ite_eq_left (by omega), show diff (⟨i+1,hi⟩ : Fin n) 1 = ⟨i,by omega⟩
      from Fin.ext (by simp [diff_val]), pow_succ', ← mul_assoc]
    exact ih (h.tail hf) _

lemma Holds.taylor (hf : D.Holds f A) (h : D.Tiny) (i : Fin n) :
    w.v (cf i ((taylorAt E n D.center).get f)) ≤ A * (E.slack w ^ 13 / D.r) ^ i.val :=
  hf.cauchy h.price i

lemma Holds.moving (hf : D.Holds f A) (h : D.Tiny) (i : Fin n) :
    D.half.Holds (cf i (OAI.NumberTheory.ShaFiniteness.Jets.moving n f)) (A * (E.slack w ^ 14 / D.r) ^ i.val) := by
  refine ⟨fun hp => moving_reg i (hf.reg (D.half_sub _ hp)), ?_⟩
  intro P hp
  rw [moving_eval i (hf.reg (D.half_sub _ hp))]
  exact (hf.restrict (D.half_sub' hp)).cauchy ((h.half.recenter P).price.mono
    (by rw [recenter_r, half_r]; mist only [D.pos])) i

end OAI.NumberTheory.ShaFiniteness.Jets.Disk
