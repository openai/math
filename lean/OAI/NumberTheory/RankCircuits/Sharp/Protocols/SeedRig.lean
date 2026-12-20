module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Seeder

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

variable [Laws P] {t s : Wing} {D ε v : ℝ} {ι : K →+* F} [Fintype N]
variable {z f : Batch.On P K (N × Fin t.L)} {x : Batch.On P K N}

namespace Seeder

variable (a : Seeder ι t s D ε v z f)

/-- Equip with filler as message, low as sole sensor. -/
def rig : Rig P (N → 𝓞 K) Unit (N × Fin t.L → 𝓞 K) :=
  equip a.up a.Y (Refundable.zero (f.signal ∘ Prod.snd)) (fun _ => z.signal ∘ Prod.fst) (by
    intro _ _ e
    exact Prod.ext (z.inj (congrFun (Prod.mk.inj e).2 ())) (f.inj (Prod.mk.inj e).1))

theorem low : Holds z.desk a.y (Prod.fst ∘ a.p) :=
  (Holds.fst ..).comp (upgrade_holds a.up)

theorem filler : Holds f.desk a.y (Prod.snd ∘ a.p) :=
  (Holds.snd ..).comp (upgrade_holds a.up)

theorem liquid : a.rig.y.liquid a.rig.ticket ≤ z.desk.ht + f.desk.ht :=
  (a.up.liquid 0).trans (z.desk.ht_pair f.desk)

variable [Nonempty N] (g : Gap t s ε)
include g

theorem entropy :
    s.low.e f.batch + s.low.e z.batch ≤ t.eu K N * a.y.e + ε := by
  have h := mul_le_mul_of_nonneg_left a.up.loss (t.eu_pos (K := K) N).le
  rw [Desk.e_pair,mul_sub,mul_add,g.energy,g.energy] at h
  cash only [h,g.loss (K := K) (N := N)]

theorem mail :
    t.eu K N * a.rig.y.H a.rig.mail ≤ s.low.e f.batch := by
  rw [←g.energy,←f.desk.H_inj f.inj]
  exact mul_le_mul_of_nonneg_left (a.filler.bound f.signal) (by lcash only)

theorem sensors (i) :
    t.eu K N * a.rig.y.H (a.rig.sensor i) ≤ s.low.e z.batch := by
  rw [←g.energy,←z.desk.H_inj z.inj]
  exact mul_le_mul_of_nonneg_left (a.low.bound z.signal) (by lcash only)

/-- Bid funded by cost of low desk. -/
def bid (hf : f.desk.ht = 0) :
    Bid a.rig (t.eu K N) (t.hu N) (s.q + ε) 10 0 ε (s.low.cost z.batch) where
  M := s.low.e f.batch
  v _ := s.low.e z.batch
  θ := 0
  p _ := s.p
  r _ := 0
  units := ⟨by lcash only, by lcash only, by norm_num, le_rfl⟩
  postage := by change _ * 0 = _; simp
  spread := le_rfl
  prices _ := by lcash only
  mail := a.mail g
  sensors i _ _ _ hs :=
    (mul_le_mul_of_nonneg_left (hs.holds.bound (a.rig.sensor i)) (by lcash only)).trans (a.sensors g i)
  entropy := by rw [Fintype.sum_unique]; exact a.entropy g
  liquid := by
    rw [Fintype.sum_unique,Wing.cost,Wing.low_q]
    apply (mul_le_mul_of_nonneg_left a.liquid (by lcash only)).trans
    rw [hf,add_zero,g.height]
    cash only
  free := Or.inr ⟨by lcash only [g.small], by rw [Rig.test,Fintype.sum_unique]; exact a.free,
    cold_cap (by norm_num) (by intro; lcash only) (by lcash only)
      (a.mail g) (a.sensors g) le_rfl⟩

/-- Decode lower bound via tying low to filler. -/
theorem income (cz : Cubic v z.signal) (cf : Cubic v f.signal)
    (big : 4 * HR.rad K ≤ exp v)
    (full : f.desk.e = lanes (N × Fin t.L) * log (chest K v).card) :
    s.low.e z.batch ≤ t.eu K N * a.y.H a.Y + 4 := by
  let X := (z.signal ∘ Prod.fst - f.signal ∘ Prod.snd) ∘ a.p
  let r := a.y.reveal X
  have decode : r.k.H a.Y = r.k.e :=
    full_signal fun k c =>
      a.decode k (r.kernel.carry.trans c)
        (r.kernel.vanish.carry (c.comp X))
  have lo : a.y.e - a.y.H X ≤ a.y.H a.Y := by
    rw [←r.kernel.e,←decode]
    exact r.holds.bound a.Y
  have nn := (t.eu_pos (K := K) N).le
  have cx : Cubic (v+1) X := by
    unfold X; rw [sub_eq_add_neg]
    exact ((cz.comp _).add (cf.comp _).neg (by lcash only [exp v,2 * exp v])).comp _
  have b : 4 * HR.rad K ≤ exp (v+1) := by lcash only [big]
  have loss : t.eu K N * a.y.H X ≤ v - rdLog K/2 + 2 := by
    apply (mul_le_mul_of_nonneg_left (cx.cap a.y b) nn).trans
    rw [g.mass]
    lcash only [b]
  have orig : v - rdLog K/2 - 1 ≤ s.low.e f.batch := by
    have i : dimℚ K * (v - rdLog K/2 - 1) ≤ log (chest K v).card := by
      have d : 4 * HR.rad K / exp v ≤ 1 := by lcash only [big]
      cash only [d,(chest_exp big).2]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left i (lane_pos (N × Fin t.L)).le) nn
    rwa [g.mass,←full,g.energy] at h
  cash only [mul_le_mul_of_nonneg_left lo nn,loss,orig,a.entropy g,g.small]

/-- Recover the low wing. -/
theorem recover [Spectrum.WAPI] [IsGalois ℚ K] (fz : s.low.Fly ι v z.batch)
    (hf : f.desk.ht = 0) (j : Swap x.desk x.signal a.rig) (i : Unit) :
    ∃ l ∈ s.low.lot P ι v,
      l.x ≤ (a.bid g hf).credit i (j.shot i) + ε ∧
      l.d ≤ s.low.deficit v z.batch + t.gain x a.rig + ε := by
  let Y := a.rig.sensor i ∘ Prod.snd (α := x.α)
  have m : Mark ι s.low.high s.low.m (j.shot i).pre Y :=
    fz.marked.holds (a.low.comp (j.standby i).holds)
  have c : Cubic v Y := fz.cubic.comp (Prod.fst ∘ a.p ∘ Prod.snd)
  obtain ⟨u,fu,e,h⟩ := Wing.cash_out m c (j.shot i).reveal g.pos
  rw [←g.eu] at e
  rw [←g.hu] at h
  change s.low.e u = t.eu K N * (j.shot i).e at e
  change s.low.h u ≤ t.hu N * (j.shot i).r + ε at h
  refine ⟨_,⟨u,fu,rfl⟩,?_,?_⟩
  · change s.low.cost u ≤ _
    rw [Wing.cost,e,s.low_q,Bid.credit,zero_mul,add_zero]
    change _ ≤ _ - s.p * _ - 0 + ε
    cash only [h]
  · have loss := (a.bid g hf).cap j (t.gain_eq x a.rig) i
    unfold Bid.loss at loss
    change s.low.e z.batch - _ ≤ _ at loss
    change s.low.deficit v u ≤ _
    unfold Wing.deficit
    cash only [loss,e]

end Seeder

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
