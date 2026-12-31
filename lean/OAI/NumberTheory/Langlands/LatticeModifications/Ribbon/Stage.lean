module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Berry
import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Flag
import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Wages

/-!
# Sector earnings

At each stage and choice of measure with the required marginals.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open AG Wall Peak Pillar PIT Supply ClockData _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {s : Spire l}
    {t : EaglePath s} {Ω : Set (Offset S.n K)} {σ : Summit t Ω}
variable {I : Type} {M : Machine I}

namespace Course
variable (C : Course σ M)
variable {L : Lamps M} {P : C.arena.Envelope L} {k : C.arena.Pick}

def wall (w : Qty) (j : ℚ) : S.clock.PeakWidth :=
  C.feather.paint (C.arena.st.here w, j)

lemma weak {w j f} (h : beam C.arena w j f) :
    σ.estate.H C.i (C.wall w j) (C.bill f) ∈
      (σ.F.bunker.M C.i).special.gd.weak := by
  have h := h.2.2.2
  rw [Counter.H_apply, width_form, form, ← Mount.tag_qr] at h
  change t.air.grade (σ.X C.i) (C.wall w j) -
    (σ.X C.i).farm.cl (C.bill f) ∈ _
  rw [wall, ← Airspace.mount_nominal _ _ _ C.d]
  exact h

lemma gross (h : σ.Sound) {ν} (avg : σ.A.D.Average ν) (w j) :
    (σ.orchard ν).gross (C.wall w j) = C.nominal w j := by
  rw [h.gross avg, PeakWidth.raw, wall, Feather.paint_total, Feather.paint_ap]
  rfl

lemma pigment_of {ν} (q) (w j) :
    pigment (⟨_, σ.orchard ν, C.prices.reprice (σ.sale ν), q⟩ : Arena.Month P k)
      w j = C.wall w j :=
  C.feather.pigment_nominal C.arena.m _

lemma full (h : σ.Sound) {ν} (avg : σ.A.D.Average ν)
    {a : Arena.Month P k} (ht : C.Tinted a ν) (w j) :
    Full a w j (C.nominal w j) := by
  obtain ⟨one, q, rfl⟩ := ht
  intro
  rw [C.pigment_of, ← mul_assoc, one, one_mul]
  exact C.gross h avg ..

lemma to_fare {ν} {a : Arena.Month P k} (ok : a.Valid)
    (ht : C.Tinted a ν) {w j f g r}
    (step : 0 < j → σ.estate.wide (C.wall w j) → beam C.arena w j f →
      σ.F.bunker.fee C.i (C.bill g) ≤ σ.F.bunker.fee C.i (C.bill f) ∧
      Edge (σ.orchard ν) (C.wall w j) (σ.F.bunker.fee C.i (C.bill f))
        (σ.F.bunker.fee C.i (C.bill g)) r) :
    Fare a w j f g r := by
  intro bf _
  have wide : a.O.wide (pigment a w j) := ok.wide bf.1
  obtain ⟨one, q, rfl⟩ := ht
  rw [C.pigment_of] at wide ⊢
  obtain ⟨h, k⟩ := step bf.1.pos wide bf
  exact ⟨h, r, by rw [← mul_assoc, one, one_mul], k⟩

variable [Serre.Available.{0}] {a : Arena.Appointment P} {r : ℝ}

lemma total (h : σ.Sound) (hw : Wages a r)
    (hp : ∀ k, ∃ ν, σ.A.D.Average ν ∧ C.Tinted (a.month k) ν) (w j) :
    Total C.arena P.reader w j (r * C.nominal w j) :=
  hw.total fun k => by
    obtain ⟨_, avg, ht⟩ := hp k
    exact C.full h avg ht w j

lemma tempo (h : σ.Sound) (hw : Wages a r)
    (ok : ∀ k, (a.month k).Valid)
    {e : σ.F.bunker.Fee C.i} {n : ℝ} {exc : ℝ → ℝ} {w : Qty} {j : ℚ}
    (hp : ∀ k, ∃ ν, σ.A.D.Average ν ∧ C.Tinted (a.month k) ν ∧ (0 < j →
      Sector σ.estate (σ.L ν) (C.wall w j) e n exc)) :
    Tempo C.arena (lease P) P.reader w j (r * C.nominal w j)
      (C.pulse e) n (fun z => r * exc z) := by
  constructor
  · intro z t u f g p q tz
    rw [← mul_sub]
    refine hw.wakes (fun k => ?_)
    obtain ⟨ν, avg, ht, hs⟩ := hp k
    refine C.to_fare (ok k) ht (fun jpos wide bf => ?_)
    rw [← C.gross h avg]
    exact (hs jpos).loose h.policy (h.paid avg.toBalanced) wide p (C.weak bf) q tz
  · intro z t u u' f g p q zt eq
    refine hw.wakes (fun k => ?_)
    obtain ⟨ν, avg, ht, hs⟩ := hp k
    refine C.to_fare (ok k) ht (fun jpos wide bf => ?_)
    exact (hs jpos).tight h.policy (h.paid avg.toBalanced) wide p (C.weak bf) q zt eq

end Course

namespace Course
variable (C : Course σ M)
variable {L : Lamps M} {P : C.arena.Envelope L} {k : C.arena.Pick}

lemma coupon_sector {m : Brocade t.air.shape} (blanket : Blanket σ m)
    {ν} (avg : σ.A.D.Average ν) (legν : Marginal σ ν)
    {b : Bool} {Y : t.D.Rig} (d : σ.Deck b Y C.i)
    {c : m.Seal t.D.A.D} {n U e} (h : m.Prices c n U Y e)
    (hu : IsClopen U) {w : Qty} {j : ℚ} (pos : 0 < j) :
    Sector σ.estate (σ.L ν) (C.wall w j) (d.transplant.fee e) (n : ℕ)
      (fun z => leg t U * m.discharge t.fan (t.air.rows (C.horiz w)) z j) := by
  obtain ⟨c', coupon⟩ := blanket b c
  obtain ⟨port, trade, burst⟩ := coupon n
  have h' := port U h
  have transport (x) (hx : VDivR.Eff x) : VDivR.Effective (d.transplant.fee x) :=
    hx.effective.pull _ _
  constructor
  · exact Nat.cast_pos.mpr n.pos
  · exact transport _ (trade.eff h')
  · have below := transport _ (trade.below h')
    rw [map_sub,map_nsmul,d.scalar] at below
    rw [Nat.cast_smul_eq_nsmul]
    exact below
  intro z f
  have earned := burst ν avg C.i h' d (t.air.rows (C.horiz w)) z j
    (Rat.cast_pos.mpr pos).le f
  dsimp only at earned
  rw [legν _ _ hu] at earned
  rw [← mul_assoc]
  erw [Wall.Bunker.Estate.H, map_smul]
  have L : σ.estate.L C.i (C.wall w j) = t.air.grade (σ.X C.i) (C.wall w j) := rfl
  rw [L, Airspace.grade_apply,wall,Feather.paint_total,Feather.paint_ap]
  exact earned

end Course

public theorem berryAPI [Serre.Available.{0}] : BerryAPI where
  pays {K} _ _ {S p l s t Ω σ I M L C P a r} h good polish meet := by
    have hw := wageAPI.wages polish good meet.month meet.area
    constructor
    · exact C.total h hw (fun k => by
        obtain ⟨_, avg, ht, _⟩ := meet.picks k
        exact ⟨_, avg, ht⟩)
    intro m blanket b Y d c n U e price hu w j
    refine C.tempo h hw meet.month (exc := fun z => _) fun k => ?_
    obtain ⟨_, avg, ht, legν⟩ := meet.picks k
    exact ⟨_, avg, ht, fun pos => C.coupon_sector blanket avg legν d price hu pos⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
