module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Ledger
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PortBasic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.PortMarked
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract.RefractBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.SignalBasic

/-!
# Clearing the books

Choose port thresholds for cosine cancellation along with the comparison
threshold. Every prepared modulation then centers and earns a receipt.
Apply this to the two test designs.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open Refract UpperRam

private lemma log_pos (q : Nat.Primes) : 0 < Real.log q.val :=
  Real.log_pos (by exact_mod_cast q.prop.one_lt)

private lemma weight_zero {p : Pulse} (hp : p.Basic) (q : Nat.Primes)
    (j : ℕ) (h : p.D ≤ delay q j) : weight p q j = 0 := by
  have e : p.corr (delay q j) = 0 := by_contra fun hn => (hp.support_corr hn).2.not_ge h
  simp [weight, e]

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {S : OpenSubgroup (AbsGal ℚ)} {L : ∀ q, Port K q} {m : Modulation S}

private lemma index_pos (S : OpenSubgroup (AbsGal ℚ)) : (0 : ℝ) < S.toSubgroup.index :=
  Nat.cast_pos.mpr Nat.card_pos

/-- A receipt with ordinary balances. -/
private structure Book (L : ∀ q, Port K q) (Θ : K → ℝ) (m : Modulation S) (x : ℝ) :
    Prop extends Receipt L Θ m x where
  one : S.toSubgroup.index * Θ 1 = m.mass
  ordinary {q c} : m.toll q = .ordinary c →
    0 ≤ debit L Θ m q ∧ ∀ j, credit L Θ m (q,j) = 0

set_option backward.isDefEq.respectTransparency.types false in
private lemma Receipt.book {Θ : K → ℝ} {x} (h : Receipt L Θ m x)
    {ℓ} (hm : m.Good ℓ) (he : S.toSubgroup.index * Θ 1 = m.mass)
    (hr : ∀ q c, m.toll q = .ordinary c → c ≠ 0 →
      ∃ w ∈ ram ((c : ℝ)-1), ∃ z ≠ 2, Cosine (Θ ∘ (L q).loc) (w,1) z) :
    Book L Θ m x := by
  refine ⟨h, he, ?_⟩
  intro q c hc
  rw [debit, m.bill_ordinary hc, ← he, mul_assoc (S.toSubgroup.index : ℝ), ← mul_sub]
  have ha : ∀ y, 0 ≤ y → 0 ≤ Real.log q.val * (S.toSubgroup.index * y) :=
    fun _ hy => mul_nonneg (log_pos q).le (mul_nonneg (index_pos S).le hy)
  obtain rfl | hn := eq_or_ne c 0
  · rw [Nat.cast_zero, mul_zero, sub_zero]
    refine ⟨ha _ (h.visible q).cond_nonneg, fun j => ?_⟩
    have hd : m.D ≤ delay q j := ((hm.ordinary q _ hc).zero rfl).1.le.trans
      (le_mul_of_one_le_left (log_pos q).le (by exact_mod_cast j.pos))
    simp [credit, weight_zero hm.basic.toBasic q j hd]
  · obtain ⟨w, hw, z, hz, hwz⟩ := hr q c hc hn
    have ht : (0 : ℝ) ≤ c-1 := sub_nonneg.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    obtain ⟨hb, hβ⟩ := (h.visible q).cosine ht hw hz hwz
    exact ⟨ha _ (sub_nonneg.mpr (by simpa using hb)), fun _ => by simp [credit, hβ]⟩

private lemma Book.plain {Θ : K → ℝ} {x} (h : Book L Θ m x)
    (ha : ∀ q, ∃ c, m.toll q = .ordinary c) (hp : 0 < m.mass) :
    x ≤ 0 := by
  obtain ⟨a, b, hd, hc, hab⟩ := h.totals
  choose c he using ha
  have hd0 : 0 ≤ a := hasSum_le (fun q => (h.ordinary (he q)).1) hasSum_zero hd
  have hc0 : b = 0 := hc.unique
    (hasSum_zero.congr_fun (fun r => (h.ordinary (he r.1)).2 r.2))
  exact nonpos_of_mul_nonpos_right
    ((le_add_of_nonneg_right (mul_nonneg m.energy_nonneg hd0)).trans (hab.trans_eq hc0)) hp

variable [MeasurableSpace K] [BorelSpace K]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {d : ProbeData ι S} {P : d.I ⊕ d.J → Param (galMask K S)}

private lemma Book.marked {x} (h : Book L (d.theta P m) m x)
    (hd : d.Basic) (hm : m.Good ℓ)
    {q : Nat.Primes} {t : Target S q} {ε} (ht : d.Targeted t ε m)
    {z} (hs : d.Shape P (L q) t z) :
    x ≤ (Real.log q.val * faint ε * q.val^t.n) * m.energy +
      weight m.toPulse q t.n * (glint ε * (L q).gain t * d.flash t z) := by
  obtain ⟨a, b, ha, hb, hab⟩ := h.totals
  have mk := hm.marked _ _ ht.toll
  have ha' : Real.log q.val * (-m.taxMass t.mark) ≤ a := by
    refine hasSum_le ?_ (hasSum_ite_eq q _) ha
    intro r
    by_cases hr : r = q
    · subst r
      rw [ite_eq_left rfl, debit, m.bill_marked ht.toll]
      apply mul_le_mul_of_nonneg_left _ (log_pos q).le
      rw [← sub_sub, ← zero_sub, sub_le_sub_iff_right, sub_nonneg, ← h.one, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs.rent hd hm.basic mk (h.visible q)) (index_pos S).le
    · obtain ⟨_, he⟩ := ht.elsewhere r hr
      rw [ite_eq_right hr]; exact (h.ordinary he).1
  let n : ℕ+ := ⟨_, t.n_pos⟩
  have hb' : b = credit L (d.theta P m) m (q,n) := by
    refine hb.unique (hasSum_single _ ?_)
    rintro ⟨r, j⟩ hne
    by_cases hr : r = q
    · subst r
      have hj : (j : ℕ) ≠ t.n := fun e => hne (Prod.ext rfl (Subtype.ext e))
      rcases le_total (delay q j) m.D with hd' | hd'
      · simp [credit, hs.miss hd hm.basic mk j.pos hj hd']
      · simp [credit, weight_zero hm.basic.toBasic q j hd']
    · obtain ⟨_, he⟩ := ht.elsewhere r hr
      exact (h.ordinary he).2 j
  rw [credit] at hb'
  change b = _ * (weight _ q t.n * beta _ t.n) at hb'
  rw [hs.burst hd hm.basic ht, mul_left_comm, ← mul_assoc (S.toSubgroup.index : ℝ),
    mul_div_cancel₀ _ (index_pos S).ne'] at hb'
  rw [hb'] at hab
  rw [ht.tax] at ha'
  apply le_of_mul_le_mul_right _ ht.pos
  have hg := mul_le_mul_of_nonneg_left ha' m.energy_nonneg
  linear_combination hab + hg

variable [Stabilizers K] [PeriodRings]
    {D : Param K → EulerData ℚ}

public theorem Reads.clearing [Comparison K D] [Supply] (hl : Reads D L) :
    Clearing D L where
  clear := by
    intro ℓ _ ι S d P hd p hp b hb
    obtain ⟨n, hn⟩ := Comparison.compare (D := D) hd.toValid hd.matches'
    choose N hN using fun q => hd.toBasic.port_shift P (L q)
    let A q := max n (N q)
    have book (m : Modulation S) (he : m.toPulse = p) (hm : d.Prepared m A) :
        Book L (d.theta P m) m (b - p.archRate d.k d.sharp) := by
      subst p
      have test : d.Test m n :=
        { hm.toTest with high := fun h h' => (le_max_left ..).trans (hm.high h h') }
      have shift := fun q c hc hne =>
        hN q c ((le_max_right ..).trans (hm.large q c hc hne))
          m hm.basic (hm.resonant q c hc hne)
      have center : d.Centered P m := by
        let q : Nat.Primes := ⟨ℓ, Fact.out⟩
        cases e : m.toll q with
        | ordinary c =>
          exact (shift q c e (fun h => ((hm.ordinary q c e).zero h).2 rfl)).1
        | marked M =>
          exact False.elim ((hm.marked q M e).away rfl)
      obtain ⟨_, hs, hle⟩ := hn m test center
      refine (hl.receipt hm.basic hb hs hle).book test.good ?_ (fun q c h h' => (shift q c h h').2)
      rw [ProbeData.theta_one, hd.toBasic.H_one hm.basic (fun i => (hd.matches' i).dim),
        mul_div_cancel₀ _ (index_pos S).ne']; rfl
    constructor
    · obtain ⟨m, he, hm, ha, hpos⟩ := Supply.ordinary hd.toBasic hd.fittable A hp
      exact sub_nonpos.mp ((book m he hm).plain ha hpos)
    · intro q t z hv hs ε he
      obtain ⟨m, he', hm, ht⟩ := Supply.marked hd.toBasic hd.fittable hv A he hp
      subst p
      rw [add_assoc, ← sub_le_iff_le_add']
      exact (book m rfl hm).marked hd.toBasic hm.toTest.good ht hs

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
