module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Connection
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Arithmetic tickets for incidence packets

On a geometric link the difference between pins recovers the log prime
to high accuracy. The mesh is fine enough that **one prime tag per edge**
suffices, even per aggregated edge if there is a strong connection.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real

variable {K : GField} {ι : Type} {Q : Meshed K.G ι}

namespace Meshed

/-- Vertex labels, using the left endpoint as slope. -/
abbrev pins (Q : Meshed K.G ι) [Fintype ι] : Packets.Pins K where
  I := Q.Vert
  label := Q.label
  slope z := (Q.seg z).lo

lemma Good.pin_mem [Fintype ι] (h : Q.Good) (z) : Q.pins.slope z ∈ Q.I :=
  Seg.mem_mono (h.seg_le z) (h.seg_pos z).lo_mem

abbrev row [Fintype ι] (Q : Meshed K.G ι)
    {C : Ac.{0}} [Abel C] {X : C} (e : Layout X Q.Vert) :
    Packets.Row K X := ⟨Q.pins, e⟩

end Meshed

namespace Route

variable {V κ : Type}
variable (P : Route V K.G)

structure Screen (bad : Set (FinPlace ℚ)) (T : ℝ) [Fintype V] : Prop where
  precision : P.η ≤ exp (-(T^2))
  prime (v) : v ∈ P.active →
    ∃ p : FinPlace ℚ, log p.q = P.logP v ∧ p ∉ bad ∧
      ∃ g : AbsGal ℚ, ∀ x, K.proj (g * p.aFrob * g⁻¹) * x = P.frob v x
  total (p : FinPlace ℚ) : log p.q ∈ Set.Icc (T/2) (2*T) →
    ∑ v ∈ P.places (log p.q), P.n v = 1

/-- Edge tagging, required to be correct on links. -/
def Ticket (Q : Meshed K.G ι) (U : Meshed K.G κ) (tag : Q.Vert × U.Vert → FinPlace ℚ) :
    Prop :=
  ∀ ⦃z i v⦄, P.Link Q U z i v → log (tag (z,i)).q = P.logP v

variable {P} {bad : Set (FinPlace ℚ)} {T : ℝ}
variable {U : Meshed K.G κ} {tag : Q.Vert × U.Vert → FinPlace ℚ}

lemma q_gt_one (p : FinPlace ℚ) : (1 : ℝ) < p.q := by
  rw [p.q_rat]
  exact_mod_cast p.p.property.one_lt

lemma q_pos (p : FinPlace ℚ) : (0 : ℝ) < p.q :=
  zero_lt_one.trans (q_gt_one p)

lemma weight_pos (p : FinPlace ℚ) : 0 < Packets.weight p :=
  div_pos (Real.log_pos (q_gt_one p)) (q_pos p)

lemma prime_eq {p p' : FinPlace ℚ} (he : log p.q = log p'.q) : p = p' := by
  have h := congrArg exp he
  rw [exp_log (q_pos _), exp_log (q_pos _), p.q_rat, p'.q_rat] at h
  apply FinPlace.p_injective
  apply Subtype.ext
  exact_mod_cast h

lemma Ticket.iff (t : P.Ticket Q U tag)
    {z i v} (l : P.Link Q U z i v) (p : FinPlace ℚ) :
    tag (z,i) = p ↔ P.logP v = log p.q := by
  rw [← t l]
  exact ⟨fun h => by rw [h], prime_eq⟩

namespace Screen

variable [Fintype V] (s : P.Screen bad T)
include s

lemma groupTicket {J : Type} {k : Q.Vert → J}
    (unique : ∀ z z' i v v', k z = k z' → P.Link Q U z i v → P.Link Q U z' i v' →
      P.logP v = P.logP v') :
    ∃ t : U.Vert × J → FinPlace ℚ, P.Ticket Q U (fun e => t (e.2, k e.1)) := by
  have get (i j) : ∃ p : FinPlace ℚ, ∀ z v, k z = j →
      P.Link Q U z i v → log p.q = P.logP v := by
    by_cases h : ∃ z v, k z = j ∧ P.Link Q U z i v
    · obtain ⟨z, v, rfl, l⟩ := h
      obtain ⟨p, hp, _⟩ := s.prime v l.active
      exact ⟨p, fun z' v' he l' => hp.trans (unique z z' i v v' he.symm l l')⟩
    · exact ⟨Classical.ofNonempty, fun z v he l => (h ⟨z, v, he, l⟩).elim⟩
  choose p hp using get
  exact ⟨Function.uncurry p, fun z i v l => hp i _ z v rfl l⟩

lemma ticket (hp : P.Ranged) (g : Q.Good) (q : Q.Fine P.η) (u : U.Fine P.η) :
    ∃ tag, P.Ticket Q U tag := by
  obtain ⟨t, ht⟩ := s.groupTicket (U := U) (k := fun z : Q.Vert => z) (by
    rintro z z' i v v' rfl l l'
    exact hp.unique q u (l.overlap g) (l'.overlap g))
  exact ⟨_, ht⟩

lemma strongTicket {J : Type} {k : Q.Vert → J} (c : P.StrongConnection Q U k) :
    ∃ t : U.Vert × J → FinPlace ℚ, P.Ticket Q U (fun e => t (e.2, k e.1)) :=
  s.groupTicket fun z z' i v v' he l l' =>
    c.unique z z' i v v' he (l.overlap c.lowGood) (l'.overlap c.lowGood)

variable [Fintype ι] [Fintype κ]

lemma link (t : P.Ticket Q U tag)
    (q : Q.Good) (u : U.Fine P.η) {z i v} (l : P.Link Q U z i v) :
    Packets.Link bad T Q.pins U.pins z i (tag (z,i)) := by
  obtain ⟨p, hp, hgood, g, hg⟩ := s.prime _ l.active
  obtain rfl := (t.iff l p).mpr hp.symm
  refine ⟨hgood, ⟨g, (hg _).trans l.label⟩, ?_⟩
  change |(U.seg i).lo + _ - (Q.seg z).lo| ≤ _
  have hc := l.sub_mem (q.seg_pos z).lo_mem
  rw [hp, abs_of_nonpos (sub_nonpos.mpr (le_sub_iff_add_le.mp hc.1))]
  apply le_trans _ ((u.seg_span i).trans s.precision)
  rw [Seg.span]
  linarith only [hc.2]

lemma weightLink (t : P.Ticket Q U tag)
    (q : Q.Good) (u : U.Fine P.η) {z i} (h : 0 < P.weight Q U z i) :
    Packets.Link bad T Q.pins U.pins z i (tag (z,i)) := by
  obtain ⟨_, l⟩ := exists_link_of_weight_ne h.ne'
  exact s.link t q u l

end Screen
end Route
end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

/-!
# The incidence weight at one prime

Given edge tags correct wherever linked, bound the row share at a
given prime by its weight times
* inverse horizontal length (at a low vertex),
* exp(hi) over vertical length (at a high vertex, using the low
  partner for these lengths).

With all-label high partner we also get exact formulas from low
vertices at all primes in a suitable inner window. This includes
when using normalized probabilities from the low vertices, and
we control the proportionality factors.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route

open Real Finset Classical

variable {K : GField} {V ι κ : Type} [Fintype V]
variable {P : Route V K.G} {Q : Meshed K.G ι} {U : Meshed K.G κ}
variable {tag : Q.Vert × U.Vert → FinPlace ℚ}
variable {bad : Set (FinPlace ℚ)} {T : ℝ}

namespace Connection

variable (c : P.Connection Q U)
include c

omit [Fintype V] in
lemma trimFactor (hp : P.Good) :
    1 / 2 ≤ P.factor Q.toSide U.toSide :=
  le_trans (by linarith only [hp.Rτ_tiny])
    (factor_lower hp c.low.low.toGood (c.low.low.ord hp.toValid) c.high.high)

omit [Fintype V] in
lemma trimErr (hp : P.Good) :
    |P.factor Q.toSide U.toSide - 1| ≤ 3 * P.ε := by
  have hh := factor_lower hp c.low.low.toGood (c.low.low.ord hp.toValid) c.high.high
  have he : P.R * P.τ ≤ P.ε := by simpa using hp.ε_large 1 (by decide)
  rw [abs_of_nonpos (sub_nonpos.mpr
    (factor_upper hp c.low.low.toGood c.high.high.toGood))]
  linarith only [hh, he]

section low

variable [Fintype κ]

private lemma low_formula (t : P.Ticket Q U tag) (z) (p : FinPlace ℚ) :
    ∑ i ∈ univ.filter (fun i => tag (z,i) = p), P.weight Q U z i =
      Q.lowMass P.vol z * (P.factor Q.toSide U.toSide / U.horiz * Packets.weight p *
        ∑ v ∈ (P.lowStar U.toSide (Q.seg z).lo (Q.label z)).filter
          (P.logP · = log p.q), P.n v) := by
  have he := c.cut.test c.lowGood c.highGood (c.lowGood.seg_pos z).lo_mem
    (fun i => if tag (z,i) = p then 1 else 0)
    (fun v => if P.logP v = log p.q then 1 else 0)
    (fun i v l => by simp only [t.iff l p])
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at he
  rw [he, mul_sum (a := _ * Packets.weight p)]
  refine congrArg (_ * ·) (sum_congr rfl fun v hv => ?_)
  rw [lowShare, (mem_filter.mp hv).2, exp_neg, exp_log (q_pos _),
    Packets.weight, div_eq_mul_inv (log _)]

lemma low_full (t : P.Ticket Q U tag) (s : P.Screen bad T)
    (all : ∀ g, g ∈ U.S) (z) (p : FinPlace ℚ)
    (hp : log p.q ∈ Set.Icc (T/2) (2*T))
    (hi : (Q.seg z).lo - log p.q ∈ U.I) :
    ∑ i ∈ univ.filter (fun i => tag (z,i) = p), P.weight Q U z i =
      Q.lowMass P.vol z * (P.factor Q.toSide U.toSide / U.horiz * Packets.weight p) := by
  have he : (P.lowStar U.toSide (Q.seg z).lo (Q.label z)).filter
      (P.logP · = log p.q) = P.places (log p.q) := by
    ext v
    rw [mem_filter, mem_lowStar, mem_places]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, h.2.symm ▸ hi, all _⟩, h.2⟩⟩
  rw [c.low_formula t, he, s.total p hp, mul_one]

lemma low_le (t : P.Ticket Q U tag) (hp : P.Ranged) (z) (p : FinPlace ℚ) :
    ∑ i ∈ univ.filter (fun i => tag (z,i) = p), P.weight Q U z i ≤
      Q.lowMass P.vol z * (U.horiz⁻¹ * Packets.weight p) := by
  rw [c.low_formula t]
  apply mul_le_mul_of_nonneg_left _ (c.lowGood.lowMass_pos hp.vol_pos _).le
  have o := (c.thin hp).toOpen
  apply le_trans (mul_le_of_le_one_right (mul_nonneg
    (div_nonneg o.factor.le c.highGood.horiz_pos.le) (weight_pos p).le) ?_)
  · rw [← one_div]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right o.factor_le c.highGood.horiz_pos.le) (weight_pos p).le
  · exact (sum_le_sum_of_subset_of_nonneg (fun v hv =>
        mem_places.mpr ⟨(mem_lowStar.mp (mem_filter.mp hv).1).1, (mem_filter.mp hv).2⟩)
        (fun v _ _ => (hp.npos v).le)).trans (hp.sum_le (log p.q))

/-- Exact rate for far probed primes. -/
lemma low_rate (t : P.Ticket Q U tag) (s : P.Screen bad T)
    {Reg} (hp : P.Regular Reg) (reg : Reg U.S) (he : P.ε ≤ 1 / 2)
    (all : ∀ g, g ∈ U.S) (z) :
    ∃ r : ℝ, |r - U.horiz⁻¹| ≤ 8 * P.ε / U.horiz ∧
      ∀ p : FinPlace ℚ, log p.q ∈ Set.Icc (T/2) (2*T) →
        (Q.seg z).lo - log p.q ∈ U.I →
        ∑ i, ({p} : Set _).indicator (fun _ => P.lowProb Q U z i) (tag (z,i)) =
          r * Packets.weight p := by
  let m := Q.lowMass P.vol z
  let f := P.factor Q.toSide U.toSide
  let x := ∑ i, P.weight Q U z i
  have l := c.light hp reg z
  have hm : 0 < m := l.pos
  have hx : 0 < x := l.sum_pos he
  refine ⟨m * f / x / U.horiz, ?_, ?_⟩
  · rw [← one_div, ← sub_div, abs_div, abs_of_pos c.highGood.horiz_pos]
    apply div_le_div_of_nonneg_right _ c.highGood.horiz_pos.le
    rw [div_sub_one hx.ne', abs_div, abs_of_pos hx, div_le_iff₀ hx]
    calc
      _ ≤ |m * f - m| + |m - x| := abs_sub_le _ _ _
      _ ≤ m * (3 * P.ε) + P.ε * m := by
        rw [← mul_sub_one, abs_mul, abs_of_pos hm, abs_sub_comm m]
        exact add_le_add (mul_le_mul_of_nonneg_left (c.trimErr hp.toGood) hm.le) l.total
      _ ≤ _ := by
        have hh : m ≤ 2 * x := l.half he
        linarith only [mul_le_mul_of_nonneg_left hh hp.ε_pos.le]
  · intro p hp hi
    simp only [Set.indicator, Set.mem_singleton_iff, ← sum_filter, lowProb, toProb]
    rw [← sum_div, c.low_full t s all z p hp hi]
    change m * (f / _ * _) / x = _
    ring

end low

variable [Fintype ι]

lemma high_le (t : P.Ticket Q U tag) (hp : P.Ranged)
    (back : P.HighCut Q.toSide U) (i) (p : FinPlace ℚ) :
    ∑ z ∈ univ.filter (fun z => tag (z,i) = p), P.weight Q U z i ≤
      U.highMass P.vol i * (exp Q.I.hi / Q.vert * Packets.weight p) := by
  have o := (c.thin hp).toOpen
  have he := back.test c.lowGood c.highGood c.cut i
    (fun z => if tag (z,i) = p then 1 else 0)
    (fun v => if P.logP v = log p.q then 1 else 0)
    (fun z v l => by simp only [t.iff l p])
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (c.highGood.highMass_pos hp.vol_pos _).le
  have hr := mul_nonneg (div_nonneg (exp_pos Q.I.hi).le c.lowGood.vert_pos.le)
    (weight_pos p).le
  apply le_trans _ (mul_le_of_le_one_right hr (hp.sum_le (log p.q)))
  rw [mul_sum]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg ?_
    (fun v _ _ => mul_nonneg hr (hp.npos v).le))
  · intro v hv
    obtain ⟨hs, hl⟩ := mem_filter.mp hv
    obtain ⟨ha, hm, _⟩ := mem_highStar.mp hs
    have hw : Packets.weight p = P.logP v * exp (-P.logP v) := by
      rw [Packets.weight, hl, exp_neg, exp_log (q_pos p), div_eq_mul_inv]
    rw [highShare]
    apply mul_le_mul_of_nonneg_right _ (hp.npos _).le
    calc
      _ = (P.factor Q.toSide U.toSide * exp ((U.seg i).rep + P.logP v)) / Q.vert *
          Packets.weight p := by
        rw [hw]
        symm
        calc
          _ = (P.factor Q.toSide U.toSide / Q.vert) *
              (exp ((U.seg i).rep + P.logP v) * exp (-P.logP v)) * P.logP v := by ring
          _ = _ := by rw [← exp_add, add_neg_cancel_right]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((mul_le_of_le_one_left (exp_pos _).le o.factor_le).trans (exp_le_exp.mpr hm.2.le))
        c.lowGood.vert_pos.le) (weight_pos p).le
  · intro v hv
    obtain ⟨hs, hl⟩ := mem_filter.mp hv
    exact mem_places.mpr ⟨(mem_highStar.mp hs).1, hl⟩

end Connection

open Packets.Height

/-- From a single prime bound to any subset. -/
lemma ticket_sum_le {I : Type*} [Fintype I] {w : I → ℝ}
    (tag : I → FinPlace ℚ) (hw : ∀ i, 0 ≤ w i)
    {m c : ℝ}
    (h : ∀ p, ∑ i ∈ univ.filter (fun i => tag i = p), w i ≤ m * (c * Packets.weight p))
    (s : Finset (FinPlace ℚ)) (t : Finset I) (ht : ∀ i ∈ t, tag i ∈ s) :
    ∑ i ∈ t, w i ≤ m * (c * mass s) := by
  rw [mass, mul_sum, mul_sum, ← sum_fiberwise_of_maps_to ht]
  exact sum_le_sum fun p _ => le_trans (sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (subset_univ _)) (fun i _ _ => hw i)) (h p)

lemma mass_nonneg (s) : 0 ≤ mass s := sum_nonneg (fun p _ => (weight_pos p).le)

namespace Connection

variable [Fintype κ] (c : P.Connection Q U)
variable (t : P.Ticket Q U tag)
include c t

lemma low_mass (hp : P.Ranged) (s) (z) (I : Finset U.Vert)
    (hi : ∀ i ∈ I, tag (z,i) ∈ s) :
    ∑ i ∈ I, P.weight Q U z i ≤ Q.lowMass P.vol z * (U.horiz⁻¹ * mass s) :=
  ticket_sum_le _ ((c.thin hp).toOpen.weight_nonneg z) (c.low_le t hp z) s I hi

variable [Fintype ι]

lemma total_mass (hp : P.Ranged) (s : Finset (FinPlace ℚ)) :
    ∑ e ∈ univ.filter (tag · ∈ s), Function.uncurry (P.weight Q U) e ≤
      P.vol * (U.horiz⁻¹ * mass s) := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [Function.uncurry, ← sum_filter]
  apply le_trans (sum_le_sum fun z _ =>
    c.low_mass t hp s z _ (fun i h => (mem_filter.mp h).2))
  rw [← sum_mul, c.lowGood.sum_lowMass]

lemma total_full (sc : P.Screen bad T) (all : ∀ g, g ∈ U.S)
    (s : Finset (FinPlace ℚ))
    (hp : ∀ p ∈ s, log p.q ∈ Set.Icc (T/2) (2*T))
    (hi : ∀ p ∈ s, ∀ x ∈ Q.I, x - log p.q ∈ U.I) :
    ∑ e ∈ univ.filter (tag · ∈ s), Function.uncurry (P.weight Q U) e =
      P.vol * (P.factor Q.toSide U.toSide / U.horiz * mass s) := by
  have hz (z : Q.Vert) :
      ∑ i ∈ univ.filter (fun i => tag (z,i) ∈ s), P.weight Q U z i =
        Q.lowMass P.vol z * (P.factor Q.toSide U.toSide / U.horiz * mass s) := by
    rw [mass, mul_sum, mul_sum, ← sum_fiberwise_of_maps_to
      (g := fun i => tag (z,i)) (t := s) (fun i h => (mem_filter.mp h).2)]
    refine sum_congr rfl fun p h => ?_
    rw [← c.low_full t sc all z p (hp p h)
      (hi p h _ (c.lowGood.pin_mem z)), filter_filter]
    refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
    exact fun i _ => ⟨And.right, fun he => ⟨he.symm ▸ h, he⟩⟩
  rw [sum_filter, Fintype.sum_prod_type]
  simp only [Function.uncurry, ← sum_filter, hz, ← sum_mul, c.lowGood.sum_lowMass]

end Connection

lemma StrongConnection.group_mass
    [Fintype ι] {J : Type} {k : Q.Vert → J} (c : P.StrongConnection Q U k)
    {f : U.Vert × J → FinPlace ℚ} (t : P.Ticket Q U (fun e => f (e.2, k e.1)))
    (hp : P.Ranged) (s) (i) (S : Finset J) (hf : ∀ j ∈ S, f (i,j) ∈ s) :
    ∑ j ∈ S, P.highWeight Q U k i j ≤
      U.highMass P.vol i * (exp Q.I.hi / Q.vert * mass s) := by
  rw [highWeight, sum_groupSum]
  exact ticket_sum_le (fun z => f (i,k z))
    (fun z => (c.thin hp).toOpen.weight_nonneg z i) (c.high_le t hp c.back i)
    s _ (fun z hz => hf _ (mem_filter.mp hz).2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Route
