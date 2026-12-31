module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Bunch

/-!
# Shipping plan
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open ArithmeticGeometry.Langlands.Marker _root_.MeasureTheory ProbabilityTheory Filter _root_.Finset
open scoped Classical NNReal

variable {p : Nat.Primes} {F : GField} {ι W : Type} [Fintype ι] [AddCommGroup W] [Finite W]
  {I J : Type} [Fintype I] [Fintype J]

/-- Clip pair error for tag energy at most d. -/
def Copy (f : ℝ → ℝ) (d : ℕ) (e : ℝ) : Prop :=
  ∀ {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ] {v : ℝ≥0}, (v:ℝ) ≤ d →
    MeasurePreserving Prod.fst μ (gaussianReal 0 v) →
    MeasurePreserving Prod.snd μ (gaussianReal 0 1) →
    (∫ t, t.1 * t.2 ∂μ) ≤ (∫ t, f t.1 * f t.2 ∂μ) + e/2

lemma eventually_copy (d : ℕ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ R in atTop, ∀ {f η}, Clip f R η → η ≤ R⁻¹ → Copy f d e := by
  filter_upwards [eventually_covariance (Ω := ℝ × ℝ) (max 1 (d:ℝ)) (half_pos he)] with R hr
  intro f η hf hl μ _ v hv hx hy
  have hh := (abs_le.mp (hr η hl hf hx hy (hv.trans (le_max_right ..)) (le_max_left ..))).1
  linarith

namespace Port



variable (P : Port p F ι W)

structure Ink : Prop where
  carries u y : P.a.Q.Carries ((P.ink u).pairGrid (P.ink y))
  small {u : Tag ι W} {d} : u.Valid → u.Small d →
    ∃ v : ℝ≥0, (P.ink u).law = gaussianReal 0 v ∧ (v:ℝ) ≤ d
  one {u : Tag ι W} : u.Unit → (P.ink u).law = gaussianReal 0 1
  covers {u y : Tag ι W} : u.Valid → y.Unit → u.Covers y → (P.ink u).pair (P.ink y) = 1
  cross {u y : Tag ι W} : u.Cross y → 0 ≤ (P.ink u).pair (P.ink y)

abbrev BillLeaf (F : GField) (ι W : Type) [AddCommGroup W] := Leaf F (Tag ι W)

def Heat (f : ℝ → ℝ) (u y : Tag ι W) (V e load hit : ℝ) : Prop :=
  hit ≤ 2 * Book.cov f (P.ink u) (P.ink y) - load * V + e

structure Voltage (f : ℝ → ℝ) (u : Tag ι W) (d : ℕ) (V e : ℝ) : Prop where
  watt : Watt (P.ink u).law f V
  high {y : Tag ι W} : y.Unit → u.Covers y → P.Heat f u y V e (d:ℝ)⁻¹ 1
  low {y : Tag ι W} : y.Unit → u.Cross y → P.Heat f u y V e 0 0

variable {P}


lemma Ink.voltage (h : P.Ink) {u : Tag ι W} {f d e R η}
    (hd : 0 < d) (hu : u.Valid) (hs : u.Small d) (hf : Clip f R η) (he : Copy f d e) :
    ∃ V, P.Voltage f u d V e := by
  obtain ⟨v,hl,hv⟩ := h.small hu hs
  have c (y : Tag ι W) (hy : y.Unit) :
      (P.ink u).pair (P.ink y) ≤ Book.cov f (P.ink u) (P.ink y) + e/2 := by
    unfold Book.cov Score.pair
    rw [← Score.law_pairGrid]
    have := P.a.prob ((P.ink u).pairGrid (P.ink y))
    exact he hv ⟨measurable_fst, ((P.ink u).realizes_fst _).law.symm.trans hl⟩
      ⟨measurable_snd, ((P.ink u).realizes_snd _).law.symm.trans (h.one hy)⟩
  refine ⟨varianceOf f v,⟨by rw [hl]; exact hf.watt v, ?_, ?_⟩⟩
  · intro y hy huy
    have dd : 0 < (d : ℝ) := by exact_mod_cast hd
    have : (d:ℝ)⁻¹ * varianceOf f v ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one dd]
      exact (hf.variance_le v).trans hv
    unfold Heat
    linarith [c y hy,h.covers hu hy huy]
  · intro y hy huy
    unfold Heat
    linarith [c y hy,h.cross huy]


lemma Ink.watt_unit (h : P.Ink) {u : Tag ι W} (hu : u.Unit)
    {r : Round} (hr : r.Fit) :
    Watt (P.ink u).law r.f (m2 r.f) := by rw [h.one hu]; exact hr.watt

variable (P) (v : FinPlace F) (c : I → BillLeaf F ι W) (r : Rates) (l : ℝ)

structure Open : Prop extends P.Priced v, P.Ink where
  serves : P.Serves

structure Safe : Prop extends P.Open v, r.Tuned F l, Leaf.Fits v c l r.round.Q P.w where
  raw i : (c i).tag.Unit

def Cuts (x : ℕ → I → P.a.C) : Prop :=
  ∀ t ∈ r.round.steps, ∀ i, (P.a.I.reader (P.ink (c i).tag).grid).Reads
    (fun y => P.slot ((c i).leg l (r.round.θ t + r.round.f y))) (x t i)

def Fair : Prop :=
  ∀ {x}, P.Cuts c r l x → P.a.Paid r (Leaf.entries v c) x

variable {P v c r l}

omit [Fintype J] in
lemma Safe.packet (h : P.Safe v c r l) (g : I → J) [DecidableEq J] (j : J) :
    P.Safe v (packets g j c) r l :=
  ⟨h.toOpen,h.toTuned,h.toFits.packet g j,fun _ => h.raw _⟩

lemma fair_packets [DecidableEq J] (g : I → J)
    (hd : ∀ i j, g i ≠ g j → Leaf.d v (c i) (c j) = 0)
    (hf : ∀ j, P.Fair v (packets g j c) r l) : P.Fair v c r l := by
  intro x hx
  refine Arena.paid_packets g fun j => ?_
  rw [Leaf.packets_entries v c g hd]
  exact hf j (fun t ht _ => hx t ht _)


end Port

namespace Book

variable {Z : Type} (b : Book J) (v : FinPlace F) (c : I → Leaf F Z) (r : Rates)
  (g : I → J) [DecidableEq J] (k : J → Bunch)

/-- A block plan, after assigning blocks. -/
structure Plan : Prop extends b.Law r.δ where
  tied j : (k j).Tied v (packets g j c)
  breadth j : b.width j = (k j).width (packet g j)
  vertical j : b.rod j = (k j).rod v.p
  interior j : b.row j = (k j).row
  close i m : i ≠ m → b.d (g i) (g m) ≤ Leaf.d v (c i) (c m)
  across i m : g i ≠ g m → Leaf.d v (c i) (c m) = b.d (g i) (g m)
  sticker i : b.fee (g i) + r.rate + 3*r.ε ≤ (c i).fee
  tight : b.Tight r.δ r.ρ r.round.Q r.ε

variable {b v c r g k}

namespace Plan

variable (h : b.Plan v c r g k)
include h

lemma amount (j : J) :
    ∑ i : packet g j, (c i).amp = b.width j := by
  rw [h.breadth]; exact (h.tied j).width

lemma total (Q : ℝ) : ∑ j, b.width j * Q = Leaf.capacity c Q := by
  simp_rw [← h.amount]
  rw [← sum_mul,Leaf.capacity,← Fintype.sum_fiberwise g (fun i => (c i).amp)]


lemma step {l} (hc : Leaf.Combed v c l) (a b : J) :
    ∃ j : ℤ, (k b).x = (k a).x + j * logPrime v.p := by
  rw [← (h.tied a).x (h.tied a).nonempty.some,← (h.tied b).x (h.tied b).nonempty.some]
  exact hc.step _ _

lemma distance {a m} (i : packet g a) (j : packet g m)
    (ne : (c i).point ≠ (c j).point) :
    b.d a m ≤ Leaf.d v (c i) (c j) := by
  simpa only [i.prop,j.prop] using h.close _ _ (ne ∘ congrArg (fun y => (c y).point))

lemma posted {l} (hc : Leaf.Combed v c l) (j : J) :
    b.Posted r j (packets g j (Leaf.entries v c)) := by
  refine ⟨h.amount j,fun i => (hc.pos i).le,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [h.vertical]; exact (h.tied j).rod _ _
  · refine (Leaf.sound v c).depth b j g h.amount i ?_ ?_
    · rw [h.vertical,h.interior]
      exact (h.tied j).inside i
    · intro m ne t
      rw [h.across,i.prop,t.prop]
      rw [i.prop,t.prop];exact ne.symm
  · simpa only [i.prop, packets, Leaf.entries] using h.sticker i

end Plan
end Book


namespace Port

variable (P : Port p F ι W) (v : FinPlace F) (c : I → BillLeaf F ι W)
  (r : Rates) (l : ℝ) (b : Book J) (g : I → J) [DecidableEq J]
  (k : J → Bunch) (u : Tag ι W) (V e : ℝ)

/-- Checkout of one bunch. -/
def Covers (z : Bunch) : Prop :=
  ∃ R H D ε η C, P.Checkout (z.patch v c) r.round (r.rate+r.ε) r.ρ l R H D ε η C

/-- Plan completes to an offer with choice of a common pulse,
  voltage bound and color-tag relations. -/
structure Offer : Prop extends b.Plan v c r g k where
  watt : Watt (P.ink u).law r.round.f V
  warm : b.Warm e r.ε
  color j :
    ((∀ i m : packet g j, (c i).tag = (c m).tag) ∧
      (b.bonus j ≠ 0 → ∀ i : packet g j,
        P.Heat r.round.f u (c i).tag V e (b.load j) (b.hit j))) ∨
    (b.bonus j = 0 ∧ b.Mild r.round.Q r.ε ∧
      P.Covers v (packets g j c) r l (k j))

def fleet : Fleet P.a J where
  hull j := P.hull (k j) (packets g j c) l
  S := P.ink u
  V := V
  η := e
  C := Leaf.capacity c r.round.Q

variable {P v c r l b g k u V e}


lemma Safe.balance (ph : P.Safe v c r l) {z : Bunch} (hz : z.Tied v c) (y : ℝ) :
    ∃ w, (P.row z v c l).Balanced r.ρ r.round.T w ∧ y ≤ w.val := by
  rw [ph.curvature]
  exact ph.toPriced.balance hz ph.toFits y

lemma Safe.insured (ph : P.Safe v c r l) {z : Bunch} (hz : z.Tied v c)
    (hc : P.Covers v c r l z) :
    ∃ w, (P.row z v c l).Insured r.ρ r.round.T r.round.N r.round.f (r.rate+r.ε) w := by
  obtain ⟨_,_,_,_,_,C,h⟩ := hc
  obtain ⟨w,hb,hw⟩ := ph.balance hz (z.rod p * C * r.round.Q)
  have := hz.nonempty
  exact ⟨w,ph.serves h hb hw⟩

namespace Offer

variable (h : P.Offer v c r l b g k u V e) (ph : P.Safe v c r l)
include h ph

lemma ready : (P.fleet c r l g k u V e).Ready b r := by
  refine ⟨h.toLaw,?_,h.tight,h.warm,(h.total _).le,h.watt⟩
  refine ⟨ph.cap,ph.unit,fun j => ?_,fun i j => ?_⟩
  · rw [ph.toTuned.width]
    exact ph.hull_rail (h.tied j) (ph.packet g j).toCombed ph.wide.le
  exact ph.toPriced.cross (h.tied i) (ph.packet g i).toCombed
    (h.tied j) (ph.packet g j).toCombed ph.wide.le
    (h.step ph.toCombed i j) h.distance


lemma cargo (j) : (P.fleet c r l g k u V e).Cargo b r j
    (P.row (k j) v (packets g j c) l) := by
  have hj := ph.packet g j
  refine ⟨?_,?_,(h.interior j).symm,?_,?_,?_⟩
  · rw [h.breadth,ph.toTuned.width]
    change _ * ((k j).amp * grain F l) = _
    rw [Bunch.width]
    ring
  · rw [h.vertical,ph.eq]; rfl
  · intro z hz
    rw [h.breadth]
    exact ph.hull_eq (h.tied j) hj.toFits hz
  · obtain ⟨w,hw,_⟩ := hj.balance (h.tied j) 0; exact ⟨w,hw⟩
  rcases h.color j with ⟨same,hot⟩|⟨dry,mild,hc⟩
  · let i := (h.tied j).nonempty.some
    exact .inl ⟨P.ink (c i).tag, ph.watt_unit (ph.raw i) ph.fits,
      fun m => congrArg P.ink (same m i), ph.carries _ _, fun e => hot e i⟩
  · exact .inr ⟨fun i => ph.watt_unit (ph.raw i) ph.fits,dry,mild,hj.insured (h.tied j) hc⟩

theorem fair : P.Fair v c r l := by
  intro x hx
  refine Arena.paid_ship ph.toOk g (h.ready ph) (h.posted ph.toCombed)
    (fun j => ⟨_, h.cargo ph j,?_⟩)
  intro t ht i
  simp_rw [rail_eq (h.tied j)]
  exact hx t ht i

end Offer
end Port
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
