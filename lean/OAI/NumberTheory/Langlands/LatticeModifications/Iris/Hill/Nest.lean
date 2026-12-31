module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Ruler

/-!
# The well selected for the satellite and elementary coupon calculations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill

open Wall Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {h : Hill l}

structure Nest (h : Hill l) where
  g : h.Shop
  v : h.Row
  r : ℝ
  κ : ℝ
  B : ℝ
  r₀ : ℝ
  C : ℝ
  γ : ℝ
  mask : Cell S

def Nest.land (n : Nest h) := h.country n.g n.v n.r₀ n.C n.γ n.mask

namespace Nest

variable (n : Nest h)

abbrev cap := Arcade.Allows (R := l.roster Unit) n.r

def Good : Prop := h.Laurel n.g n.v n.r n.κ n.B

def touch (k : Key n.v) (d : ℝ) (x : h.Site) : Prop :=
  k.Hit (h.strings x) (h.label x) d

def fee (k : Key n.v) (d : ℝ) :=
  n.g.well (k.basin d)

def cup (k : Key n.v) (d : ℝ) : Country.Well h.Site where
  shape := n.fee k d
  region := n.touch k d
  ρ := n.land.factor * k.volume n.g

variable {n}

namespace Good

variable (hn : n.Good)

include hn
lemma crown : h.Laurel n.g n.v n.r n.κ n.B := by exact hn

lemma award : n.g.Prize n.v n.r n.κ n.B := hn.crown.prize

lemma valid : n.v.Valid := hn.award.valid

lemma factor : 0 < n.land.factor := by
  have h₁ := hn.crown.scale
  have h₂ := hn.valid.native.jacobian_pos
  rw [hn.crown.w] at h₂
  have h₃ := h.shape.dim.factorial_pos
  change 0 < n.g.scale / (h.shape.dim.factorial : ℝ) / h.w.jacobian
  exact div_pos (div_pos h₁ (by exact_mod_cast h₃)) h₂

lemma gross {x} (hx : 0 < x) : 0 ≤ n.land.gross x :=
  mul_nonneg (pow_nonneg hx.le _) hn.crown.gross

variable (k : Key n.v)

lemma height (d : ℝ) (x : h.Site) :
    n.fee k d x = (k.basin d).height (h.strings x) (h.label x) := by
  unfold fee
  rw [hn.crown.well]; rfl

lemma range {d} (hd : n.cap d) (x : h.Site) : n.fee k d x ∈ Set.Icc 0 d := by
  rw [hn.height]
  have h := k.valid' hn.valid hd
  exact ⟨h.height_nonneg .., h.height_le ..⟩

lemma full {d} (hd : n.cap d) {x} (hx : n.touch k d x) : n.fee k d x = d := by
  rw [hn.height]
  exact k.full hn.valid hd hx

lemma down {d d'} (le : d ≤ d') {x} (hx : n.touch k d' x) : n.touch k d x :=
  k.hit_mono hn.valid le hx

lemma vol_nonneg : 0 ≤ k.volume n.g := by
  unfold Key.volume
  rw [hn.crown.μ, hn.crown.vol]
  let := (l.setting Unit).action
  refine div_nonneg ((l.setting Unit).plaques.nonneg k.ok.1) ?_
  unfold volume
  exact MeasureTheory.measureReal_nonneg

lemma filled {y d u} (hd : n.cap d) (hr : d ≤ n.r₀) (hy : 0 < y) (hu : u ≤ n.κ*y) :
    n.land.Filled (n.cup k d) y d u where
  nonneg := mul_nonneg hn.factor.le (hn.vol_nonneg k)
  range := hn.range k hd
  peak _ hx := hn.full k hd hx
  earns a ha := by
    have e := k.earned hn.award hy hd ⟨ha.1,ha.2.trans hu⟩
    rw [hn.crown.w] at e
    exact e
  covers a ha := by
    refine ⟨k.basin d, k.valid' hn.valid hd, ⟨k.spot,rfl⟩,
      hn.crown.w, hr,a,ha.1,rfl,?_⟩
    change a • n.g.well _ = _
    rw [hn.crown.well]

variable (pad : Pad n.v)

lemma change_spec {s t a} (hs : n.cap s) (ht : n.cap t) (le : s ≤ t) (ha : 0 < a)
    (i : pad.I) (x : h.Site) :
    pad.changeOne n.g s t a i x ∈ Set.Icc 0 ((t-s)*a) ∧
      (0 < pad.changeOne n.g s t a i x → n.touch (pad.root i) s x) ∧
      (n.touch (pad.root i) t x → pad.changeOne n.g s t a i x = (t-s)*a) := by
  rw [Pad.changeOne_apply, ← fee, ← fee, mul_comm _ a]
  have e := (pad.root i).diff hn.valid hs ht le (h.strings x) (h.label x)
  rw [← hn.height, ← hn.height] at e
  obtain ⟨nn,ub,hit⟩ := e
  refine ⟨⟨mul_nonneg ha.le nn,mul_le_mul_of_nonneg_left ub ha.le⟩,
    fun pos => hit ((mul_pos_iff_of_pos_left ha).mp pos), ?_⟩
  intro hx
  rw [hn.full _ ht hx, hn.full _ hs (hn.down _ le hx)]

lemma all_range {a d} (ha : 0 ≤ a) (hd : n.cap d) (x : h.Site) :
    pad.all n.g d a x ∈ Set.Icc 0 (Fintype.card pad.I * a * d) :=
  Pad.range_blend _ ha x (fun i => hn.range (pad.root i) hd x)

lemma adjust_range {a d d'} (ha : 0 ≤ a) (hd : n.cap d) (hd' : n.cap d') (le : d' ≤ d)
    (i : pad.I) (x : h.Site) :
    pad.adjust n.g d d' a i x ∈ Set.Icc 0 (Fintype.card pad.I * a * d) := by
  classical
  rw [Pad.adjust_eq]
  apply Pad.range_blend _ ha
  intro j
  split
  · exact Set.Icc_subset_Icc_right le <| hn.range _ hd' x
  · exact hn.range _ hd x

end Good
variable (n)

/--
Interaction of keys with contacts; a property the geometric fans will supply.

The `inner` field says: when the root and satellite touch the corresponding
keys at the given depth, we can adjust the satellite to actually make contact.
We encode this as a rule about fees.
-/
structure Fragrant (pad : Pad n.v) (Ω : Cell S) (δ ε : ℝ) : Prop where
  valid : pad.batch.Valid
  loss : n.B * pad.batch.loss n.g.μ ≤ δ
  apart {t} : 0 < t → ∀ x i j,
    n.touch (pad.root i) t x → n.touch (pad.root j) t x → i = j
  near (i) : n.land.area Ω - ε ≤ (pad.inner i).volume n.g
  far (i) : (pad.outer i).volume n.g ≤ n.land.area Ω + ε
  outer (i) {t} (ht : 0 < t) {x y} :
    n.touch (pad.root i) t x → n.land.hit Ω t (x,y) → n.touch (pad.outer i) t y
  inner (i) {t} (ht : 0 < t) (f g : Fee (h.Site × h.Site))
    (bad : ∀ x y, f (x,y) < g (x,y) →
      n.touch (pad.root i) t x ∧ n.touch (pad.inner i) t y)
    (good : ∀ x y y', n.land.hit Ω t (x,y') → g (x,y) ≤ f (x,y')) :
    n.land.sufficient f g

end Nest
end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Hill
