module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Load
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj.Canvas.Vision
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.NarrowBeams
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Balance
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.LensLaw.RightOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Lens pooling with balanced marginals

Balance on scalar subprofiles extends to occupation profiles of cuts,
hence to rank increments. This supplies both the narrow-beam condition on
the pooled lenses, and the sampler's aiming estimates, from PrimeBalance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

open Filter

open _root_.MeasureTheory

variable {K : Sky} {S : Static} {A : Alphabet}
    {ι : Type} [Fintype ι] {D : ι → Shot}
    {X Y : Shape K} {e : ℝ} {F : Surface K S}

/-- First marginal of total lens area approximates Y-mass times X-mass. -/
def Marginal (D : ι → Shot) (X Y : Shape K) (e : ℝ) :=
  ∀ Z : Shape K, Z.Starts X → Z.side = X.side →
    |(∑ i, (D i).area Z Y) - Z.mass * Y.mass| ≤ e * (Z.mass * Y.mass)

namespace Marginal

variable (h : Marginal D X Y e)
include h

lemma total : |(∑ i, (D i).area X Y) - X.mass*Y.mass| ≤ e * (X.mass*Y.mass) :=
  h X (.refl _) rfl

lemma sub {Z} (hm : Shape.Starts Z X) (hs : Z.side = X.side) : Marginal D Z Y e :=
  fun _ hm' hs' => h _ (hm'.trans hm) (hs'.trans hs)

lemma occ (he : 0 ≤ e) (hf : F.Sound) (x : (F.slot X).Cut A) :
    |(∑ i, (D i).contact K (F.occ x) Y.thick) - X.mass * Y.mass * rk x| ≤
      e * (X.mass * Y.mass) := by
  let Z : Shape K := ⟨X.side, F.occ x⟩
  have hm : Z.Starts X := hf.toSlotLaw.occ_le x
  have hx : X.mass * rk x = Z.mass := hf.len_eq x
  rw [mul_right_comm _ Y.mass, hx]
  apply (h Z hm rfl).trans
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hm.mass rfl) Y.mass_nonneg) he

/-- The rank increments transmitted to the pool. The beam hypothesis says
its rank formula is the marginal formula. -/
lemma narrow (hf : F.Sound) (he : 0 ≤ e) (he' : e ≤ 1/2)
    {P : Screen S} (b : Beam (F.slot X) P) (t : ℝ)
    (ht : 0 < t) (ht' : (1-e)*(X.mass*Y.mass) ≤ t)
    (hmarg : ∀ {A : Alphabet} (x : (F.slot X).Cut A),
      t * rk (b.cut x) = ∑ i, (D i).contact K (F.occ x) Y.thick) :
    _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.Narrow b (4*e) where
  nonneg := by positivity
  bound A x y hxy := by
    let Z : Shape K := ⟨X.side, F.occ y - F.occ x⟩
    have ha : (Z.thick + F.occ x).toFun =ᵐ[K.κ] (F.occ y).toFun := by
      filter_upwards [hf.occ_mono hxy] with z hz
      change ((F.occ y z - F.occ x z) ⊔ 0) + F.occ x z = _
      rw [sup_of_le_left (sub_nonneg.mpr hz), sub_add_cancel]
    have hm : Z.Starts X := by
      filter_upwards [ha, hf.toSlotLaw.occ_le y] with z h₁ h₂
      apply le_trans _ h₂
      rw [← h₁]
      exact le_add_of_nonneg_right (Profile.nonneg_apply ..)
    have hx : Z.mass = X.mass * (rk y - rk x) := by
      rw [mul_sub, eq_sub_iff_add_eq]
      change X.side.mass Z.thick + F.len x = F.len y
      rw [hf.len_eq x, hf.len_eq y, ← Side.mass_add]
      exact X.side.mass_congr ha
    have hle : (1+e) * (X.mass*Y.mass) ≤ t * (1+4*e) := calc
      _ ≤ (1-e)*(1+4*e) * (X.mass*Y.mass) :=
        mul_le_mul_of_nonneg_right (by nlinarith) (mul_nonneg X.mass_nonneg Y.mass_nonneg)
      _ ≤ _ := by rw [mul_right_comm]; gcongr
    apply le_of_mul_le_mul_left _ ht
    rw [mul_sub, hmarg, hmarg]
    calc
      _ = ∑ i, (D i).area Z Y := by
        rw [sub_eq_iff_eq_add, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [Shot.area, ← Shot.contact_add_left]
        exact Shot.contact_congr _ ha.symm (.refl _ _)
      _ ≤ (1+e) * (Z.mass * Y.mass) := by
        linarith [(abs_le.mp (h Z hm rfl)).2]
      _ = (1+e) * (X.mass*Y.mass) * (rk y - rk x) := by rw [hx]; ring
      _ ≤ _ := by
        rw [← mul_assoc t]
        exact mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr (rk_mono hxy))

end Marginal

variable {P : Set Nat.Primes} {w : Nat.Primes → ℝ} {d : ℝ}

/-- A balanced system, later used on a pair (high, low). The shots go
from high to low (so prime motion is from low to high). -/
structure Current (P : Set Nat.Primes) (w : Nat.Primes → ℝ) (d e : ℝ)
    (X Y : Shape K) (D : ι → Shot) : Prop where
  dir (i) : D i = ⟨(D i).p, 1, .high⟩
  mem (i) : (D i).p ∈ P
  spray : Shot.Spray D K
  first : Marginal D X Y e
  second : Marginal (fun i => (D i).flip) Y X e
  weight :
    |(∑ i, w (D i).p * (D i).area X Y) - d * (X.mass * Y.mass)| ≤ e * (X.mass * Y.mass)

lemma current_of_balance {T : Finset Nat.Primes} (hb : Balance Y X T w d e)
    (hs : (T : Set Nat.Primes) ⊆ P) (hp : ∀ p ∈ P, K.good p)
    (hx : X.side = .high) (hy : Y.side = .low) :
    Current P w d e X Y (fun i : T => ⟨i, 1, .high⟩) where
  dir _ := rfl
  mem i := hs i.prop
  spray := ⟨fun i => ⟨hp _ (hs i.prop), Nat.zero_lt_succ _⟩, fun _ _ h => Subtype.ext h⟩
  first Z hm ha := by
    rw [mul_comm Z.mass]
    have h := hb.high Z hm (ha.trans hx)
    rw [← Finset.sum_attach] at h
    exact h
  second Z hm ha := by
    have h := hb.low Z hm (ha.trans hy)
    rw [← Finset.sum_attach] at h
    exact h
  weight := by
    rw [mul_comm X.mass]
    have h := hb.weight
    rw [← Finset.sum_attach] at h
    exact h

/-- Balanced pool with nonzero area. -/
structure Meridian (P : Set Nat.Primes) (w : Nat.Primes → ℝ) (d e : ℝ)
    (p : Pool F X Y) : Prop extends p.Valid, Current P w d e X Y p.shot where
  nonneg : 0 ≤ e
  half : e ≤ 1/2
  product : 0 < X.mass * Y.mass

lemma Current.make (h : Current P w d e X Y D)
    (he : 0 ≤ e) (he' : e ≤ 1/2) (hf : F.Sound)
    (hp : 0 < X.mass * Y.mass) (hx : X.Short) (hy : Y.Short) :
    ∃ p : Pool F X Y, Meridian P w d e p := by
  obtain ⟨q, hq⟩ := Pool.make hf.toLensLaw D (fun i => ⟨h.spray.valid i, hx, hy⟩)
    (fun _ => Shot.area_nonneg ..)
    (by linarith [(abs_le.mp h.first.total).1, mul_le_mul_of_nonneg_right he' hp.le])
  exact ⟨q.pool, hq, h, he, he', hp⟩

namespace Meridian

variable {p : Pool F X Y} (h : Meridian P w d e p)
include h

lemma total : |p.total - X.mass*Y.mass| ≤ e * (X.mass*Y.mass) :=
  h.first.total

lemma factor : |p.factor - 1| ≤ e := by
  rw [Pool.factor, div_sub_one h.product.ne', abs_div, abs_of_pos h.product, div_le_iff₀ h.product]
  exact h.total

lemma lower_bound : (1-e) * (X.mass*Y.mass) ≤ p.total := by
  linarith [(abs_le.mp h.total).1]

lemma prod_le : X.mass*Y.mass ≤ 2*p.total := by
  linarith [h.lower_bound, mul_le_mul_of_nonneg_right h.half h.product.le]

lemma mean : |p.mean w - d| ≤ e * (2 * (1 + |d|)) := by
  have he : p.mean w * p.total = ∑ i, w (p.shot i).p * (p.shot i).area X Y := by
    rw [Pool.mean, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← h.toValid.total_mul_wt i]
    ring
  apply le_of_mul_le_mul_right _ h.pos
  calc
    |p.mean w - d| * p.total = |(p.mean w - d)*p.total| := by rw [abs_mul, abs_of_pos h.pos]
    _ ≤ e * (X.mass*Y.mass) + |d| * (e * (X.mass*Y.mass)) := by
      rw [sub_mul, he]
      refine (abs_sub_le _ (d * (X.mass*Y.mass)) _).trans (add_le_add h.weight ?_)
      rw [← mul_sub, abs_mul, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left h.total (abs_nonneg _)
    _ = (e * (1 + |d|)) * (X.mass*Y.mass) := by ring
    _ ≤ (e * (1 + |d|)) * (2*p.total) :=
      mul_le_mul_of_nonneg_left h.prod_le (mul_nonneg h.nonneg (by positivity))
    _ = _ := by ring

lemma narrow_left (hf : F.Sound) : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.Narrow p.left (4*e) := by
  apply h.first.narrow hf h.nonneg h.half _ _ h.pos h.lower_bound
  intro A x
  rw [h.toValid.rk_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Beam.cut_comp, h.left, hf.area_left (h.on i)]

lemma narrow_right (hf : F.Sound) : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.Narrow p.right (4*e) := by
  apply h.second.narrow hf h.nonneg h.half _ _ h.pos (by rw [mul_comm Y.mass]; exact h.lower_bound)
  intro A x
  rw [h.toValid.rk_eq]
  apply Finset.sum_congr rfl
  intro i _
  rw [Shot.contact_flip, ← Beam.cut_comp, h.right, hf.toLensLaw.area_right (h.on i)]

lemma rk_left (hf : F.Sound) {Z} (hm : Shape.Mask Z X) (hs : Z.side = X.side)
    (x : (F.slot Z).Cut A) :
    |(∑ i, (p.shot i).area Z Y * rk ((F.left (p.shot i) Z Y).cut x)) -
      Z.mass * Y.mass * rk x| ≤ e * (Z.mass * Y.mass) := by
  simp_rw [fun i => hf.area_left ((h.on i).mask hm (.refl _)) x]
  exact (h.first.sub hm.starts hs).occ h.nonneg hf x

lemma rk_right (hf : F.Sound) (x : (F.slot Y).Cut A) :
    |(∑ i, (p.shot i).area X Y * rk ((F.right (p.shot i) X Y).cut x)) -
      X.mass * Y.mass * rk x| ≤ e * (X.mass * Y.mass) := by
  simp_rw [fun i => hf.toLensLaw.area_right (h.on i) x]
  rw [mul_comm X.mass]
  simpa only [Shot.contact_flip] using h.second.occ h.nonneg hf x

end Meridian

variable {g : Geo} {H L : Box} {p : PanelPool g H L}
    {s : Scale} {G r R M : ℝ}

lemma Meridian.globe (h : Meridian P w d e p) : Globe p where
  toValid := h.toValid
  spray := h.spray
  area := by simpa [Geo.box] using h.prod_le
  bound X hm hs := by
    have hb := (abs_le.mp (h.first X hm.starts hs)).2
    rw [show (g.box .low L).mass = _ from box_low_mass ..] at hb
    linarith [mul_le_mul_of_nonneg_right (show e ≤ 1 by linarith [h.half])
      (mul_nonneg X.mass_nonneg L.mass_pos.le)]

lemma Dial.aim (h : Dial s g H G r R M) (hf : g.F.Sound) (hl : s.Low L)
    (hp : Meridian P w d (δ s ^ 4) p)
    {c : Canvas g H} (hc : c.Fit s (δ s)) :
    c.Aim M (δ s) p where
  toValid := hp.toValid
  side := rfl
  active := h.low_active hl
  short := box_short ..
  apart := Dial.apart _ hl h.high
  spray := hp.spray
  small := h.small_aim hl hc.lo
  energy := h.energy_aim hl hc.lo
  large := h.large_aim hl
  strips i := .of_on (hp.on i) c.grid.partition
  cell j _ x := by
    rw [mul_assoc (δ s ^ 4)]
    exact hp.rk_left hf (c.grid.partition.mask j) (c.grid.partition.side j) x
  slot x := by
    rw [mul_assoc (δ s ^ 4), ← box_high_mass g.K]
    exact hp.rk_right hf x

/-- Availability of balance. -/
def Charts (s : Scale) (g : Geo) (P : Set Nat.Primes) (w : Nat.Primes → ℝ) (d : ℝ) : Prop :=
  (∀ p ∈ P, g.K.good p) ∧
  ∀ {H L}, s.High H → s.Low L →
    ∃ T : Finset Nat.Primes, ↑T ⊆ P ∧ Balance (lower g L) (upper g H) T w d (Real.sqrt s.d)

lemma Dial.meridian (h : Dial s g H G r R M) (hf : g.F.Sound) (hl : s.Low L)
    (hch : Charts s g P w d) :
    ∃ p : PanelPool g H L, Meridian P w d (δ s ^ 4) p := by
  obtain ⟨T, hs, hb⟩ := hch.2 h.high hl
  rw [← δ_four] at hb
  exact (current_of_balance hb hs hch.1 rfl rfl).make (by positivity)
    (h.err_le.trans (h.δ_tenth.trans (by norm_num))) hf
    (mul_pos (box_mass_pos ..) (box_mass_pos ..)) (box_short ..) (box_short ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
