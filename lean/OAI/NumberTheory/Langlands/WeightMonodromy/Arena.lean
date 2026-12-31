module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Prism
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Charge
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.TapAPI
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Activation in an auxiliary Witt arena

This file isolates what we need of a W5 auxiliary ring, for the
energy arguments of tests-interpolation and wave-jets on binary
products of slots. The same toolkit works for the High argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open MT Analysis.Langlands.Square

/-- Local value in R, as function of the MT variables. -/
abbrev Signals (R : Type) := Ω → R

variable {R : Type} [CommRing R] {B : Bank}

def broadcast : R →+* Signals R := Pi.constRingHom _ _

/-- W5 auxiliary setup. In use, R will be the finite auxiliary Witt
ring tensored with the ring of integers. `win x g` tests the kernel
of x (as a multiplier) on the window g. Thus `win 0 g` tests
the window itself. We only need windows 'admitted' at the current
precision. The crucial property is the sector-typed witness. -/
structure Arena (m : Model B) (R : Type) [CommRing R] where
  adm : Image → Prop
  win : R → Image → AddSubgroup (Signals R)
  admits_zero : adm 0
  frame {f} : adm f → Frame f
  smaller {f g} : adm f → Frame g → g ≤ᵐ[rays] f → adm g

  scalar {g x} : adm g → ∀ r, ∀ v ∈ win x g, broadcast r * v ∈ win x g
  tap {g} {s : Cut} {t : ℝ} {v : Signals R} : adm g → MeasurableSet s → 0 ≤ t →
    (∀ᵐ y ∂rays, g y ≤ patch s t y.1) → m.Tap (patch s t) v → v ∈ win 0 g
  easier {g} (x) : adm g → win 0 g ≤ win x g
  trivial {g} (x) : adm g → ∀ v : Signals R, m.Tap (fun _ => 0) v → broadcast x * v ∈ win x g
  mono {f g} {x} : adm f → adm g → f ≤ᵐ[rays] g → win x g ≤ win x f
  patching {g} (x) : adm g → ∀ s : Set Xi, MeasurableSet s →
    win x (s.indicator g) ⊓ win x (sᶜ.indicator g) ≤ win x g

  witness {g x v} {i : Face} {s} : adm g → Sector i s → m.TypeOn s v → v ∈ win x g →
    ∃ w, m.TypeOn s w ∧ v - broadcast x * w ∈ win 0 g

  energy {f g h} : adm f → adm g → adm h → ∀ {s t}, MT.Charge s t f g h →
    ∀ {u v}, m.TypeOn s u → m.TypeOn t v → u ∈ win 0 f → v ∈ win 0 g → u*v ∈ win 0 h

namespace Arena

variable [B.OK] [FiniteAPI B.geo] [TapAPI B]
variable {m : Model B} (A : Arena m R)

def habitat (m : Model B) (R : Type) [CommRing R] {s} (hs : Region s) : Subring (Signals R) where
  carrier := {v | m.TypeOn s v}
  zero_mem' _ _ := m.tap_const _ _
  one_mem' _ _ := m.tap_const _ _
  add_mem' hv hw := ((Model.TypeOn.pair hv hw hs).map (fun p => p.1 + p.2))
  neg_mem' hv := Model.TypeOn.map hv (-·)
  mul_mem' hv hw := ((Model.TypeOn.pair hv hw hs).map (fun p => p.1 * p.2))

abbrev house (m : Model B) (R : Type) [CommRing R] {i : Face} {s} (hs : Sector i s) :=
  habitat m R hs.region

lemma broadcast_mem (m : Model B) {s} (hs : Region s) (r : R) :
    broadcast r ∈ habitat m R hs :=
  fun _ _ => m.tap_const _ _

lemma habitat_floor {s} (hs : Region s) {v} (hv : v ∈ habitat m R hs) :
    m.Tap (fun _ => 0) v := by
  change m.TypeOn s v at hv
  simpa [patch] using hv _ le_rfl

lemma habitat_mono {s t} (hs : Region s) (ht : Region t) (le : s ⊆ t) :
    habitat m R hs ≤ habitat m R ht :=
  fun _ hv => Model.TypeOn.mono_ae hv hs.meas ht.meas (Filter.Eventually.of_forall fun _ ha => le ha)

lemma house_face {i : Face} {s} (hs : Sector i s) :
    house m R hs ≤ house m R (sector_face i) :=
  habitat_mono _ _ hs.subset

lemma house_zero {i : Face} {s} (hs : Sector i s) {v} (hv : v ∈ house m R hs) :
    v ∈ A.win 0 0 := by
  apply A.tap A.admits_zero MeasurableSet.univ (show (0:ℝ) ≤ 0 from le_rfl)
  · simp [patch]
  · simpa [patch] using habitat_floor hs.region hv

variable {i : Face} {s t : Cut} {n : ℕ} {f g : ℕ → Image} {u v : Signals R} {x : R}

/-- Consecutive witness differencing: decompose u in orders 0,...,n,
with the coefficients themselves typed and each term (excluding last)
supplying a reading on the required image. -/
lemma expand (hs : Sector i s)
    (hf : ∀ j < n, A.adm (f j))
    (hfm : ∀ j k, j ≤ k → k < n → f k ≤ᵐ[rays] f j)
    (hu : u ∈ house m R hs)
    (hr : ∀ j < n, u ∈ A.win (x ^ (j+1)) (f j)) :
    ∃ w : ℕ → Signals R,
      u = ∑ j ∈ Finset.range (n+1), broadcast x ^ j * w j ∧
      (∀ j, w j ∈ house m R hs) ∧
      ∀ j < n, broadcast x ^ j * w j ∈ A.win 0 (f j) := by
  have h (k : ℕ) : ∃ r ∈ house m R hs, (k = 0 → r = u) ∧ (n < k → r = 0) ∧
      ∀ j < n, k ≤ j+1 → u - broadcast x ^ k * r ∈ A.win 0 (f j) := by
    cases k with
    | zero => exact ⟨u, hu, fun _ => rfl, by omega, fun _ _ _ => by simp⟩
    | succ k =>
      by_cases hk : k < n
      · obtain ⟨r,hk',h⟩ := A.witness (hf k hk) hs hu (hr k hk)
        rw [map_pow] at h
        exact ⟨r,hk', by simp, by omega, fun j hj e =>
          A.mono (hf j hj) (hf k hk) (hfm k j (by omega) hj) h⟩
      · exact ⟨0,zero_mem _, by simp, fun _ => rfl, fun _ _ _ => by omega⟩
  choose r hr hr' using h
  let F (j : ℕ) := u - broadcast x ^ j * r j
  have step (j : ℕ) : broadcast x ^ j * (r j - broadcast x * r (j+1)) = F (j+1) - F j := by
    dsimp [F]; ring
  refine ⟨_, ?_, fun j => sub_mem (hr j)
    (mul_mem (broadcast_mem m _ x) (hr (j+1))), fun j hj => ?_⟩
  · simp_rw [step]
    rw [Finset.sum_range_sub]
    simp [F,(hr' 0).1 rfl,(hr' (n+1)).2.1 (by omega)]
  · rw [step]
    exact sub_mem ((hr' _).2.2 _ hj le_rfl) ((hr' _).2.2 _ hj (by omega))

lemma binary (hs : Sector i s) (ht : Sector i t)
    (hf : ∀ j < n, A.adm (f j)) (hg : ∀ j < n, A.adm (g j))
    (hfm : ∀ j k, j ≤ k → k < n → f k ≤ᵐ[rays] f j)
    (hgm : ∀ j k, j ≤ k → k < n → g k ≤ᵐ[rays] g j)
    (hu : m.TypeOn s u) (hv : m.TypeOn t v)
    (hu' : ∀ j < n, u ∈ A.win (x ^ (j+1)) (f j))
    (hv' : ∀ j < n, v ∈ A.win (x ^ (j+1)) (g j))
    {j : ℕ} (hj : j < n) {G} (hG : A.adm G)
    (pay : ∀ a b, a+b ≤ j → MT.Charge s t (f a) (g b) G) :
    u * v ∈ A.win (x ^ (j+1)) G := by
  obtain ⟨p, rfl, hp, hp'⟩ := A.expand hs hf hfm hu hu'
  obtain ⟨q, rfl, hq, hq'⟩ := A.expand ht hg hgm hv hv'
  rw [Finset.sum_mul]
  refine sum_mem fun a _ => ?_
  rw [Finset.mul_sum]
  refine sum_mem fun b _ => ?_
  by_cases h : a+b ≤ j
  · have ha : a < n := by omega
    have hb : b < n := by omega
    exact A.easier _ hG (A.energy (hf _ ha) (hg _ hb) hG (pay _ _ h)
      (show _ ∈ house m R hs from mul_mem (pow_mem (broadcast_mem m _ x) a) (hp a))
      (show _ ∈ house m R ht from mul_mem (pow_mem (broadcast_mem m _ x) b) (hq b))
      (hp' a ha) (hq' b hb))
  · obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (Nat.lt_of_not_ge h)
    rw [mul_mul_mul_comm, ← pow_add, e, pow_add _ _ d, mul_assoc, ← map_pow broadcast x (j+1)]
    apply A.trivial _ hG
    exact habitat_floor (sector_face i).region
      (mul_mem (pow_mem (broadcast_mem m _ x) d)
        (mul_mem (house_face hs (hp a)) (house_face ht (hq b))))

/-- Asymmetric variant, with one kernel constraint. Useful for High. -/
lemma mul (hs : Sector i s) (ht : Sector i t)
    {f g h} (hf : A.adm f) (hg : A.adm g) (hh : A.adm h)
    (pay : MT.Charge s t f g h)
    (hu : u ∈ house m R hs) (hv : v ∈ house m R ht)
    (hu' : u ∈ A.win x f) (hv' : v ∈ A.win 0 g) :
    u * v ∈ A.win x h := by
  obtain ⟨w, hw, hy⟩ := A.witness hf hs hu hu'
  have hy₀ : u - broadcast x * w ∈ house m R hs :=
    sub_mem hu (mul_mem (broadcast_mem m _ x) hw)
  have h₁ := A.easier x hh (A.energy hf hg hh pay hy₀ hv hy hv')
  rw [sub_mul, mul_assoc] at h₁
  have h₂ := A.trivial x hh _ (habitat_floor (sector_face i).region
    (mul_mem (house_face hs hw) (house_face ht hv)))
  simpa only [sub_add_cancel] using add_mem h₁ h₂

omit [B.OK] [FiniteAPI B.geo] [TapAPI B] in
lemma adm_indicator {g} (hg : A.adm g) {S : Set Xi} (hS : MeasurableSet S) :
    A.adm (S.indicator g) := by
  apply A.smaller hg ((A.frame hg).indicator hS)
  filter_upwards [(A.frame hg).nonneg] with y hy
  by_cases h : y ∈ S <;> simp [h,hy]

/-! ## The charge calculation for rectangular layers -/

open Filter Set MeasureTheory

open Slots

private def zone (I : Set ℝ) : Set Xi :=
  {z | 0 < z.2} ∩ ((fun z => -Real.log z.2) ⁻¹' interior I)

private def offer (I : Set ℝ) (t : ℝ) : Xi → ℝ :=
  (zone I).indicator fun z => z.2 * max t 0

private lemma budget_offer (I s t) : Budget s (plate I s t) (offer I t) := by
  have hz : IsOpen (zone I) :=
    ContinuousOn.isOpen_inter_preimage (continuousOn_snd.log (fun _ h => ne_of_gt h)).neg
      (isOpen_lt continuous_const continuous_snd) isOpen_interior
  let f (z : Xi) := z.2 * max t 0
  have hf : Continuous f := continuous_snd.mul continuous_const
  have h : ∀ z, 0 ≤ offer I t z := indicator_nonneg fun _ hz' =>
    mul_nonneg (le_of_lt hz'.1) (le_max_right ..)
  have hl : LowerSemicontinuous (offer I t) := by
    intro z r hr
    by_cases zin : z ∈ zone I
    · rw [offer, indicator_of_mem zin] at hr
      filter_upwards [hf.continuousAt.eventually_const_lt hr, hz.mem_nhds zin]
        with y hy hy'
      rw [offer, indicator_of_mem hy']
      exact hy
    · rw [offer, indicator_of_notMem zin] at hr
      exact .of_forall fun y => hr.trans_le (h y)
  refine ⟨hl.lowerSemicontinuousOn _, fun _ _ _ _ => h _, by simp [offer],
    .of_forall fun y hy => ?_⟩
  by_cases z : (y.1,radius y) ∈ zone I
  · have e : -Real.log (radius y) ∈ interior I := z.2
    simp only [radius, Real.log_exp, neg_neg] at e
    rw [offer, indicator_of_mem z, plate,
      indicator_of_mem (show y ∈ s ×ˢ I from ⟨hy, interior_subset e⟩)]
  · rw [offer, indicator_of_notMem z]
    exact mul_nonneg (radius_pos _).le (plate_nonneg ..)

private lemma offer_eq {I J : Set ℝ} {y : Xi} {a : ℝ}
    (hy : y.2 ∈ interior J) (ha : 0 < a / radius y)
    (h : ∀ z ∈ J, z - Real.log (a / radius y) ∈ I)
    (b : Angle) (t : ℝ) :
    offer I t (b,a) = a * max t 0 := by
  have ha' : 0 < a := (div_pos_iff_of_pos_right (radius_pos y)).mp ha
  apply indicator_of_mem
  refine ⟨ha', ?_⟩
  change -Real.log a ∈ interior I
  have e : -Real.log a + Real.log (a / radius y) = y.2 := by
    rw [Real.log_div ha'.ne' (radius_pos y).ne', radius, Real.log_exp]
    ring
  rw [mem_interior_iff_mem_nhds]
  rw [← e, mem_interior_iff_mem_nhds] at hy
  have E := (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds hy
  refine mem_of_superset E fun z hz => ?_
  simpa only [add_sub_cancel_right] using h (z + Real.log (a / radius y)) hz

/-- Rectangular sector charge from the per-slot layer hypothesis. -/
lemma charge_plate {G : Type} {J₁ J₂ J : Band G}
    {s₁ s₂ s : Cut} (hs₁ : Sector i s₁) (hs₂ : Sector i s₂)
    {t₁ t₂ t : ℕ → ℝ} (h : Slots.Charge J₁ J₂ J s₁ s₂ s n t₁ t₂ t)
    (c : G) (hJ : ∀ᵐ z ∂volume, z ∈ J.fiber c → z ∈ interior (J.fiber c))
    {j₁ j₂ j : ℕ} (hj : j < n) (hs : j₁+j₂ ≤ j) :
    MT.Charge s₁ s₂ (plate (J₁.fiber c) s₁ (t₁ j₁)) (plate (J₂.fiber c) s₂ (t₂ j₂))
      (plate (J.fiber c) s (t j)) := by
  have b₁ := budget_offer (J₁.fiber c) s₁ (t₁ j₁)
  have b₂ := budget_offer (J₂.fiber c) s₂ (t₂ j₂)
  refine ⟨_,hs₁,hs₂,_,_,b₁,b₂,?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ω) (ν := volume)).ae hJ] with y hy
  intro _ a ha b hb r u hr hu e e'
  rw [plate]
  by_cases z : y ∈ s ×ˢ J.fiber c
  swap
  · rw [indicator_of_notMem z, mul_zero]
    exact add_nonneg (b₁.nonneg a ha r hr) (b₂.nonneg b hb u hu)
  have pos := radius_pos y
  obtain ⟨h₁,h₂,lands,fee⟩ := h a ha b hb _ z.1 (r / radius y) (u / radius y)
    (by positivity) (by positivity)
    (by rw [← add_div, e, div_self pos.ne'])
    (by rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, e', mul_div_cancel_left₀ _ pos.ne'])
  rw [indicator_of_mem z,
    offer_eq (hy z.2) h₁ (fun r hr => (lands r c hr).1),
    offer_eq (hy z.2) h₂ (fun r hr => (lands r c hr).2),
    mul_max_of_nonneg _ _ pos.le, mul_zero]
  refine max_le ((mul_le_mul_of_nonneg_left (fee _ _ _ hs hj) pos.le).trans ?_)
    (add_nonneg (mul_nonneg hr (le_max_right ..)) (mul_nonneg hu (le_max_right ..)))
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ pos.ne', ← mul_assoc, mul_div_cancel₀ _ pos.ne']
  exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) hr)
    (mul_le_mul_of_nonneg_left (le_max_left ..) hu)

end Arena
end OAI.NumberTheory.Langlands.WeightMonodromy
