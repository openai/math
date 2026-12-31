module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Hub
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.OrdBand

/-!
# Charts of growing width

For one fixed place, sweeping out at a fixed hub. Every fixed profile
eventually fits. Consequences include clean joins and ordinary
subdivision for rectangle specializations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Filter Thick

variable {K P : GField} {r : Request K P} {v : r.V}

structure Disk (r : Request K P) (v : r.V) where
  D : ℝ
  W : ℝ
  R : AR (weights P)
  S : R.Stationary
  X : R.C
  Q : R.Room S v.val X
  mark : StepProfile K.G → Sb (R.gen X)
  digit : Nat.Primes → ℝ → Sb (R.gen X)
  digits : Digits → Sb (R.gen X)

namespace Disk

variable (d : Disk r v)

abbrev hub := Hub r d.D d.W d.Q d.mark d.digit d.digits

abbrev rect (x : StepProfile K.G) := d.R.sp v.val (d.mark x)

open Classical in
def bend : StepProfile K.G → ℝ → d.Q :=
  if h : d.hub then h.wedge.choose else fun _ _ => 0

theorem chamber (h : d.hub) : ChamberLaw r d.D d.W d.Q d.mark d.bend := by
  rw [bend, dite_eq_left h]
  exact h.wedge.choose_spec

end Disk

variable {I : Type}

structure Sweep (F : Filter I) (d : I → Disk r v) : Prop where
  root : Tendsto (fun i => (d i).D) F atTop
  width : Tendsto (fun i => (d i).W) F atTop
  hub : ∀ᶠ i in F, (d i).hub
  mark_mono {x y} : x ≤ y → ∀ᶠ i in F, (d i).mark x ≤ (d i).mark y

lemma eventually_admit (r : Request K P) (x : StepProfile K.G) :
    ∀ᶠ D in atTop, Admit r D x := by
  have h : 0 ≤ logPrime r.anchor :=
    Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le)
  filter_upwards [eventually_ge_atTop (x.peak * logPrime r.anchor)] with D hD
  exact fun b g => le_trans (mul_le_mul_of_nonneg_right (x.le_peak b g) h) hD

namespace Sweep

variable {F : Filter I} {d : I → Disk r v} (s : Sweep F d)
variable {x y : StepProfile K.G}

local notation "Ph" => r.phase v.val

private lemma pos : 0 < (Ph).L := (r.place v).phaseData_valid.L_pos

include s

lemma admit (x) : ∀ᶠ i in F, Admit r (d i).D x :=
  s.root.eventually (eventually_admit r x)

lemma fit (x) : ∀ᶠ i in F, (Ph).cost x ≤ (d i).W :=
  s.width.eventually (eventually_ge_atTop _)

lemma rk_mark (x) : ∀ᶠ i in F, rk ((d i).mark x) = x.mass := by
  filter_upwards [s.hub, s.admit x, s.fit x] with i h ha hw
  exact h.rk_mark ha hw

lemma mono (h : x ≤ y) (a b) :
    ∀ᶠ i in F, (d i).rect x a b ≤ (d i).rect y a b :=
  (s.mark_mono h).mono fun _ hi => AR.sp_mono _ _ hi a b

lemma rk_rect (x) (a b) :
    ∀ᶠ i in F, rk ((d i).rect x a b) = max (b-a) 0 * x.mass := by
  filter_upwards [s.rk_mark x] with i h
  rw [Disk.rect, AR.rk_sp, h]

lemma zero (a b) : ∀ᶠ i in F, (d i).rect 0 a b = ⊥ := by
  filter_upwards [s.rk_rect 0 a b] with i h
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [h, StepProfile.mass_zero, mul_zero, Sb.rk_bot]

lemma plus (ha : (Ph).Apart x y) (a b) :
    ∀ᶠ i in F, (d i).rect (x+y) a b = (d i).rect x a b ⊔ (d i).rect y a b := by
  have hx : x ≤ x+y := fun _ _ => le_add_of_nonneg_right (y.nonneg ..)
  have hy : y ≤ x+y := fun _ _ => le_add_of_nonneg_left (x.nonneg ..)
  filter_upwards [s.hub, s.admit x, s.admit y, s.fit (x ⊔ y),
    s.mono hx a b, s.mono hy a b, s.rk_rect x a b, s.rk_rect y a b, s.rk_rect (x+y) a b]
    with i h x' y' w mx my rx ry rp
  refine (eq_of_le_of_rk_ge (sup_le mx my) ?_).symm
  have e : (d i).rect x a b ⊓ (d i).rect y a b = ⊥ := h.apart x' y' ha w a b
  rw [rp, StepProfile.mass_add, mul_add, ← rx, ← ry, ← rk_sup_add_rk_inf, e, Sb.rk_bot,
    add_zero]

variable {ι : Type}

theorem sum {f : ι → StepProfile K.G}
    (ha : Pairwise fun i j => (Ph).Apart (f i) (f j)) (T : Finset ι) (a b) :
    ∀ᶠ i in F, (d i).rect (∑ j ∈ T, f j) a b = T.sup fun j => (d i).rect (f j) a b := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using s.zero a b
  | @insert k T hk ih =>
    have h : (Ph).Apart (f k) (∑ j ∈ T, f j) := by
      intro t z
      rw [(Ph).fold_sum pos]
      refine or_iff_not_imp_left.mpr fun hk' => Finset.sum_eq_zero fun j hj => ?_
      exact (ha (show k ≠ j by rintro rfl; contradiction) t z).resolve_left hk'
    filter_upwards [ih, s.plus h a b] with i hi hi'
    rw [Finset.sum_insert hk, Finset.sup_insert, hi', hi]

lemma cut (ord : v ∈ r.world.ordinary) {J H : Band K.G}
    (hs : r.world.Short (J ⊔ H)) (w a b) :
    ∀ᶠ i in F, (d i).rect ((J ⊔ H).profile w) a b =
      (d i).rect (J.profile w) a b ⊔ (d i).rect (H.profile w) a b := by
  have e : (J \ H).profile w + H.profile w = (J ⊔ H).profile w := by
    classical
    ext t g
    by_cases h : (t,g) ∈ H <;> simp [h]
  have m (U V : Band K.G) (h : U ≤ V) := s.mono (Band.profile_mono h (le_refl w)) a b
  filter_upwards [s.plus (r.cut_apart v ord hs w) a b,
    m (J \ H) J sdiff_le, m J (J ⊔ H) le_sup_left, m H (J ⊔ H) le_sup_right]
    with i p d' mj mh
  rw [e] at p
  exact (p.le.trans (sup_le_sup d' le_rfl)).antisymm (sup_le mj mh)

theorem cover (ord : v ∈ r.world.ordinary) (J : ι → Band K.G) {T : Finset ι}
    (hs : r.world.Short (T.sup J)) (w a b) :
    ∀ᶠ i in F, (d i).rect ((T.sup J).profile w) a b =
      T.sup fun j => (d i).rect ((J j).profile w) a b := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using s.zero a b
  | @insert j T _ ih =>
    rw [Finset.sup_insert] at hs
    filter_upwards [s.cut ord hs w a b, ih (le_trans (Band.span_mono le_sup_right) hs)]
      with i hj h
    rw [Finset.sup_insert, Finset.sup_insert, hj, h]

end Sweep

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
