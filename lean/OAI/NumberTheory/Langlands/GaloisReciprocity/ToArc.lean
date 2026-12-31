module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.ArcOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shot
import Mathlib.MeasureTheory.Integral.Prod
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Shot geometry to arcs

Translation from Sky to raw lens terminology. Surface contact is
the average of actual-evaluation contacts. Short slots with a possible
contact admit a common arc.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections _root_.MeasureTheory

variable {K : Sky}

namespace Shot

/-- Signed pitch index. -/
def index (d : Shot) : ℤ :=
  match d.start with
  | .low => d.j
  | .high => -d.j

@[simp] theorem index_flip (d : Shot) : d.flip.index = -d.index := by
  rcases d with ⟨p, j, _ | _⟩
  · rfl
  · exact (neg_neg _).symm

theorem Valid.index_ne {d : Shot} (h : d.Valid K) : d.index ≠ 0 := by
  simp only [index]
  split
  · exact_mod_cast h.2.ne'
  · exact neg_ne_zero.mpr (by exact_mod_cast h.2.ne')

/-- Time-aligned shapes and valid shot. These are the cases where
we can use an actual intersection lens. -/
structure Aims (d : Shot) (X Y : Shape K) : Prop where
  valid : d.Valid K
  twin : Seat.Twin K d.p d.index X.thick Y.thick

variable {d : Shot} {X Y X' Y' : Shape K}

theorem Aims.flip (h : d.Aims X Y) : d.flip.Aims Y X :=
  ⟨h.valid, by rw [index_flip]; exact h.twin.flip⟩

theorem Aims.apart (h : d.Aims X Y) : X.Apart Y := h.twin.apart

theorem Aims.mono (h : d.Aims X Y) (hx : X'.Starts X) (hy : Y'.Starts Y) :
    d.Aims X' Y' :=
  ⟨h.valid, h.twin.mono hx hy⟩

theorem Valid.aims (h : d.Valid K) {a b}
    (hx : X.InBand a b)
    (hy : Y.InBand (a + d.index * logPrime d.p) (b + d.index * logPrime d.p))
    (l : b - a < logPrime d.p) :
    d.Aims X Y :=
  ⟨h, h.index_ne, a, b, l, hx, hy⟩

end Shot

namespace Seat

variable {R : Arith} {S : Seat R K}

private theorem integrable_density (F G : Profile K.G) (hS : S.Valid) (p) (j) :
    Integrable (Function.uncurry fun e z ↦
      rate p j z.1.toAdd * F z * G (S.hop p j e z)) ((S.P.law p).prod K.κ) := by
  have mh : Measurable (Function.uncurry (S.hop p j)) :=
    measurable_snd.mul (Measurable.pow_const
      (measurable_const.prodMk ((hS.phase.motion.measurable p).comp measurable_fst)) j)
  have hi := (signal_rate p j F).integrable (μ := K.κ)
  obtain ⟨_, hb⟩ := G.bdd
  exact (hi.comp_snd _).mul_bdd (G.measurable.comp mh).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ ↦ hb _)

theorem integrable_avg (hS : S.Valid) (p j) (F G : Profile K.G) :
    Integrable (fun e ↦ S.contact p j e F G) (S.P.law p) :=
  (integrable_density F G hS p j).integral_prod_left

theorem Valid.avg_forward (hS : S.Valid) {p} (hp : K.good p) (j : ℕ)
    (F G : Profile K.G) :
    (∫ e, S.contact p j e F G ∂S.P.law p) = K.contact p j F G := by
  unfold contact Sky.contact
  rw [integral_integral_swap (integrable_density F G hS p j), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [integral_const_mul, rate, min_eq_left, mul_assoc, mul_assoc, mul_assoc]
  · have mm : Measurable fun k : K.G ↦ k * K.frob p * k⁻¹ := by fun_prop
    have mg : Measurable fun k : K.G ↦
        G (z * (((Multiplicative.ofAdd (logPrime p), k) : K.Z) ^ (j : ℤ))) :=
      G.measurable.comp (by fun_prop)
    have h := integral_map (μ := S.P.law p)
      (hS.phase.motion.measurable p).aemeasurable mg.aestronglyMeasurable
    rw [← S.m.law_eq_map p (hS.phase.motion.measurable p).aemeasurable, hS.law hp,
      integral_map mm.aemeasurable mg.aestronglyMeasurable] at h
    simp_rw [zpow_natCast] at h
    simp only [hop, zpow_natCast]
    exact congrArg (fun t ↦ logPrime p * (TimeGroup.scale z * (F z * t))) h.symm
  · exact le_add_of_nonneg_right (mul_nonneg (by positivity) (logPrime_pos p).le)

theorem Valid.avg_contact (hS : S.Valid) {d : Shot} (hd : d.Valid K)
    (F G : Profile K.G) :
    (∫ e, S.contact d.p d.index e F G ∂S.P.law d.p) = d.contact K F G := by
  rcases d with ⟨p, j, _ | _⟩
  · exact hS.avg_forward hd.1 j F G
  · change (∫ e, S.contact p (-j) e F G ∂S.P.law p) = K.contact p j G F
    simp_rw [contact_flip]
    exact hS.avg_forward hd.1 j G F

/-- A possible match aligns the whole partner to a slightly enlarged arc. -/
theorem Valid.align (hS : S.Valid) {d : Shot} (hd : d.Valid K)
    {X Y : Shape K} {a b} (hx : X.InBand a b) (hy : Y.Short) (h : d.area X Y ≠ 0) :
    Y.InBand (a - 1/10 + d.index * logPrime d.p) (b + 1/10 + d.index * logPrime d.p) := by
  obtain ⟨c, hc⟩ := hy
  have hi : a + d.index * logPrime d.p ≤ c + 1/10 ∧ c ≤ b + d.index * logPrime d.p := by
    by_contra miss
    apply h
    rw [Shot.area, ← hS.avg_contact hd]
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun e ↦
      contact_zero _ _ _ _ ?_)
    unfold Shape.InBand at *
    filter_upwards [hx, S.ae_hop d.p d.index e hc] with z hz kz
    rw [hop_time] at kz
    by_contra! hu
    exact miss ⟨le_trans (add_le_add_left (hz hu.1).1 _) (kz hu.2).2,
      le_trans (kz hu.2).1 (add_le_add_left (hz hu.1).2 _)⟩
  unfold Shape.InBand at *
  filter_upwards [hc] with z hz nz
  obtain ⟨l, r⟩ := hz nz
  constructor <;> linarith [hi.1, hi.2]

theorem Valid.aims (hS : S.Valid) {d : Shot} (hd : d.Valid K)
    {X Y : Shape K} (hx : X.Short) (hy : Y.Short) (h : d.area X Y ≠ 0) :
    d.Aims X Y := by
  obtain ⟨a, ha⟩ := hx
  refine hd.aims ?_ (hS.align hd ha hy h) ?_
  · unfold Shape.InBand at *
    filter_upwards [ha] with z hz nz
    obtain ⟨l, r⟩ := hz nz
    constructor <;> linarith
  · linarith [tapeBandwidth_lt_logPrime d.p]

end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity
