module

public import OAI.NumberTheory.Langlands.Duo
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.Fr.Valuation
import OAI.NumberTheory.Langlands.Fr.Height
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Scale
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal

/-!
# Flexible scalar margins through depth
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix Digit Period Fr Filter Topology Coil

variable {p : Nat.Primes} {m n : ℕ}
local notation "R" => FrameC p
local notation "π" => Tag.z (pTag p)

structure Shellac (a : (FrameC p)ˣ) (n : ℕ) : Prop where
  whole (d : ℝ) : Fr.IsInt d a.val
  germ : ∃ d > 0, near d a (π ^ n)

namespace Shellac

variable {a b : (FrameC p)ˣ}

lemma one : Shellac (1 : Rˣ) 0 :=
  ⟨fun _ ↦ isInt_one, 1,one_pos,by rw [pow_zero]; exact (near _).refl _⟩

lemma mul (ha : Shellac a m) (hb : Shellac b n) : Shellac (a*b) (m+n) := by
  obtain ⟨_,hd,h⟩ := ha.germ
  obtain ⟨_,he,g⟩ := hb.germ
  exact ⟨fun d ↦ (ha.whole d).mul (hb.whole d), _,lt_min hd he,
    by rw [pow_add]; exact (near _).mul (near_mono h (min_le_left ..)) (near_mono g (min_le_right ..))⟩

lemma prod {ι : Type*} {f : ι → Rˣ} {k : ι → ℕ}
    (h : ∀ i, Shellac (f i) (k i)) (s : Finset ι) :
    Shellac (∏ i ∈ s, f i) (∑ i ∈ s, k i) := by

  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h _).mul ih

lemma twist (ha : Shellac a m) (k : ℤ) : Shellac (ft p k a) m := by
  have hp : 0 < (p.val : ℝ) ^ k := zpow_pos (by exact_mod_cast p.property.pos) _
  obtain ⟨_,hd,h⟩ := ha.germ
  constructor
  · intro d
    rw [← mul_div_cancel₀ d hp.ne']
    exact (turn_isInt _).mpr (ha.whole _)
  · exact ⟨_, mul_pos hp hd, by simpa [ft_pTag] using (near_ft_iff k).mpr h⟩

lemma tag (t : StringTag p) : Shellac t.z 1 := by
  obtain ⟨_,hd,h⟩ := mist_tag t
  exact ⟨fun _ ↦ isInt_algebraMap _, _, hd, by rw [pow_one]; exact mist_iff.mp h⟩

end Shellac

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "sc" => GeneralLinearGroup.scalar

lemma rat_uniform :
    Fr.rat (uniform p ι) = sc _ π :=
  Units.ext (by
    change ((algebraMap _ R).mapMatrix (uniform p ι).val) = Matrix.scalar _ (π).val
    rw [uniform_val, pTag_val, map_natCast, map_natCast])

lemma twin_scalar {d : ℝ} {a b : Rˣ} (h : near d a b) :
    Twin d (sc ι a) (sc ι b) := by
  rw [Twin, GeneralLinearGroup.map_scalar, GeneralLinearGroup.map_scalar]
  exact congrArg _ (Units.ext (Ideal.Quotient.eq.mpr h))

lemma Shellac.twin_rat {a : Rˣ} (ha : Shellac a m) :
    ∃ d > 0, Twin d (sc ι a) (rat (uniform p ι ^ m)) := by
  obtain ⟨_,hd,h⟩ := ha.germ
  rw [map_pow, rat_uniform, ← map_pow]
  exact ⟨_,hd,twin_scalar h⟩

/-- Flexible pad on a path. -/
structure Lacquer (a : ℝ → (FrameC p)ˣ) (m : ℕ) : Prop where
  step : StepOn a (slit p)
  ok : ∀ u ∈ slit p, Shellac (a u) m

variable {a b : ℝ → (FrameC p)ˣ}

lemma Lacquer.mul (ha : Lacquer a m) (hb : Lacquer b n) :
    Lacquer (a*b) (m+n) :=
  ⟨ha.step.map₂ hb.step (·*·), fun u hu ↦ (ha.ok u hu).mul (hb.ok u hu)⟩

def lo (a : ℝ → Rˣ) (x : ℝ → Fr p ι) (u : ℝ) := sc _ (a u) * x u
def hi (a : ℝ → Rˣ) (x : ℝ → Fr p ι) := lo a⁻¹ x

def Padded (d : ℝ) (a : ℝ → Rˣ) (x y : ℝ → Fr p ι) : Prop :=
  ∀ u ∈ slit p, Duo (d*Real.exp (-u)) (a u) (x u) (y u)

variable {x y z : ℝ → Fr p ι} {d : ℝ}

lemma Padded.low (h : Padded d a x y) : SubTo d (lo a x) y := fun _ hu ↦ (h _ hu).1

lemma Padded.high (h : Padded d a x y) : SubTo d y (hi a x) := fun _ hu ↦ (h _ hu).other

lemma Padded.trans (h : Padded d a x y) (k : Padded d b y z) :
    Padded d (a*b) x z := fun _ hu ↦ (h _ hu).trans (k _ hu)

lemma Lacquer.padded (ha : Lacquer a m) (x : ℝ → Fr p ι) :
    Padded d a x x := fun _ hu ↦ duo_self ((ha.ok _ hu).whole _) _

lemma Lacquer.lo_step (ha : Lacquer a m) (hx : StepOn x (slit p)) :
    StepOn (lo a x) (slit p) :=
  ha.step.map₂ hx (fun t v ↦ sc _ t * v)

lemma Lacquer.hi_step (ha : Lacquer a m) (hx : StepOn x (slit p)) :
    StepOn (hi a x) (slit p) :=
  ha.step.map₂ hx (fun t v ↦ sc _ t⁻¹ * v)

lemma Lacquer.bound (ha : Lacquer a m) {K} {T : Traj p ι} (h : T.Bounded K) :
    ∃ g b D, 0 < D ∧
      Bounds g b (lo a T.M) D ∧ Bounds g b (hi a T.M) D ∧
      (T.Λ.atP g).Thick (K * (p.val : ℝ)^m) ∧
      (T.Λ.atP b).Thick (K * (p.val : ℝ)^m) := by
  obtain ⟨d,hd,g,b,hx,hg,hb⟩ := h
  have hl := ha.lo_step hx.step
  have hh := ha.hi_step hx.step

  let w := uniform p ι ^ m
  have hd' (u : ℝ) := mul_pos hd (Real.exp_pos (-u))
  have lb : ∀ᶠ t in 𝓝[>] (0 : ℝ), SubTo t (fun _ => rat (w*b)) (lo a T.M) := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (eventually_subTo (.const _) hl fun u hu ↦ ?_)
    obtain ⟨s,hs,h⟩ := (ha.ok u hu).twin_rat (ι := ι)
    rw [map_mul]
    refine ⟨_, lt_min (hd' u) hs,
      (((hx.lower u hu).left _).mono (min_le_left ..)).trans ?_⟩
    exact ((h.symm.mul (.refl _)).mono (min_le_right ..)).subAt
  have ub : ∀ᶠ t in 𝓝[>] (0 : ℝ), SubTo t (hi a T.M) (fun _ => rat (w⁻¹*g)) := by
    refine eventually_nhdsWithin_of_eventually_nhds
      (eventually_subTo hh (.const _) fun u hu ↦ ?_)
    obtain ⟨s,hs,h⟩ := (ha.ok u hu).twin_rat (ι := ι)
    rw [map_mul, map_inv]
    refine ⟨_, lt_min (hd' u) hs,
      SubAt.trans ?_ (((hx.upper u hu).left _).mono (min_le_left ..))⟩
    rw [hi,lo,Pi.inv_apply,map_inv]
    exact ((h.inv.mul (.refl _)).mono (min_le_right ..)).subAt

  obtain ⟨t,ht,lb,ub⟩ := (eventually_mem_nhdsWithin.and (lb.and ub)).exists
  have le := (lat_uniform_pow b m).trans (hx.le.trans (le_lat_uniform_pow g m))
  have h' := ha.padded (d:=t) T.M
  have sub := h'.low.trans h'.high
  refine ⟨_,_,t,ht,⟨hl,le,lb,sub.trans ub⟩,⟨hh,le,lb.trans sub,ub⟩,?_,?_⟩
  · simpa using hg.scale (-m)
  · simpa using hb.scale m

attribute [local instance] Fr.degreeAPI

lemma deg_uniform_pow (m : ℕ) :
    deg (rat (uniform p ι ^ m)) = m * (Fintype.card ι : ℤ) := by
  rw [deg_rat, Units.val_pow_eq_pow_val, Matrix.det_pow, uniform_val, ← map_natCast (Matrix.scalar ι (α:=ℚ_[p.val])),
    Matrix.scalar_apply, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
    Padic.valuation_pow, Padic.valuation_pow, Padic.valuation_p, mul_one]

lemma Shellac.deg_scalar {a : Rˣ} (ha : Shellac a m) :
    deg (sc ι a) = m * (Fintype.card ι : ℤ) := by
  obtain ⟨_,hd,h⟩ := ha.twin_rat (ι := ι)
  rw [← deg_uniform_pow (p := p)]
  exact (h.symm.subAt.deg_le hd).antisymm (h.subAt.deg_le hd)

open _root_.MeasureTheory

private lemma mask_height (ha : Lacquer a m) :
    height (fun u ↦ sc ι (a u)) = m * Fintype.card ι * logP p := by
  calc
    _ = height (fun _ ↦ rat (uniform p ι ^ m)) := setIntegral_congr_fun measurableSet_Ioc (by
      intro u hu
      dsimp only
      rw [(ha.ok u hu).deg_scalar, deg_uniform_pow])
    _ = _ := by rw [height_const, deg_uniform_pow]; simp


lemma Lacquer.lo_height (ha : Lacquer a m) (hx : StepOn x (slit p)) :
    height (lo a x) = height x + m * Fintype.card ι * logP p := by
  rw [add_comm, ← mask_height ha]
  exact height_mul (ha.step.map (sc _)) hx

lemma Lacquer.hi_height (ha : Lacquer a m) (hx : StepOn x (slit p)) :
    height (hi a x) = height x - m * Fintype.card ι * logP p := by
  rw [sub_eq_add_neg, add_comm, ← mask_height ha, ← height_inv]

  exact height_mul (ha.step.map (fun t ↦ (sc _ t)⁻¹)) hx

end
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
