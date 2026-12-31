module

public import OAI.NumberTheory.Langlands.LatticeModifications.LucentLight
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs

/-!
# The unpowered jet flag
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

/-- Valid venue for opening a lamp. -/
structure Venue (K : Set (ι → ℝ)) where
  valid : GoodCone K
  z : ι → ℝ
  hz : z ∈ wing K

namespace Venue

variable (o : Venue K) (X : Estate C V P v K F)

omit [Serre.Available] [Fintype ι] in
lemma pos : ∀ i, 0 < o.z i := o.hz.2
omit [Serre.Available] [Fintype ι] in
lemma ray {t : ℝ} (ht : 0 < t) : t • o.z ∈ wing K := o.valid.wing_smul ht o.hz

def density := X.coeff / ∏ i, o.z i

lemma positive : 0 < o.density X ↔ 0 < X.coeff :=
  div_pos_iff_of_pos_right (Finset.prod_pos fun i _ => o.pos i)

def rayBeam (t : ℝ) :=
  (X.clear.outline 0).beam (o.ray (show 0 < if 0 < t then t else 1 by split <;> positivity))

private lemma rayBeam_eq {t} (ht : 0 < t) (h) :
    o.rayBeam X t h = X.chart 0 (t • o.z) h := by
  change X.chart 0 _ h = _
  rw [ite_eq_left ht]

lemma law : RadialLaw (o.rayBeam X) (fun p => X.coeff * simplexVol o.z p) where
  origin ht := by rw [rayBeam_eq o X ht]; exact (X.clear.outline 0).zero (o.ray ht)
  radial {s t} hs hst b := by
    have ht := hs.trans_le hst
    rw [rayBeam_eq o X hs, rayBeam_eq o X ht]
    simpa only [smul_smul, ← mul_assoc, div_mul_cancel₀ _ ht.ne'] using
      (X.clear.outline 0).radial (o.ray ht) (div_pos hs ht) ((div_le_one ht).mpr hst) (t*b)
  sharp {t} ht h r := by
    rw [rayBeam_eq o X ht]
    have hy := o.ray ht
    have q := (X.clear.outline 0).toDeclines
    rcases le_or_gt h 0 with hh | hh
    · rw [simplexVol_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hh ht.le), mul_zero]
      exact ⟨TailLE.nonneg, (tail_free q hy hh).mono⟩
    rw [tail_deriv q hy (X.clear.clear.deriv hy hh)]
    have e := vol_scale o.z (h/t) ht ht
    rw [mul_div_cancel₀ _ ht.ne', div_self ht.ne', one_pow, one_mul] at e
    rw [e]

def reel : Reel ((P.outer I).shutter (v.outer V) (X.air.outer V)) (Fintype.card ι) where
  showAt := o.rayBeam X
  density := o.density X
  rate p := X.coeff * simplexVol o.z p
  price hp := by rw [simplexVol_of_pos _ hp, density]; ring
  zero := by rw [simplexVol_of_nonpos _ le_rfl, mul_zero]
  law := o.law X

lemma showAt {t} (ht : 0 < t) (h) :
    (o.reel X).showAt t h = X.chart 0 (t • o.z) h :=
  o.rayBeam_eq X ht h

variable [(V.prod U).CI]

abbrev flag := (o.reel X).flag

lemma fits {p t h} (ht : 0 < t) (hh : h ≤ t * p) :
    ((o.flag X).shaft p).Holds (X.chart 0 (t • o.z) h) := by
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (le_flange (Fintype.card ι) p) ht.le)
  erw [← showAt o X ht]
  exact (o.reel X).law.holds _ ht hh'

lemma rate (hd : 0 < Fintype.card ι) (p) :
    ((o.flag X).shaft p).rate = X.coeff * simplexVol o.z p := by
  let u := flange (Fintype.card ι) p
  change ((o.reel X).law.jet u).rate = _
  rw [RadialLaw.rate_jet]
  change X.coeff * simplexVol o.z (flange _ _) = _
  rcases le_total 0 p with h | h
  · rw [flange_eq hd h]
  rw [flange, zero_pow hd.ne', max_eq_left h, simplexVol_of_nonpos _ h,
    simplexVol_of_nonpos _ le_rfl]

end Venue

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
