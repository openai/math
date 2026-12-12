module

public import OAI.NumberTheory.Transcendence.Exponential.RR.FTower
import OAI.NumberTheory.Transcendence.Exponential.RR.KSplitter
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap

/-!
# Disk sheets

The cover becomes regular over the geometric scalars. We can
thus apply the disk theorem for regular covers of unit degree.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.F

open Curves MatrixApprox Arith Matrix KaehlerDifferential
open Real (exp log)
open scoped Kronecker

open IsUltrametricDist PowerSeries

variable {k : Type} [Field k] {l : Line k} {a b : Point k l.R}
  {p : ℕ} [Fact p.Prime] {v : k →+* ℂ_[p]}
  {D I α : Type} {ω : α → Ω[l.R⁄k]}

namespace Disk

def fiber (a : Point k l.R) (v : k →+* ℂ_[p]) :
    (Cover.unit l).Fiber v (v (a l.t)) := ⟨a.extend v, rfl⟩

variable (disk : Disk ω a b v)

include disk

lemma near : ‖v (b l.t) - v (a l.t)‖ < 1 := by
  rw [norm_sub_rev, ← map_sub]
  exact disk.close

variable [Cover.DiskKit]

lemma connected [CharZero k]
    {Z : Cover l} (reg : (Z.map v).Regular) (hp : ‖(Z.deg : ℂ_[p])‖ = 1)
    {z} (hz : ‖z - v (a l.t)‖ < 1) :
    Z.DiskConnected v (.id _) (v (a l.t)) z :=
  Cover.DiskKit.connected reg.1 reg (by rwa [(Z.change v).deg]) hz disk.ordinary

omit disk [Cover.DiskKit] in
lemma sub {Ω : Type} [Field Ω] {v' : k →+* Ω} {x}
    (y z : (Cover.unit l).Fiber v' x) : y = z :=
  Subtype.ext (l.sol_ext (y.property.trans z.property.symm))

omit disk [Cover.DiskKit] in
lemma regular : (Cover.unit l).Regular := by
  refine ⟨?_, by rw [Tower.deg_unit]; exact one_ne_zero⟩
  unfold Cover.SplitBy
  rw [Tower.deg_unit]
  exact ⟨fun _ => .id _ _, fun _ => ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, sub ..⟩⟩⟩

omit disk [Cover.DiskKit] in
lemma match_of {Ω : Type} [NormedField Ω] {Z : Cover l} {v' : k →+* Ω}
    {x y} {e : Z.Fiber v' x ≃ Z.Fiber v' y} (h : Z.IsDiskEquiv (.id _) e)
    (p) : Z.DiskMatch p (e p) :=
  h p
lemma matched [CharZero k] : (Cover.unit l).DiskMatch (fiber a v) (fiber b v) := by
  obtain ⟨e,h⟩ := disk.connected (regular.map v) (by simp [Tower.deg_unit]) disk.near
  rw [sub (fiber b v) (e (fiber a v))]
  exact match_of h _


lemma forms_b [CharZero k] (i n) : ‖coeff n (series b v (ω i))‖ ≤ 1 := by
  have h := disk.matched.coeff_shift ((Cover.unit l).ω.symm (ω i)) n
  unfold series
  rw [show b.extend v = (fiber b v).val from rfl, ← h.tsum_eq]
  refine (norm_tsum_le _).trans (ciSup_le fun j => ?_)
  rw [norm_mul, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (by positivity) (norm_natCast_le_one ..)).trans (pow_le_one₀ (by positivity) disk.near.le))).trans (disk.forms i j)

variable [Algebra k qbar] {Y : FinEt k l.R}

omit disk [Cover.DiskKit] in
lemma at_bijective (w : Sol v qbar) :
    Function.Bijective (atFiber (Y := Y) (a := a) w) := by
  let f : Over Y (a.extend v) ≃ (cover Y).Fiber v (v (a l.t)) :=
    { toFun := fun p => ⟨p.val, DFunLike.congr_fun p.property _⟩
      invFun := fun p => ⟨p.val, l.sol_ext p.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact f.bijective.comp (bijective_conjugate w)

variable [NumberField k] [CurveTopo] [CurveConn]

lemma analytic (gal : GaloisCover Y a)
    (hp : ¬ p ∣ Nat.card (Sheet Y a)) (z) (hz : ‖z - v (a l.t)‖ < 1) :
    (cover Y).DiskConnected v (.id _) (v (b l.t)) z := by
  rw [← deg_cover] at hp
  have hd : (cover Y).deg ≠ 0 := by intro h; simp [h] at hp
  have hu : ‖((cover Y).deg : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap, norm_one, mul_one,
      Padic.norm_natCast_eq_one_iff]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hp
  have rg : ((cover Y).map v).Regular := by
    let := v.toAlgebra
    have : Algebra.IsAlgebraic k qbar := .tower_top (K := ℚ) _
    let w := IsAlgClosed.lift (R := k) (S := qbar) (M := ℂ_[p])
    let e := (cover Y).tensorChange qbar
    exact (gal.cohesive.regular gal.rich (by rwa [e.deg])).change
      (e.ofFactor ((cover Y).change v) w.toRingHom (RingHom.ext w.commutes))
  exact (disk.connected rg hu disk.near).symm.trans (disk.connected rg hu hz)

lemma matching (gal : GaloisCover Y a)
    (ea : D ≃ Sheet Y a) (eb : D ≃ Sheet Y b)
    (hp : ¬ p ∣ Nat.card D) (w : Sol v qbar) :
    ∃! m, Matching ea eb w m := by
  rw [Nat.card_congr ea] at hp
  obtain ⟨e,h⟩ := disk.analytic gal hp (v (a l.t)) (by simp)
  let f := ea.trans (.ofBijective _ (at_bijective w))
  let g := eb.trans (.ofBijective _ (at_bijective w))
  let m := g.trans (e.trans f.symm)
  have hm : Matching ea eb w m := by
    intro i
    change (cover Y).DiskMatch (g i) (f (f.symm (e (g i))))
    simpa using match_of h (g i)
  exact ⟨m, hm, fun _ hm' => Equiv.ext fun i => f.injective ((hm' i).unique (hm i))⟩

end Disk

end OAI.NumberTheory.Transcendence.Exponential.RR.F
