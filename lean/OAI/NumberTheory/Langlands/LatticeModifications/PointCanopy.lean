module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dais
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Roof
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxUpper

/-!
# Upper bound and radial gate for a point job

From the rectangular box upper bound. `Roof` is fixed viewport, all
depths. The rent matches the simplex volume exactly at positive prices;
at price zero we only need a weak inequality.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

namespace Fleck

variable {I : Type} {k : ℕ} {v : I → Venue l y} (f : Fleck v k)

lemma prod_dir : ∏ i, f.dir i = f.blot.jac := by
  rw [Fintype.prod_prod_type, Fintype.prod_unique]
  change ∏ i : S.clock.Osc, f.blot.w i.1 = ∏ i, f.blot.w i ^ S.clock.dim i
  rw [Fintype.prod_sigma]
  simp

lemma stand_vol (o : (y k).Ordinary)
    {d j : ℝ} (hd : 0 < d) (hj : 0 < j) :
    (f.plinth o).stand.area * simplexVol (d • f.dir) (j*d) = f.blot.rent j := by
  have e : Fintype.card (S.Pegboard {k}) = S.clock.totalDim := by
    rw [Fintype.card_prod, Fintype.card_unique, one_mul, ClockData.card_osc]
  rw [Plinth.stand_area]
  change f.blot.area * _ = _
  simp only [simplexVol, ite_eq_right (mul_pos hj hd).not_ge, mul_pow, Pi.smul_apply,
    smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    prod_dir, e, Blot.rent]
  field_simp

end Fleck

namespace Station

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}] {U : UFrame I}
  {r : Station I l y} {A : Badges} {c : Capsule C (r.poses A)}

theorem roof {k : ℕ} {f : Fleck r.v k} {hc : c.Valid U} {v : Viewport U}
    (hf : Flight U A r.x r.micro) (ha : ∀ i, ((r.v i).quake k).Ahead)
    {x} (hfirst : f.FirstLight U x)
    (o : (y k).Ordinary) (hs : A.slots = {k})
    (nw : S.clock.Native p ((y k).order false) f.blot.w)
    {cost : ℕ → ℝ} (hu : ∀ b : Stand r.v {k}, b.Good U cost → b.Staffed r A U →
      b.Upper r A v (c.book hc v).book.surface) :
    (r.lease A f c).Roof hc v := by
  let b := (f.plinth o).stand
  let P := (c.book hc v).book.surface
  have hb : b.Upper r A v P := hu b (f.stand_good o hfirst _) (r.stand_staffed A f o hf hs)
  have w {d : ℝ} (hd : 0 < d) : d • f.dir ∈ Crystal.wing b.cone :=
    b.goodCone.toWing (b.goodCone.smul_mem hd (f.stand_dir o nw))
  have sky {d} (hd : 0 < d) : (r.lease A f c).sky v d = b.sky r A v (d • f.dir) :=
    congrArg _ (r.stand_jobs_eq_field A f o (by simp [hs]) ha nw c v hd).symm
  have box {d} (hd : 0 < d) (j) :
      (r.lease A f c).box hc v d j = b.ask r A v P (d • f.dir) (j*d) := by
    rw [Lease.box, sky hd]
    rfl
  have nn {j} (hj : 0 ≤ j) : 0 ≤ (r.lease A f c).r j :=
    mul_nonneg (r.s0.sigma_pos A).le (f.blot.rent_nonneg nw.pos hj)
  constructor
  · exact continuous_const.mul f.blot.rent_continuous
  · exact nn
  · exact fun _ hx _ _ le => mul_le_mul_of_nonneg_left
      (f.blot.rent_mono nw.pos hx le) (r.s0.sigma_pos A).le
  · intro d hd j
    rw [Lease.HasBox, box hd, sky hd]
    exact hb.forms (w hd) _
  · intro d d' hd h j
    have hd' := hd.trans_le h
    rw [box hd, box hd']
    have e := (hb.gate _).radial (h := j*d') (w hd') (div_pos hd hd')
      ((div_le_one hd').mpr h) le_rfl
    rwa [smul_smul, div_mul_cancel₀ _ hd'.ne',
      mul_left_comm _ j, div_mul_cancel₀ _ hd'.ne'] at e
  · intro d hd x y hy h
    rw [box hd, box hd]
    have hs := mul_nonneg (sub_nonneg.mpr h) hd.le
    have e := hb.cost (w hd) (y*d) _ hs
    rw [show y*d-(y-x)*d = x*d by ring] at e
    refine e.trans (mul_le_mul_of_nonneg_left ?_ hs)
    rcases hy.eq_or_lt with hy|hy
    · simp only [← hy, zero_mul, simplexVol, ite_eq_left le_rfl, mul_zero]
      exact nn le_rfl
    · rw [mul_assoc, f.stand_vol o hd hy]
      exact le_rfl

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
