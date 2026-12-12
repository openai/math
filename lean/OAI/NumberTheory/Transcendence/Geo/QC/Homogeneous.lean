module

public import OAI.NumberTheory.Transcendence.Geo.QC.Runge
public import OAI.NumberTheory.Transcendence.Geo.QC.LaurentCover
public import OAI.NumberTheory.Transcendence.Geo.Katz.HolFunc

/-!
# Laurent model from homogeneous representatives

We combine the polyannulus calculations to get a `LaurentCover`, given
that sections on each intersection are identified with holomorphic
families of homogeneous functions on the corresponding product of
full and punctured lines.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Filter Topology Function

namespace QC.Laurent
open Box

variable {ι : Type} [Fintype ι] {s : Finset ι} {d : ℤ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

abbrev zone (s : Finset ι) := (Box.standard (s : Set ι)).domain

omit [Fintype ι] in
lemma zone_mem {z} : z ∈ zone s ↔ ∀ i ∈ s, z i ≠ 0 := Iff.rfl

lemma zone_univ {z} : z ∈ zone (Finset.univ : Finset ι) ↔ ∀ i, z i ≠ 0 := by
  simp [zone_mem]

omit [Fintype ι] in
lemma zone_smul {z} (h : z ∈ zone s) {c : ℂ} (hc : c ≠ 0) : c • z ∈ zone s :=
  fun _ hi => mul_ne_zero hc (h _ hi)

lemma mono_smul (m : ι → ℤ) {c : ℂ} (hc : c ≠ 0) (z) :
    mono m (c • z) = c ^ (∑ i, m i) * mono m z := by
  rw [show c • z = (fun _ => c) * z from rfl, mono_mul, mono]
  congr 1
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.prod_insert h, Finset.sum_insert h, zpow_add₀ hc, ih]


structure Weight (P : Opens E) (s : Finset ι) (d : ℤ) (f : E × (ι → ℂ) → ℂ) : Prop
    extends IsHol P (Box.standard (s : Set ι)) f where
  scale {p} (hp : p ∈ P) {z} (hz : z ∈ zone s) {c : ℂ} (hc : c ≠ 0) :
    f (p,c • z) = c ^ d * f (p,z)

variable {P : Opens E} {f : E × (ι → ℂ) → ℂ}

/-- Coefficient; the same as `coeff` but using that our reference point is `1`. -/
def mode (f : E × (ι → ℂ) → ℂ) (m : ι → ℤ) (p : E) :=
  coeffMap m (orbitMap f (p,1))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
lemma coeff_std : coeff (Box.standard (s : Set ι)) f = mode f := by
  funext m p
  simp [coeff, mode, Box.standard]


variable [FiniteDimensional ℂ E] {p : E}

lemma Weight.sum (h : Weight P s d f) (hp : p ∈ P) (m) (hm : mode f m p ≠ 0) :
    ∑ i, m i = d := by
  have two : (2:ℂ) ≠ 0 := by norm_num
  have one : 1 ∈ zone s := fun _ _ => one_ne_zero
  have e : orbitMap f (p, (2:ℂ) • 1) = ((2:ℂ) ^ d) • orbitMap f (p,1) := by
    ext t
    rw [h.toIsHol.orbit_apply (x := (p, (2:ℂ) • 1)) hp (zone_smul one two),
      ContinuousMap.smul_apply, h.toIsHol.orbit_apply (x := (p,1)) hp one,
      smul_mul_assoc, h.scale hp ((Box.standard _).mul_rot one _) two, smul_eq_mul]
  have eq := (h.toIsHol.projection m hp).2 _ (zone_smul one two)
  rw [e, map_smul, coeff_std, mono_smul m two, mono_one, mul_one] at eq
  have E : (2:ℂ) ^ (∑ i, m i) = (2:ℂ) ^ d := mul_right_cancel₀ hm ((mul_comm ..).trans eq.symm)
  exact (zpow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective
    (Complex.ofReal_injective (by simpa))


lemma Weight.support (h : Weight P s d f) (hp : p ∈ P) (m : Exp ι d)
    (hm : mode f m p ≠ 0) : Exp.Allowed s m :=
  (Box.allowed_standard _ _).mp (h.toIsHol.coeff_allowed hp m (by rwa [coeff_std]))

lemma Weight.ext_mode {g} (hf : Weight P s d f) (hg : Weight P s d g)
    (hp : p ∈ P) (e : ∀ m : Exp ι d, mode f m p = mode g m p)
    {z} (hz : z ∈ zone s) : f (p,z) = g (p,z) := by
  rw [← hf.toIsHol.total_coeff hp hz, ← hg.toIsHol.total_coeff hp hz,
    coeff_std, coeff_std, total, total]
  refine tsum_congr fun m => ?_
  unfold term
  congr 1
  by_cases hm : ∑ i, m i = d
  · exact e ⟨m,hm⟩
  · rw [not_ne_iff.mp (mt (hf.sum hp m) hm), not_ne_iff.mp (mt (hg.sum hp m) hm)]

lemma Expansion.weight {c} (hc : Expansion P (Box.standard (s : Set ι)) c)
    (h : ∀ p ∈ P, ∀ m, c m p ≠ 0 → ∑ i, m i = d) :
    Weight P s d (total c) where
  toIsHol := hc.isHol
  scale {p} hp {z} _ {a} ha := by
    rw [total, total, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [term, mono_smul _ ha, term]
    by_cases hm : c m p = 0
    · simp [hm]
    · rw [h p hp m hm, mul_left_comm]

lemma Weight.extract (hf : Weight P Finset.univ d f) (s : Finset ι)
    (keep : (ι → ℤ) → Prop) [DecidablePred keep]
    (hk : ∀ p ∈ P, ∀ m : Exp ι d, keep m → mode f m p ≠ 0 → Exp.Allowed s m) :
    ∃ g, Weight P s d g ∧
      ∀ p ∈ P, ∀ m, mode g m p = if keep m then mode f m p else 0 := by
  let c m := if keep m then mode f m else fun _ => 0
  have nz {p m} (h : c m p ≠ 0) : keep m ∧ mode f m p ≠ 0 := by
    unfold c at h
    split at h
    · exact ⟨‹_›,h⟩
    · exact (h rfl).elim
  have hs p (hp : p ∈ P) m (h : c m p ≠ 0) := hf.sum hp m (nz h).2
  have old := hf.toIsHol.expansion
  rw [coeff_std] at old
  have exp : Expansion P (Box.standard (s : Set ι)) c := {
    analytic m := by unfold c; split; exact old.analytic m; exact analyticOnNhd_const
    allowed hp m h := (Box.allowed_standard _ _).mpr
      (hk _ hp ⟨m,hs _ hp _ h⟩ (nz h).1 (nz h).2)
    growth hp _ _ hz := by
      obtain ⟨C,hC⟩ := old.growth hp (zone_univ.mpr hz) hz
      refine ⟨max C 0, hC.mono fun q hq m => ?_⟩
      unfold c
      split
      · exact (hq m).trans (le_max_left ..)
      · simp
  }

  refine ⟨total c, exp.weight hs, fun p hp m => ?_⟩
  rw [← coeff_std (s := s), exp.coeff_total hp]
  by_cases h : keep m <;> simp [c,h]


open Cech

variable {X : Type} [TopologicalSpace X] {B : Type} [CommRing B]

/-- Representation of chart sections by homogeneous holomorphic
functions. We prescribe explicit sections representing monomials on
the full intersection. -/
structure ChartModel (P : Opens E) (U : ι → Opens X) (F : AbSh (TopSite X))
    (B : Type) [CommRing B] [F.Scalar B]
    (d : ℤ) (monomial : Exp ι d → Full U F) where
  scalars : B ≃+* HolFunc P
  eval (s : Finset ι) : Sec U F s → E × (ι → ℂ) → ℂ
  add (v w : Full U F) (p : P) {z} (hz : z ∈ zone (Finset.univ : Finset ι)) :
    eval Finset.univ (v + w) (p,z) = eval Finset.univ v (p,z) + eval Finset.univ w (p,z)
  smul (a : B) (v : Full U F) (p : P) {z} (hz : z ∈ zone (Finset.univ : Finset ι)) :
    eval Finset.univ (a • v) (p,z) = scalars a p * eval Finset.univ v (p,z)
  restrict_eq {s : Finset ι} (hs : s.Nonempty) (v : Sec U F s) (p : P)
      {z} (hz : z ∈ zone (Finset.univ : Finset ι)) :
    eval Finset.univ (restrict U F s v) (p,z) = eval s v (p,z)
  weight {s : Finset ι} (hs : s.Nonempty) (v : Sec U F s) : Weight P s d (eval s v)

  separates {s : Finset ι} (hs : s.Nonempty) (v w : Sec U F s) :
    (∀ (p : P) (z), z ∈ zone s → eval s v (p,z) = eval s w (p,z)) → v = w
  represents {s : Finset ι} (hs : s.Nonempty) (g) (hg : Weight P s d g) :
    ∃ v, ∀ (p : P) (z), z ∈ zone s → eval s v (p,z) = g (p,z)
  eval_mono (m) (p : P) {z} (hz : z ∈ zone (Finset.univ : Finset ι)) :
    eval Finset.univ (monomial m) (p,z) = mono m z

omit [FiniteDimensional ℂ E] in
lemma Weight.orbit_one (h : Weight P s d f) (hp : p ∈ P) (t) :
    orbitMap f (p,1) t = f (p,rot t) := by
  rw [h.toIsHol.orbit_apply (x := (p,1)) hp (fun _ _ => one_ne_zero), one_mul]

omit [Fintype ι] in
lemma rot_mem (t) : rot t ∈ zone s :=
  fun _ _ => by simp [rot]

namespace ChartModel
variable {U : ι → Opens X} {F : AbSh (TopSite X)} [F.Scalar B] [Nonempty ι]
  {monomial : Exp ι d → Full U F}
  (M : ChartModel P U F B d monomial)

def value (v : Full U F) (m : Exp ι d) : B :=
  M.scalars.symm
    ⟨fun p => mode (M.eval _ v) m p, mode (M.eval _ v) m,
      by simpa only [coeff_std] using (M.weight Finset.univ_nonempty v).toIsHol.coeff_analytic m,
      fun _ => rfl⟩

lemma value_eval (v : Full U F) (m : Exp ι d) (p : P) :
    M.scalars (M.value v m) p = mode (M.eval _ v) m p := by
  erw [value, RingEquiv.apply_symm_apply]; rfl


def linear : Full U F →ₗ[B] (Exp ι d → B) where
  toFun := M.value
  map_add' v w := by
    funext m
    apply M.scalars.injective
    ext p
    rw [Pi.add_apply, map_add, HolFunc.add_apply, value_eval, value_eval, value_eval]
    unfold mode
    rw [← map_add]
    congr 1
    ext t
    simp only [ContinuousMap.add_apply, (M.weight Finset.univ_nonempty _).orbit_one p.prop]
    exact M.add v w p (rot_mem t)
  map_smul' a v := by
    funext m
    apply M.scalars.injective
    ext p
    rw [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, HolFunc.mul_apply, value_eval, value_eval]
    unfold mode
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext t
    rw [ContinuousMap.smul_apply, (M.weight Finset.univ_nonempty _).orbit_one p.prop,
      (M.weight Finset.univ_nonempty _).orbit_one p.prop]
    exact M.smul a v p (rot_mem t)


lemma linear_eval (v : Full U F) (m : Exp ι d) (p : P) :
    M.scalars (M.linear v m) p = mode (M.eval _ v) m p := M.value_eval ..

lemma restrict_eval (hs : s.Nonempty) (v : Sec U F s) (m : Exp ι d) (p : P) :
    M.scalars (M.linear (restrict U F s v) m) p = mode (M.eval _ v) m p := by
  rw [linear_eval]
  unfold mode
  congr 1
  ext t
  rw [(M.weight Finset.univ_nonempty _).orbit_one p.prop, (M.weight hs _).orbit_one p.prop]
  exact M.restrict_eq hs v p (rot_mem t)

lemma injective : Injective M.linear := by
  intro v w e
  refine M.separates Finset.univ_nonempty _ _ (fun p z hz =>
    (M.weight Finset.univ_nonempty v).ext_mode (M.weight Finset.univ_nonempty w)
      p.prop (fun m => ?_) hz)
  rw [← M.linear_eval v m p, ← M.linear_eval w m p, e]

include M in
lemma inj (hs : s.Nonempty) : Injective (restrict U F s) := by
  intro v w e
  refine M.separates hs _ _ (fun p z hz =>
    (M.weight hs v).ext_mode (M.weight hs w)
      p.prop (fun m => ?_) hz)
  rw [← M.restrict_eval hs v m p, ← M.restrict_eval hs w m p, e]


lemma extract (hs : s.Nonempty) (v : Full U F)
    (keep : (ι → ℤ) → Prop) [DecidablePred keep]
    (hk : ∀ m : Exp ι d, keep m → M.linear v m ≠ 0 → Exp.Allowed s m) :
    ∃ w, ∀ m : Exp ι d, M.linear (restrict U F s w) m = if keep m then M.linear v m else 0 := by
  have hq p (hp : p ∈ P) (m : Exp ι d) k (hm : mode (M.eval _ v) m p ≠ 0) := hk m k fun e =>
    hm (by rw [← M.linear_eval v m ⟨p,hp⟩, e, map_zero, HolFunc.zero_apply])
  obtain ⟨g,hg,mode_eq⟩ := (M.weight Finset.univ_nonempty v).extract s keep hq
  obtain ⟨w,hw⟩ := M.represents hs g hg
  refine ⟨w, fun m => M.scalars.injective (HolFunc.ext (fun p => ?_))⟩
  have e : mode (M.eval s w) m p = mode g m p := by
    unfold mode
    congr 1
    ext t
    rw [(M.weight hs _).orbit_one p.prop, hg.orbit_one p.prop]
    exact hw p _ (rot_mem t)
  rw [M.restrict_eval hs, e, mode_eq p p.prop]
  split
  · exact (M.linear_eval v m p).symm
  · rw [map_zero, HolFunc.zero_apply]


def cover (good : Good U F) : LaurentCover U F B d where
  good := good
  inj _ := M.inj
  coeff := M.linear
  injective := M.injective
  mono := monomial
  coeff_mono e e' := by
    apply M.scalars.injective
    ext p
    have orb : orbitMap (M.eval _ (monomial e)) (p,1) = UnitAddTorus.mFourier e := by
      ext t
      rw [(M.weight Finset.univ_nonempty _).orbit_one p.prop,
        M.eval_mono _ p (rot_mem t), wave]
    rw [M.linear_eval, mode, orb, coeff_wave]
    split
    · next h => rw [ite_eq_left (Exp.ext h), map_one, HolFunc.one_apply]
    · next h => rw [ite_eq_right (fun h' => h (congrArg _ h')), map_zero, HolFunc.zero_apply]
  positive i v := by
    obtain ⟨w,hw⟩ := M.extract Finset.univ_nonempty v (fun m => 0 ≤ m i)
      (fun _ _ _ j hj => False.elim (hj (Finset.mem_univ _)))
    exact ⟨_,hw⟩
  range_iff s hs v := by
    constructor
    · rintro ⟨w,rfl⟩ m hm
      by_contra he
      apply hm
      apply M.scalars.injective
      rw [map_zero]
      ext p
      rw [HolFunc.zero_apply, M.restrict_eval hs]
      exact not_ne_iff.mp (mt ((M.weight hs w).support p.prop m) he)
    · intro h
      obtain ⟨w,hw⟩ := M.extract hs v (fun _ => True) (fun m _ => h m)
      exact ⟨w,M.injective (funext fun m => by simpa using hw m)⟩

end ChartModel
end QC.Laurent
end OAI.NumberTheory.Transcendence
