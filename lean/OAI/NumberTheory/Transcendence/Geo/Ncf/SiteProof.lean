module

public import OAI.NumberTheory.Transcendence.Geo.Ncf.SiteFacts
import OAI.NumberTheory.Transcendence.Geo.Ncf.Smooth
import OAI.NumberTheory.Transcendence.Geo.Log.TwistExact
import OAI.NumberTheory.Transcendence.Deep.Frob.LiftExchange
import OAI.NumberTheory.Transcendence.Geo.Ncf.Strict
import OAI.NumberTheory.Transcendence.Geo.Log.SNCBundle
import OAI.NumberTheory.Transcendence.Geo.QC.Finite

/-!
# Twisting computation at the puncture

Checking the single stalk acyclicity condition of the
Gauss-Manin criterion. Input the monomial equation for `d`
and the identity `d' θ = s dlog d`; it suffices that the numbers
`s m_i / d'(z)` avoid integers in `[0, m_i)`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial IsLocalRing
open OAI.NumberTheory.Transcendence LogSch LogFam

variable {d : ℂ[X]} (hd : d.Separable) {z : ℂ} (hz : d.eval z = 0)
    (s : ℂ) (hs : (s / (derivative d).eval z).re ∉ Set.Ico 0 1)
    {ι : Type} [Fintype ι]

local notation "a" => Polynomial.eval z (derivative d)
local notation "w" => Polynomial.X - C z

include hd hz

namespace OAI.NumberTheory.Transcendence.Diff

private lemma nonzero : a ≠ 0 := by
  obtain ⟨_,_,e⟩ := hd
  intro ha
  simpa [hz,ha] using congrArg (Polynomial.eval z) e

include hs in
private lemma avoid {j n : ℕ} (hj : j < n) : a * j ≠ s * n := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_le j |>.trans_lt hj
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  intro e
  apply hs
  rw [show s / a = j / (n : ℂ) by rw [div_eq_div_iff (nonzero hd hz) hn', ← e, mul_comm],
    ← Complex.ofReal_natCast, ← Complex.ofReal_natCast n, ← Complex.ofReal_div,
    Complex.ofReal_re]
  exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast hj)⟩

variable {A : Type} [CommRing A] [IsLocalRing A] (β : ℂ[X] →+* A)

local notation "k" => residue A
local notation "ρ" => RingHom.comp (RingHom.comp k β) C

omit hd hz in
private lemma res_eval (h : ¬ IsUnit (β (w))) (q : ℂ[X]) :
    k (β q) = ρ (q.eval z) := by
  have e : (k).comp β = (ρ).comp (evalRingHom z) := by
    ext
    · simp
    · simpa [sub_eq_zero] using (residue_eq_zero_iff _).mpr h
  exact DFunLike.congr_fun e q

private lemma res_assoc (h : ¬ IsUnit (β (w))) :
    Associated (β d) (β (w)) := by
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr hz
  have e : q.eval z = a := by simp [eq, derivative_mul]
  rw [eq, map_mul]
  apply associated_mul_unit_left
  by_contra hq
  have := (residue_eq_zero_iff _).mpr hq
  rw [res_eval β h, e, map_eq_zero] at this
  exact nonzero hd hz this

include hs

private lemma twist_aux {P : Prelog A} {D : Diff P}
    (hp : P.IsLog) (hc : ∀ y, D.logConst y → IsUnit y) [Module.Free A D.Omega]
    {x : ι → P.M} (hf : P.IsFreeChart x)
    (hr : ∀ i, IsRegular (P.α (x i))) (m : ι → ℕ)
    {t : P.M} (ht : P.α t = β d)
    {u : P.M} (hu : IsUnit u) (e : t = u * ∏ i, x i ^ m i)
    {θ : D.Omega} (cl : D.cdga.d (D.ι θ) = 0)
    (eq : β (derivative d) • θ = β (C s) • D.dlog t) :
    D.cdga.TwistExactMod (D.ι θ) (D.of (β (w))) := by
  classical
  by_cases h : IsUnit (β (w))
  · exact CDGA.TwistExactMod.of_unit (h.map D.base) _
  have e' : Associated (∏ i, P.α (x i) ^ m i) (β d) := by
    rw [← ht, e, mul_comm u, map_mul, map_prod]
    simp only [map_pow]
    exact associated_mul_unit_right _ _ (hu.map _)
  refine CDGA.TwistExactMod.of_associated
    (twistExact_monomial hp hc hf hr m cl ?_)
    ((e'.trans (res_assoc hd hz β h)).map D.base)
  intro i hn v val j hj E
  have mult : multiplicity (x i) t = m i := by
    rw [e, hf.multiplicity_mul hp hn,
      multiplicity_of_isUnit_right hu, hf.multiplicity_prod hp hn]
    simp [hf.multiplicity_pow hp hn, hf.multiplicity_gen hp hn]
  apply avoid hd hz s hs hj
  apply (ρ).injective
  have H := congrArg (fun y => k (v y)) eq
  rw [map_smul v, map_smul v, smul_eq_mul, smul_eq_mul, map_mul, E, map_mul, val, mult,
    res_eval β h (derivative d)] at H
  rw [map_mul, map_mul, map_natCast, map_natCast]
  exact H

private lemma twist_map {R : Type} [CommRing R] (σ : ℂ[X] →+* R)
    {Q : Prelog R} {P : Prelog A} {f : R →+* A} {φ : Q.Hom P f}
    {B : Diff Q} {D : Diff P} (b : B.Allows D φ)
    (hp : P.IsLog) (hc : ∀ y, D.logConst y → IsUnit y) [Module.Free A D.Omega]
    {x : ι → P.M} (hf : P.IsFreeChart x)
    (hr : ∀ i, IsRegular (P.α (x i))) (m : ι → ℕ)
    {t : Q.M} (ht : Q.α t = σ d)
    {u : P.M} (hu : IsUnit u) (e : φ.map t = u * ∏ i, x i ^ m i)
    {v : B.Omega} (hv : ∀ y, ∃ r : R, r • v = y)
    (eq : σ (derivative d) • v = B.dlog t) :
    D.cdga.TwistExactMod (D.ι (f (σ (C s)) • b.omegaMap v)) (D.of (f (σ (w)))) := by
  refine twist_aux hd hz s hs (f.comp σ) hp hc hf hr m ?_ hu e ?_ ?_
  · rw [φ.comm, ht, RingHom.comp_apply]
  · rw [← map_smulₛₗ, ← b.map_ι, ← b.map.map_d, closed_of_span v hv, map_zero]
  · rw [smul_comm, RingHom.comp_apply, RingHom.comp_apply, ← map_smulₛₗ, eq, b.omegaMap_dlog]

end OAI.NumberTheory.Transcendence.Diff

namespace AlgebraicGeometry.Ncf

include hs

public lemma twist_poly {m : ι → ℕ} {Y : Scheme.{0}}
    {f : Y ⟶ Sp ℂ[X]} {V : ι → Y.IdealSheafData}
    (h : Ncf (Sp.map C) (polyIdeal d) m f V) :
    h.logFam.TwistExact (polyProjection d) (polyForm d)
      (spScalars ℂ[X] (w)) (spScalars ℂ[X] (C s)) := by
  intro p
  let b := h.logFam.allows_base (polyProjection d) p
  let σ := ((Sp ℂ[X]).𝒪.eval _ (f p) ()).comp (spScalars ℂ[X])
  have sn := h.snc.sncAt p
  choose x hx using exists_generator sn
  obtain ⟨u,e⟩ := h.log_monomial p (polyLog d (f p) ())
    (spLabels_stalk (fun _ : Unit => d) () _) Function.injective_id
    (fun _ _ => ⟨_,rfl⟩) x hx
  have : Module.Free (Y.Os p) ((h.logFam.absDiff (polyProjection d)).stalk p).Omega :=
    (h.abs_vb p).free
  refine Diff.twist_map (A := Y.Os p) hd hz s hs σ b ((ofDivisors V).isLog p) ?_ (free_all sn x hx)
    (fun i => isRegular_iff_mem_nonZeroDivisors.mpr (sn.generator_regular i (hx i))) m
    ?_ ((Group.isUnit u).map _) e (h.shape.base.span_polyForm hd (f p)) ?_
  · rintro _ ⟨y,rfl⟩
    exact (((units _).isLog _).isUnit_iff.mp (trivialAt_units _ _ y)).map _
  · exact congrArg (fun y => y (f p) ()) (polyLog_α d)
  · exact congrArg (fun y => y (f p) ()) (polyForm_dlog d hd)

end AlgebraicGeometry.Ncf

omit hd hz

namespace OAI.NumberTheory.Transcendence.NcfSiteFacts

public theorem assemblyStep : NcfSiteFacts where
  span h hd := h.span_polyForm hd
  smoothness h hd := ⟨h.flat_poly hd, h.unimodular_poly hd⟩
  twist h hd _ hz s hs := h.twist_poly hd hz s hs

end OAI.NumberTheory.Transcendence.NcfSiteFacts
