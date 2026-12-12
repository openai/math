module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.ColumnDescend
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Plus
import Mathlib.RingTheory.Henselian
import OAI.NumberTheory.Transcendence.Groups.Group.Localization

/-!
# Central isogeny lifting over a strictly local trait
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups
open Matrix hiding mul_inv_rev

local notation "gm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

open Deep

variable {R k : Type} [CommRing R] [Field k] [CharZero k] [IsAlgClosed k]
  {r : R} {f : R →+* k} {d : ℕ}

open Polynomial in
lemma unit_root (t : Trait r f) (hd : 0 < d) {x : R} (hx : IsUnit x) :
    ∃ y, y ^ d = x := by
  have : IsAdicComplete (Ideal.span {r}) R := by rw [← Whole.iff]; exact t.whole
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (f x) hd
  obtain ⟨z,rfl⟩ := t.surj a
  let p := X ^ d - C x
  have hz : f z ≠ 0 := fun h => (hx.map f).ne_zero (by rw [← ha, h, zero_pow hd.ne'])
  have h : p.eval z ∈ Ideal.span {r} := by
    rw [Ideal.mem_span_singleton, ← t.ker]
    simp [p, ha]
  have hu : IsUnit ((derivative p).eval z) := by
    rw [t.isUnit]
    simpa [p, derivative_X_pow] using mul_ne_zero (Nat.cast_ne_zero (R := k) |>.mpr hd.ne')
      (pow_ne_zero (d-1) hz)
  obtain ⟨y,hy,-⟩ := HenselianRing.is_henselian p (monic_X_pow_sub_C x hd.ne') z h (hu.map _)
  exact ⟨y, by simpa [IsRoot,p,sub_eq_zero] using hy⟩

variable [Algebra qbar R] (t : Trait r f) {ι : R →ₐ[qbar] ℂ}
include t

lemma root_inv_mem (hd : 0 < d) {x : R} (hx : IsUnit x)
    {z : ℂ} (hz : ι x = z ^ d) : z ≠ 0 ∧ z⁻¹ ∈ ι.range := by
  have zn : z ≠ 0 := fun e => (hx.map ι).ne_zero (by rw [hz,e,zero_pow hd.ne'])
  obtain ⟨y,hy⟩ := unit_root t hd (hx.unit⁻¹).isUnit
  have hp : (ι y * z)^d = 1 := by
    rw [mul_pow, ← map_pow, hy, ← hz, ← map_mul,
      show ↑(hx.unit⁻¹) * x = (1 : R) from Units.inv_mul hx.unit, map_one]
  have hm : ι y * z ∈ qbar :=
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hd (by
      rw [hp]
      exact isAlgebraic_one))
  have e : z⁻¹ = (ι y * z) ^ (d-1) * ι y := by
    apply mul_right_cancel₀ zn
    rw [inv_mul_cancel₀ zn, mul_assoc, ← pow_succ, Nat.sub_add_cancel hd, hp]
  refine ⟨zn, e.symm ▸ mul_mem (pow_mem ?_ _) ⟨y,rfl⟩⟩
  exact ι.range.algebraMap_mem (⟨_, hm⟩ : qbar)

lemma of_dual {m : Type} [Fintype m] (hinj : Function.Injective ι) (hd : 0 < d)
    (x y : m → ℂ) (hx : ∀ i, x i ^ d ∈ ι.range) (hy : ∀ i, y i ^ d ∈ ι.range)
    (hxy : ∀ i j, x i * y j ∈ ι.range)
    (hs : ∑ i, y i * x i = 1) : ∀ i, x i ∈ ι.range ∧ y i ∈ ι.range := by
  choose z hz using fun i => show ∃ _, _ from hxy i i
  have h : ∑ i, z i = 1 := hinj (by
    rw [map_sum,map_one, ← hs]
    exact Finset.sum_congr rfl fun _ _ => (hz _).trans (mul_comm ..))
  obtain ⟨j,hj⟩ : ∃ i, IsUnit (z i) := by
    simp_rw [t.isUnit]
    by_contra! n
    replace h := congrArg f h
    simp [n] at h
  obtain ⟨a,ha⟩ := hx j
  obtain ⟨b,hb⟩ := hy j
  have hu : IsUnit (a*b) := by
    rw [show a*b = z j ^ d from (show Function.Injective ι.toRingHom from hinj) (by rw [map_mul,map_pow,ha,hb,hz,mul_pow])]
    exact hj.pow _
  obtain ⟨na,ma⟩ := root_inv_mem t hd (isUnit_of_mul_isUnit_left hu) ha
  obtain ⟨nb,mb⟩ := root_inv_mem t hd (isUnit_of_mul_isUnit_right hu) hb
  intro i
  exact ⟨by simpa only [mul_inv_cancel_right₀ nb] using mul_mem (hxy i j) mb,
    by simpa only [inv_mul_cancel_left₀ na] using mul_mem ma (hxy j i)⟩

lemma lift_strict (hinj : Function.Injective ι) (hc : c.GenericGood)
    {x} (hx : x ∈ G.pts R) : (c.fiber x).Nonempty := by
  obtain ⟨D⟩ := exists_dual hc
  obtain ⟨y,hy,he⟩ := hc.good.iso.surj (G.map_mem ι.toRingHom hx)
  let z := y * gm (algebraMap qbar ℂ) D.basis
  have tests (i) : dualTest D.d z i ∈ ι.range := by
    unfold z
    rw [← D.descends hy, he, aeval_glEntries_map]
    exact ⟨_, rfl⟩
  have entries (j) := of_dual t hinj D.pos (fun i => z.val i j) (fun i => (z⁻¹).val j i)
    (fun i => tests (j,.inl (false,i))) (fun i => tests (j,.inl (true,i)))
    (fun i k => tests (j,.inr (i,k)))
    (by change ((z⁻¹).val * z.val) j j = 1; rw [Units.inv_mul, one_apply_eq])
  obtain ⟨Y,hY⟩ : y ∈ (gm ι.toRingHom).range := by
    have bref : gm (algebraMap qbar ℂ) D.basis ∈ (gm ι.toRingHom).range :=
      ⟨gm (algebraMap qbar R) D.basis,
        Units.ext (Matrix.ext fun _ _ => ι.commutes _)⟩
    apply ((gm ι.toRingHom).range.mul_mem_cancel_right bref).mp
    refine exists_GL_map ι.toRingHom hinj z ?_
    rintro ⟨_ | _,i,j⟩
    · exact (entries j i).1
    · exact (entries i j).2
  have mem := (c.H.map_mem_iff ι.toRingHom hinj).mp (hY.symm ▸ hy)
  refine ⟨Y, mem, GLmap_injective ι.toRingHom hinj ?_⟩
  have h := hc.good.iso.toIsHom.of_injective ι.toRingHom hinj
  rw [← h.q_map _ mem,hY,he]

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
