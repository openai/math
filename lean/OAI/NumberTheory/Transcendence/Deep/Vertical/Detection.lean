module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Boundary
public import OAI.NumberTheory.Transcendence.Deep.RZ.Elementary
import OAI.NumberTheory.Transcendence.Deep.RZ.Place
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# No negative jumps (function version)

On the two RZ discs suppose given regular functions modulo a
power of p such that they agree up to shift, for the line bundle of
degree -1, **at probes**. Then the functions are zero everywhere.

To see this we first prove agreement on the overlap:
the difference there vanishes along probes. Thus its support
is away from the boundary (`Side.probe_of_specializes`),
so it can be extended by zero to the whole RZ space. But global
sections are "constants" by the input `RZ.Elementary`.

Using agreement we can also glue the functions themselves to
global sections after multiplying by either homogeneous coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.PX.Detection

open Filter Topology Set Side

abbrev ring := RZ.sheaf (ContinuousMap.id (RZ D))
abbrev modSh (n : ℕ) := ring.mod n

/-- Family of values, one for each point. -/
abbrev Raw (n : ℕ) := (modSh n).Raw

def rat (n : ℕ) (a : D) : Raw n :=
  (ring.mkMod n).rawMap (RZ.ratSec _ a)

theorem rat_apply (n : ℕ) {x : RZ D} {a} (h : a ∈ x.ring) :
    rat n a x = ring.mkMod n x ⟨a,h⟩ :=
  congrArg (ring.mkMod n x) (Subtype.ext (RZ.ratSec_val _ h))

theorem rat_regAt (n : ℕ) {x : RZ D} {a} (h : a ∈ x.ring) :
    (modSh n).RegAt x (rat n a) :=
  (ring.mkMod n).regAt (RZ.regAt_ratSec _ h)

structure Horizon (n : ℕ) (d : Side) (x : RZ D) : Prop where
  disc : x ∈ d.disc
  outside : d.coord⁻¹ ∉ x.ring
  zero : rat n d.coord x = 0

variable {n : ℕ}

open Polynomial in
theorem exists_horizon {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] (f : k →+* D) (V : ValuationSubring k)
    (hn : n ≠ 0) (d : Side) :
    ∃ x : RZ D, x.ring.comap f = V ∧ Horizon n d x := by
  let := f.toAlgebra
  obtain ⟨P,hP⟩ := RZ.Place.exists_maps_of_injective (aeval d.coord).toRingHom (evalRingHom (0 : k))
    (transcendental_iff_injective.mp (d.transcendental_coord.extendScalars k))
  have hc (a) : P.Maps (f a) a := by simpa using! hP (Polynomial.C a)
  have h : P.Maps d.coord 0 := by simpa using hP X

  have hx : d.coord ∈ P.comap V := (h.mem_comap _).mpr V.zero_mem
  refine ⟨⟨P.comap V⟩, SetLike.ext (fun a ↦ (hc a).mem_comap V),
    ⟨hx, fun hi ↦ ?_, ?_⟩⟩
  · obtain ⟨a,ha,-⟩ := (P.mem_comap V).mp hi
    have hz := ha.mul h
    rw [inv_mul_cancel₀ d.coord_ne, mul_zero] at hz
    exact one_ne_zero (P.one.unique hz)
  · rw [rat_apply n (x := ⟨P.comap V⟩) hx, ring.mkMod_eq_zero]
    apply (RZ.natCast_dvd_iff _ n (Nat.cast_ne_zero.mpr hn) _).mpr
    have hz : P.Maps (d.coord / n) 0 := by
      simpa [div_eq_mul_inv] using h.mul (hc (n : k)⁻¹)
    exact (hz.mem_comap V).mpr V.zero_mem

theorem global_zero (H : RZ.Elementary) (hn : n ≠ 0) (d : Side)
    (s : Raw n) (hs : ∀ x, (modSh n).RegAt x s)
    (hz : ∀ x, Horizon n d x → s x = 0) (x : RZ D) :
    s x = 0 := by
  have : IsAlgClosure ℚ (algebraicClosure ℚ D) := by
    convert! algebraicClosure.isAlgClosure ℚ D using 1
  have : IsAlgClosed (algebraicClosure ℚ D) := IsAlgClosure.isAlgClosed ℚ
  let f := (algebraicClosure ℚ D).val.toRingHom
  let V := x.ring.comap f
  obtain ⟨t, rfl⟩ := ring.mkMod_raw_surjective n s
  have hn' : (n : D) ≠ 0 := Nat.cast_ne_zero.mpr hn
  obtain ⟨a,ha,e⟩ := H f V n hn (fun w ↦ t w.val)
    (fun w ↦ (t w.val).property)
    (fun w ↦ (continuous_subtype_val.tendsto w).eventually
      ((RZ.regAt_mod_iff _ n hn' t w.val).mp (hs w.val)))
  have eqz (y : RZ D) (hy : y.ring.comap f = V) :
      (ring.mkMod n).rawMap t y = 0 ↔ a / n ∈ V := by
    have hw : y ∈ RZ.over (f '' (V : Set _)) := by
      rw [← hy]
      exact image_subset_iff.mpr subset_rfl
    have hay : f a ∈ y.ring := hw ⟨a,ha,rfl⟩
    change ring.mkMod n y (t y) = 0 ↔ _
    have ee : ring.mkMod n y (t y) = ring.mkMod n y ⟨f a,hay⟩ :=
      (RZ.mkMod_eq_iff _ n hn' y _ _).mpr (e ⟨y,hw⟩)
    rw [ee, ring.mkMod_eq_zero, ← hy, ValuationSubring.mem_comap, map_div₀, map_natCast]
    exact RZ.natCast_dvd_iff y.ring n hn' _
  obtain ⟨y,hy,hy'⟩ := exists_horizon f V hn d
  exact (eqz x rfl).mpr ((eqz y hy).mp (hz y hy'))

open Spectral

theorem support_patchClosed {U : Set (RZ D)} (hU : IsOpen U) (hU' : IsPatchClosed U)
    (s : Raw n) (hs : ∀ x ∈ U, (modSh n).RegAt x s) :
    IsPatchClosed {x ∈ U | s x ≠ 0} := by
  have h : IsOpen {x ∈ U | s x = 0} :=
    isOpen_iff_mem_nhds.mpr fun x hx ↦ inter_mem (hU.mem_nhds hx.1)
      ((hs x hx.1).eventuallyEq ((modSh n).regAt_zero x) hx.2)
  convert hU'.inter (isPatchClosed_of_isClosed h.isClosed_compl) using 1
  ext
  simp only [mem_ofPred, mem_inter_iff, mem_compl_iff, ne_eq]
  tauto

variable {p : ℕ} [hp : Fact p.Prime]

theorem detect_overlap (H : RZ.Elementary) (r : ℕ)
    (s : Raw (p ^ r))
    (hs : ∀ x ∈ left.disc ∩ right.disc, (modSh (p ^ r)).RegAt x s)
    (hz : ∀ σ : Probe p, s σ.point = 0)
    (x : RZ D) (hx : x ∈ left.disc ∩ right.disc) : s x = 0 := by
  classical
  let U := left.disc ∩ right.disc
  have ho : IsOpen U := left.isOpen_disc.inter right.isOpen_disc
  have hc : IsPatchClosed U :=
    (RZ.isPatchClosed_basic _).inter (RZ.isPatchClosed_basic _)
  let t : Raw (p ^ r) := fun y ↦ if y ∈ U then s y else 0
  rw [show s x = t x from (ite_eq_left hx).symm]
  refine global_zero H (pow_ne_zero _ hp.1.ne_zero) left t (fun y ↦ ?_)
    (fun _ hy ↦ ite_eq_right (fun h ↦ hy.outside h.2)) x
  by_cases hy : y ∈ U
  · exact (hs y hy).congr (eventually_of_mem (ho.mem_nhds hy)
      (fun _ ha ↦ (ite_eq_left ha).symm))
  have h : y ∉ closure {z ∈ U | s z ≠ 0} := by
    rw [(support_patchClosed ho hc s hs).mem_closure_iff]
    rintro ⟨z, ⟨hzU,hzne⟩, hzy⟩
    have hpz : (p : D) ∈ z.ring.nonunits := by
      suffices (p : z.ring) ∈ IsLocalRing.maximalIdeal z.ring by
        simpa using ValuationSubring.coe_mem_nonunits_iff.mpr this
      intro hu
      obtain ⟨a,ha⟩ := ring.mkMod_surjective _ z (s z)
      apply hzne
      rw [← ha, ring.mkMod_eq_zero]
      change ((p ^ r : ℕ) : z.ring) ∣ a
      rw [Nat.cast_pow]
      exact (hu.pow _).dvd
    have hprobe : ∃ σ : Probe p, σ.point = z := by
      rcases not_and_or.mp hy with h|h
      · exact left.probe_of_specializes hzU.1 h hzy hpz
      · exact right.probe_of_specializes hzU.2 h hzy hpz
    obtain ⟨σ,rfl⟩ := hprobe
    exact hzne (hz σ)
  apply ((modSh _).regAt_zero y).congr
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with z hz'
  by_cases hzU : z ∈ U
  · rw [show t z = s z from ite_eq_left hzU]
    exact (not_ne_iff.mp fun hn ↦ hz' (subset_closure ⟨hzU,hn⟩)).symm
  · exact (ite_eq_right hzU).symm

theorem glue_zero (H : RZ.Elementary) (hn : n ≠ 0) (d e : Side)
    (hc : ∀ x, x ∈ d.disc ∨ x ∈ e.disc)
    (s t : Raw n) (hs : ∀ x ∈ d.disc, (modSh n).RegAt x s)
    (ht : ∀ x ∈ e.disc, (modSh n).RegAt x t)
    (h : ∀ x ∈ d.disc ∩ e.disc, s x = rat n e.coord x * t x) :
    ∀ x ∈ d.disc, s x = 0 := by
  classical
  let u : Raw n := fun x ↦ if x ∈ d.disc then s x else rat n e.coord x * t x
  have hus (x) (hx : x ∈ d.disc) : s x = u x := (ite_eq_left hx).symm
  have hut (x) (hx : x ∈ e.disc) : rat n e.coord x * t x = u x := by
    by_cases hd : x ∈ d.disc
    · rw [← hus x hd, h x ⟨hd,hx⟩]
    · exact (ite_eq_right hd).symm
  intro x hx
  rw [hus x hx]
  refine global_zero H hn e u (fun y ↦ ?_) (fun y hy ↦ ?_) x
  · rcases hc y with hy|hy
    · exact (hs y hy).congr (eventually_of_mem (d.isOpen_disc.mem_nhds hy) hus)
    · exact ((rat_regAt n (e.mem_disc.mp hy)).mul (ht y hy)).congr
        (eventually_of_mem (e.isOpen_disc.mem_nhds hy) hut)
  · rw [← hut y hy.disc, hy.zero, zero_mul]

/-- Negative jumps theorem for functions on RZ discs. -/
theorem negative (H : RZ.Elementary) (r : ℕ) (s t : Raw (p ^ r))
    (hs : ∀ x ∈ left.disc, (modSh (p ^ r)).RegAt x s)
    (ht : ∀ x ∈ right.disc, (modSh (p ^ r)).RegAt x t)
    (h : ∀ σ : Probe p,
      rat (p ^ r) left.coord σ.point * s σ.point = t σ.point) :
    (∀ x ∈ left.disc, s x = 0) ∧ (∀ x ∈ right.disc, t x = 0) := by
  have hh (x) (hx : x ∈ left.disc ∩ right.disc) :
      t x = rat (p ^ r) left.coord x * s x :=
    (sub_eq_zero.mp (detect_overlap H r (rat _ left.coord * s - t)
      (fun y hy ↦ ((rat_regAt _ (left.mem_disc.mp hy.1)).mul (hs y hy.1)).sub (ht y hy.2))
      (fun σ ↦ sub_eq_zero.mpr (h σ)) x hx)).symm
  have hn := pow_ne_zero r hp.1.ne_zero
  refine ⟨glue_zero H hn _ _ cover _ _ hs ht (fun x hx ↦ ?_),
    glue_zero H hn _ _ (fun x ↦ (cover x).symm) _ _ ht hs (fun x hx ↦ hh x ⟨hx.2,hx.1⟩)⟩
  rw [hh x hx, ← mul_assoc, rat_apply _ (left.mem_disc.mp hx.1),
    rat_apply _ (right.mem_disc.mp hx.2), ← map_mul]
  convert (one_mul _).symm using 2
  refine Eq.trans (congrArg (ring.mkMod _ x) ?_) (map_one _)
  exact Subtype.ext (inv_mul_cancel₀ Xd_ne)

end OAI.NumberTheory.Transcendence.Deep.PX.Detection
