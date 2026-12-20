module

public import OAI.NumberTheory.ShaAV.Inf.Arc
public import OAI.NumberTheory.ShaAV.MX.Path.Curry
public import OAI.NumberTheory.ShaAV.MX.Bridge.Newton

set_option backward.isDefEq.respectTransparency false

/-!
# Rings for recording along paths

Here we adjoin the packet variables as formal variables on top of
the records in a single probe variable. We give a common interface
for the recording rings at order zero, for the full probe series,
and with packet variables.

In all cases an entry with absolute value (after residue)
at least one at **one** node must be a unit (the nodes are close).
-/

@[expose] public section
noncomputable section

namespace SAV.MX.Bridge

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets OAI.NumberTheory.ShaFiniteness.Jets.Record OAI.NumberTheory.RankCircuits EC

variable {I R σ : Type*} [CommRing R] [Algebra ℂ R] [Aug R]
variable {p : Nat.Primes}

structure Plate (K : Amb) (e : ℂ ≃+* Cp p) (P : Subring (I → R)) : Prop where
  const : ∀ {x}, x ∈ slice K e → (fun _ => algebraMap ℂ R x) ∈ P
  unit : ∀ (x : P) (i), 1 ≤ (World.fin e).v (Aug.res (x.val i)) → IsUnit x

structure Centers (K : Amb) (e : ℂ ≃+* Cp p) (z : I → ℂ) : Prop where
  mem : ∀ i, z i ∈ slice K e
  close : ∀ i j, (World.fin e).v (z i - z j) < 1

structure Nodes (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → Polynomial ℂ) : Prop where
  mem : ∀ i, Y i ∈ polys (slice K e)
  close : ∀ i j, (World.fin e).v (tip Y i - tip Y j) < 1

variable {K : Amb} {e : ℂ ≃+* Cp p} {P : Subring (I → R)}
variable {z : I → ℂ} {Y : I → Polynomial ℂ}

local notation "v" => World.v (World.fin e)

lemma Plate.div (h : Plate K e P)
    {x y : I → R} (hx : x ∈ P) (hxy : (fun i => x i * y i) ∈ P)
    (i) (hu : 1 ≤ v (Aug.res (x i))) :
    y ∈ P := by
  obtain ⟨a, ha⟩ := isUnit_iff_exists_inv.mp (h.unit ⟨_, hx⟩ i hu)
  have : a.val * x = 1 := by
    rw [mul_comm]
    exact congrArg Subtype.val ha
  rw [← one_mul y, ← this, mul_assoc]
  exact mul_mem a.property hxy

lemma Plate.unit_each (h : Plate K e P) {x : I → R} (hx : x ∈ P)
    (i) (hu : 1 ≤ v (Aug.res (x i))) (j) :
    IsUnit (x j) :=
  (h.unit ⟨_, hx⟩ i hu).map ((Pi.evalRingHom _ j).comp P.subtype)

lemma Nodes.centers (h : Nodes K e Y) : Centers K e (tip Y) :=
  ⟨tip_mem h.mem, h.close⟩

lemma Centers.top (h : Centers K e z) : Centers ⊤ e z :=
  ⟨fun i => ⟨trivial, (h.mem i).2⟩, h.close⟩

lemma Centers.close_terms (h : Centers K e z) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i j) : v (x i - x j) < 1 := by
  obtain ⟨f, hf, he⟩ := hx
  rw [he, he]
  exact (eval_close (polys.mem.mpr fun n => (polys.cf hf n).2)
    (h.mem j).2 (h.mem i).2).trans_lt (h.close i j)

lemma Centers.transfer (h : Centers K e z) {x : I → ℂ} (hx : x ∈ terms K e z)
    (i) (hu : 1 ≤ v (x i)) (j) : v (x j) = 1 := by
  refine le_antisymm (terms_eval h.mem hx j).2 ?_
  have hc := h.close_terms hx i j
  have hle : v (x i) ≤ max (v (x i - x j)) (v (x j)) :=
    (congrArg (v) (sub_add_cancel (x i) (x j))).symm.le.trans (Mist.Ultra.na ..)
  exact (le_max_iff.mp (hu.trans hle)).resolve_left hc.not_ge

lemma Centers.plate [Finite I] (h : Centers K e z) : Plate K e (terms K e z) where
  const := terms_const
  unit x i hi := terms_unit h.mem x (h.transfer x.property i hi)

-- Use `MvPowerSeries Unit ℂ` spelling henceforth (has `Aug` instance).
abbrev psRing (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → Polynomial ℂ) :
    Subring (I → MvPowerSeries Unit ℂ) :=
  full K e Y

lemma Nodes.plate [Finite I] (h : Nodes K e Y) : Plate K e (psRing K e Y) where
  const := full_const
  unit x i hi := full_unit h.mem x (h.centers.transfer (full_cc x.property) i hi)

lemma Centers.descend [Finite I] (h : Centers K e z) {x : I → ℂ}
    (hx : x ∈ terms ⊤ e z) (hk : ∀ i, x i ∈ K) : x ∈ terms K e z := by
  classical
  letI := Fintype.ofFinite I
  obtain ⟨f, hf, he⟩ := hx
  let s := Finset.univ.image z
  have hs (a) (ha : a ∈ s) : a ∈ slice K e := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact h.mem i
  obtain ⟨g, hg, hg'⟩ := interpolate hs (polys.mem.mpr fun n => (polys.cf hf n).2)
    (fun a ha => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      rw [← he]
      exact hk i)
  exact ⟨g, hg, fun i => (he i).trans (hg' _ (by simp [s])).symm⟩

section packet

open MvPowerSeries

local notation "M" => MvPowerSeries Unit ℂ
local notation "M'" => MvPowerSeries (Unit ⊕ σ) ℂ

def packHom (σ : Type*) (Q : Subring (I → M)) :
    MvPowerSeries σ Q →+* (I → MvPowerSeries (Unit ⊕ σ) ℂ) :=
  RingHom.pi (fun i => (curry Unit σ ℂ).symm.toRingEquiv.toRingHom.comp
    (map ((Pi.evalRingHom _ i).comp Q.subtype)))

def packRing (σ : Type*) (K : Amb) (e : ℂ ≃+* Cp p) (Y : I → Polynomial ℂ) :
    Subring (I → MvPowerSeries (Unit ⊕ σ) ℂ) :=
  (packHom σ (psRing K e Y)).range

lemma coeff_packHom (Q : Subring (I → M)) (f : MvPowerSeries σ Q) (d i) :
    coeff d (curry Unit σ ℂ (packHom σ Q f i)) = (coeff d f).val i := by
  change coeff d (curry Unit σ ℂ ((curry Unit σ ℂ).symm (map _ f))) = _
  rw [AlgEquiv.apply_symm_apply, coeff_map]
  rfl

lemma mem_packRing {x : I → M'} : x ∈ packRing σ K e Y ↔
    ∀ d, (fun i => coeff d (curry Unit σ ℂ (x i))) ∈ psRing K e Y := by
  constructor
  · rintro ⟨f, rfl⟩ d
    simp only [coeff_packHom]
    exact (coeff d f).property
  · intro h
    refine ⟨fun d => ⟨_, h d⟩, ?_⟩
    funext i
    apply (curry Unit σ ℂ).injective
    ext d : 1
    rw [coeff_packHom]
    rfl

lemma pack_inl {x : I → M} (hx : x ∈ psRing K e Y) :
    (fun i => rename Sum.inl (x i)) ∈ packRing σ K e Y := by
  classical
  apply mem_packRing.mpr
  intro d
  simp only [curry_rename_inl, coeff_C]
  split
  · exact hx
  · exact zero_mem _

lemma pack_inr [Finite σ] {x : MvPowerSeries σ ℂ}
    (hx : ∀ d, coeff d x ∈ slice K e) :
    (fun _ => rename Sum.inr x) ∈ packRing σ K e Y := by
  apply mem_packRing.mpr
  intro d
  rw [curry_rename_inr, coeff_map]
  exact full_const (hx d)

lemma Nodes.pack_plate [Finite I] (h : Nodes K e Y) :
    Plate K e (packRing σ K e Y) where
  const {x} hx := by
    simpa only [AlgHom.commutes] using pack_inl (σ := σ) (h.plate.const hx)
  unit := by
    rintro ⟨_, f, rfl⟩ i hi
    suffices hu : IsUnit f from hu.map (packHom σ (psRing K e Y)).rangeRestrict
    rw [isUnit_iff_constantCoeff]
    apply h.plate.unit _ i
    have h0 := coeff_coeff_curry 0 0 (packHom σ _ f i)
    rw [coeff_packHom, Finsupp.sumElim_zero_zero] at h0
    simp only [coeff_zero_eq_constantCoeff_apply] at h0
    rw [Aug.res_series, h0]
    exact hi

end packet

end SAV.MX.Bridge
