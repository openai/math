module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.ScalarExtension
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Hyperplane

import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Transfer of Chern classes

Suppose we have a scalar comparison on smooth projectives, with target
an ordinary Weil cohomology (or just satisfying BundleFormula and point normalization).

* Matching generators on the line forces matching first Chern classes.
* This works also with first Chern classes on the source *defined* by a
  generator (`c1Of`).
* For two generators in ratio a, cycle classes are compared by the
  corresponding powers of a: see `Coh.Ext.cycle_of`. Thus given
  comparison with even one cohomology, all our cohomologies acquire
  unambiguous cycle vectors (sections with Tate twist).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v

variable {k R S : Type}

namespace Ext

section

variable [CommRing k] [CommRing R] [CommRing S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S}
variable {σ : R →+* S}
variable {good good' : SchFT k → Prop}

def restrict (e : H.Ext K σ good) (le : good' ≤ good) : H.Ext K σ good' where
  map hx := e.map (le _ hx)
  one hx := e.one (le _ hx)
  pull hx hy := e.pull (le _ hx) (le _ hy)
  cup hx := e.cup (le _ hx)
  isBC hx := e.isBC (le _ hx)

@[simp] lemma restrict_map (e : H.Ext K σ good) (le : good' ≤ good)
    {X} (hx : good' X) (i) :
    (e.restrict le).map hx i = e.map (le _ hx) i := rfl

variable (e : H.Ext K σ SP)

lemma witness (a : H.g (line k) 2) {X} (hx : SP X)
    {L : X.X.Line} {x} (h : H.ChernWitness a X L x) :
    K.ChernWitness (e.map (sp_line k) 2 a) X L (e.map hx 2 x) := by
  obtain ⟨n,hn,f,g,i,y,fg,hi,rfl,rfl⟩ := h
  refine ⟨n,hn,f,g,i,e.map (sp_P k _) 2 y,fg,hi, ?_, ?_⟩
  · rw [e.pull (sp_line k) (sp_P k _)]
  · rw [map_sub, e.pull hx (sp_P k _), e.pull hx (sp_P k _)]

lemma withC1_of_gen {c : H.C1} {d : K.C1}
    (h : H.C1Law c SP) (g : K.BundleFormula d SP) (b : K.Base)
    (ha : e.map (sp_line k) 2 (H.gen c) = K.gen d) :
    e.WithC1 c d := by
  intro X hx L
  apply g.toC1Law.eq_of_witness le_rfl g b hx
  rw [← ha]
  apply e.witness
  obtain ⟨n,hn,f,i,hi⟩ := line_difference hx.sqp.2 L
  obtain ⟨j,hj⟩ := exists_line k hn
  refine ⟨n,hn,f,i,j,c _ (O1 k _),hi,hj, ?_, ?_⟩
  · rw [h.pull (sp_line k) (sp_P k _), h.iso (sp_line k) hj]; rfl
  · rw [h.pull hx (sp_P k _), h.pull hx (sp_P k _), ← h.iso hx hi, h.mul hx, add_sub_cancel_left]

end

variable [CommRing k] [Field R] [Field S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S}
variable {σ : R →+* S}
variable {d : K.C1}
variable (e : H.Ext K σ SP)

lemma withC1_c1Of (g : K.BundleFormula d SP) (b : K.Base)
    {h : H.g (line k) 2}
    (ha : e.map (sp_line k) 2 h = K.gen d) :
    e.WithC1 (H.c1Of h) d := by
  intro X hx L
  apply g.toC1Law.eq_of_witness le_rfl g b hx
  rw [← ha]
  apply e.witness
  refine witness_c1Of h hx.sqp.2 ?_ _
  intro n hn i hi
  exact (((e.isBC (sp_P k _) 2).map_bijective_iff
    (e.isBC (sp_line k) 2) (fun x => (e.pull (sp_line k) (sp_P k _) i 2 x).symm)).mp
      (g.restriction b hn i hi)).2

include e in
lemma exists_ne_zero (g : K.BundleFormula d SP) (b : K.Base) :
    ∃ h : H.g (line k) 2, h ≠ 0 := by
  by_contra! z
  have (y : K.g (line k) 2) : y = 0 := by
    induction y using (e.isBC (sp_line k) 2).induction with
    | add x y hx hy => rw [hx, hy, add_zero]
    | smul a x => rw [z x, map_zero, smul_zero]
  exact one_ne_zero ((g.gen_basis b).1 ((this _).trans (this _).symm))

lemma exists_ratio (g : K.BundleFormula d SP) (b : K.Base)
    {h : H.g (line k) 2} (hh : h ≠ 0) :
    ∃ a : S, a ≠ 0 ∧ e.map (sp_line k) 2 h = a • K.gen d := by
  obtain ⟨a,ha⟩ := (g.gen_basis b).2 (e.map (sp_line k) 2 h)
  exact ⟨a, fun h0 => hh ((e.isBC (sp_line k) 2).field_injective
    (by rw [map_zero, ← ha, h0]; exact zero_smul ..)), ha.symm⟩

lemma normalized [IsAlgClosed S]
    {h : H.g (line k) 2} {a : S} (na : a ≠ 0)
    (ha : e.map (sp_line k) 2 h = a • K.gen d) :
    ∃ s : Sˣ, (s : S)^2 = a⁻¹ ∧ (e.rescale s).map (sp_line k) 2 h = K.gen d := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (k := S) a⁻¹ (n := 2) (by decide)
  have ns : s ≠ 0 := fun h0 => (inv_ne_zero na) (by rw [← hs, h0]; simp)
  refine ⟨Units.mk0 s ns, hs, ?_⟩
  rw [rescale_map, LinearMap.smul_apply, ha, zpow_ofNat, Units.val_pow_eq_pow_val,
    Units.val_mk0, hs, inv_smul_smul₀ na]

end Ext

namespace Ext

variable [Field k] [Field R] [Field S] [IsAlgClosed S]
variable {H : Coh.{u} k R} {K : Coh.{v} k S}
variable {σ : R →+* S}
variable {c : H.C1} {d : K.C1}
variable (e : H.Ext K σ SP)

lemma exists_normalized (h : H.BundleFormula c SP) (b : H.Base) (g : K.BundleFormula d SP) (b' : K.Base) :
    ∃ s : Sˣ, (e.rescale s).WithC1 c d := by
  have z : H.gen c ≠ 0 := fun h0 => one_ne_zero
    ((h.gen_basis b).1 (show (1:R) • H.gen c = 0 • H.gen c by simp [h0]))
  obtain ⟨a,na,ha⟩ := e.exists_ratio g b' z
  obtain ⟨s,_,hs⟩ := e.normalized na ha
  exact ⟨s, (e.rescale s).withC1_of_gen h.toC1Law g b' hs⟩

include e

lemma gen_c1Of (g : K.BundleFormula d SP) (b : K.Base)
    {h : H.g (line k) 2} (hh : h ≠ 0) :
    H.gen (H.c1Of h) = h := by
  obtain ⟨a,na,ha⟩ := e.exists_ratio g b hh
  obtain ⟨s,_,hs⟩ := e.normalized na ha
  have hw : (e.rescale s).WithC1 (H.c1Of h) d := (e.rescale s).withC1_c1Of g b hs
  apply ((e.rescale s).isBC (sp_line k) 2).field_injective
  exact (hw (sp_line k) _).trans hs.symm

lemma strong_c1Of [IsAlgClosed k] [CharZero R] [CharZero S] [ScalarThm.{u,v}]
    {t : K.Trace} (g : K.Strong d t)
    {h : H.g (line k) 2} (hh : h ≠ 0) :
    H.Strong (H.c1Of h) (H.canonicalTrace (H.c1Of h)) := by
  obtain ⟨a,na,ha⟩ := e.exists_ratio g.toBundleFormula g.toTheory.base hh
  obtain ⟨s,_,hs⟩ := e.normalized na ha
  exact WithC1.strong_of ((e.rescale s).withC1_c1Of g.toBundleFormula g.toTheory.base hs) g

lemma ch_of [CompareChern.{u,v}]
    (g : K.BundleFormula d SP) (b : K.Base)
    {h : H.g (line k) 2} {a : S} (na : a ≠ 0)
    (ha : e.map (sp_line k) 2 h = a • K.gen d)
    {X} (hx : SP X) (r : ℕ) (x : K0 X.X) :
    e.map hx _ (H.ch (H.c1Of h) X r x) = a^r • K.ch d X r x := by
  obtain ⟨s,se,hs⟩ := e.normalized na ha
  have hw : (e.rescale s).WithC1 (H.c1Of h) d := (e.rescale s).withC1_c1Of g b hs
  rw [← WithC1.ch hw ((pbf_iff hw).mpr g) hx, rescale_map, LinearMap.smul_apply,
    zpow_mul, zpow_natCast, zpow_ofNat, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    se, inv_pow, smul_inv_smul₀ (pow_ne_zero r na)]

lemma cycle_of [CompareChern.{u,v}]
    (g : K.BundleFormula d SP) (b : K.Base)
    {h : H.g (line k) 2} {a : S} (na : a ≠ 0)
    (ha : e.map (sp_line k) 2 h = a • K.gen d)
    {X} (hx : SP X) (r : ℕ) (Z : X.Cycles r) :
    e.map hx _ (H.cycle (H.c1Of h) X r Z) = a^r • K.cycle d X r Z :=
  e.ch_of g b na ha hx r _

/-- Independence of the Tate-valued vector from the generator used in `c1Of`,
under comparison with even a single (ordinary) cohomology. -/
lemma cycle_smul [CompareChern.{u,v}]
    (g : K.BundleFormula d SP) (b : K.Base)
    {h : H.g (line k) 2} (hh : h ≠ 0)
    {a : R} (na : a ≠ 0) {X} (hx : SP X) (r : ℕ) (Z : X.Cycles r) :
    H.cycle (H.c1Of (a • h)) X r Z = a^r • H.cycle (H.c1Of h) X r Z := by
  obtain ⟨s,ns,hs⟩ := e.exists_ratio g b hh
  have hs' : e.map (sp_line k) 2 (a • h) = (σ a * s) • K.gen d := by
    rw [map_smulₛₗ, hs, mul_smul]
  apply (e.isBC hx _).field_injective
  rw [e.cycle_of g b (mul_ne_zero ((map_ne_zero σ).mpr na) ns) hs' hx,
      map_smulₛₗ, e.cycle_of g b ns hs hx, map_pow, mul_pow, mul_smul]

end Ext
end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
