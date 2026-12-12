module

public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel

/-!
# Rings for local calculations

Ring maps are `algebraMap` (usual tower compatibility instances).
Use `open OAI.NumberTheory.Transcendence.Arith.Local` for scopes.

* `UR q`: maximal unramified valuation ring (strictly henselian DVR).
* `UrFrac q`: its field, fixed by inertia.
* `Qpbar q`: fixed algebraic closure of local field.
* `OBar q`: valuation ring.
* `kBar q`: residue field of OBar; also residue field of UR.
* `gMap R g`: action of `g : GQp q`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith Arith.Local IsLocalRing

variable (q : Nat.Primes)

abbrev UrFrac : Type := unram q

abbrev UR : Type := integers (UrFrac q)

lemma maximalIdeal_UR :
    maximalIdeal (UR q) = Ideal.span {(q.val : UR q)} :=
  (unramNorm_unram q).maximalIdeal_eq

lemma irreducible_UR : Irreducible (q.val : UR q) :=
  (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr (maximalIdeal_UR _)

section

variable {q} (R : Type*) [CommRing R] [MulSemiringAction (GQp q) R]

abbrev gAct (g : GQp q) : R ≃+* R := MulSemiringAction.toRingEquiv _ _ g

def gMap (g : GQp q) : R →+* R := (gAct R g).toRingHom

lemma gMap_apply (g : GQp q) (x : R) : gMap R g x = g • x := rfl

@[simp] lemma gMap_one : gMap R (1 : GQp q) = RingHom.id R :=
  RingHom.ext fun _ => one_smul _ _

lemma gMap_mul (g h : GQp q) : gMap R (g * h) = (gMap R g).comp (gMap R h) :=
  RingHom.ext fun _ => mul_smul _ _ _

lemma gMap_bijective (g : GQp q) : Function.Bijective (gMap R g) :=
  (gAct R g).bijective

end

lemma gMap_Qpbar (g : GQp q) :
    gMap (Qpbar q) g = g.toRingHom := rfl

def urResidueIso : ResidueField (UR q) ≃+* kBar q :=
  RingEquiv.ofBijective (algebraMap (res (unram q)) (kBar q))
    ⟨(algebraMap (res (unram q)) (kBar q)).injective, surjective_res_unram q⟩

lemma urResidueIso_residue (x : UR q) :
    urResidueIso q (residue _ x) = algebraMap (UR q) (kBar q) x := rfl

lemma surjective_UR_kBar :
    Function.Surjective (algebraMap (UR q) (kBar q)) := by
  intro x
  obtain ⟨x, rfl⟩ := (urResidueIso q).surjective x
  obtain ⟨x, rfl⟩ := residue_surjective x
  exact ⟨x, (urResidueIso_residue q x).symm⟩

instance : IsLocalHom (algebraMap (UR q) (kBar q)) :=
  .of_surjective _ (surjective_UR_kBar q)

instance : Algebra.IsIntegral (UR q) (OBar q) :=
  ⟨fun x => (Algebra.IsIntegral.isIntegral (R := integers ℚ_[q]) x).tower_top⟩

/-! ## Action compatibility -/

class GMapCompatible (R S : Type*) [CommRing R] [CommRing S]
    [MulSemiringAction (GQp q) R] [MulSemiringAction (GQp q) S] [Algebra R S] : Prop where
  algebraMap_smul : ∀ (g : GQp q) (x : R), algebraMap R S (g • x) = g • algebraMap R S x

lemma algebraMap_gMap {q : Nat.Primes} (R S : Type*) [CommRing R] [CommRing S]
    [MulSemiringAction (GQp q) R] [MulSemiringAction (GQp q) S] [Algebra R S]
    [GMapCompatible q R S] (g : GQp q) :
    (algebraMap R S).comp (gMap R g) = (gMap S g).comp (algebraMap R S) :=
  RingHom.ext fun _ => GMapCompatible.algebraMap_smul _ _

instance : GMapCompatible q (UR q) (UrFrac q) := ⟨fun _ _ => rfl⟩

instance : GMapCompatible q (OBar q) (Qpbar q) := ⟨fun _ _ => rfl⟩

instance : GMapCompatible q (UrFrac q) (Qpbar q) := ⟨fun _ _ => rfl⟩

instance : GMapCompatible q (UR q) (OBar q) := ⟨fun _ _ => rfl⟩

instance : GMapCompatible q (UR q) (Qpbar q) := ⟨fun _ _ => rfl⟩

instance : GMapCompatible q (OBar q) (kBar q) := ⟨ResidueField.residue_smul _⟩

instance : GMapCompatible q (UR q) (kBar q) :=
  ⟨fun g x => ResidueField.residue_smul _ g (algebraMap (UR q) (OBar q) x)⟩

variable {q}

lemma gMap_inertia_UrFrac {g : GQp q} (h : g ∈ inertia q) :
    gMap (UrFrac q) g = RingHom.id _ :=
  RingHom.ext (smul_unram_of_mem_inertia h)

lemma gMap_inertia_UR {g : GQp q} (h : g ∈ inertia q) :
    gMap (UR q) g = RingHom.id _ :=
  RingHom.ext (smul_unram_int_of_mem_inertia h)

lemma gMap_inertia_kBar {g : GQp q} (h : g ∈ inertia q) :
    gMap (kBar q) g = RingHom.id _ :=
  RingHom.ext (mem_inertia.mp h)

lemma gMap_frob_kBar {g : GQp q} (h : IsGeoFrob g⁻¹ q) :
    gMap (kBar q) g = frobenius (kBar q) q :=
  RingHom.ext fun x => inv_inv g ▸ h.inv_res x

lemma inertia_iff_fixes_UrFrac {g : GQp q} :
    g ∈ inertia q ↔ ∀ x : UrFrac q,
      g (algebraMap _ _ x) = algebraMap _ _ x := by
  rw [← fixingSubgroup_unram, IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h x => h x.val x.prop, fun h x hx => h ⟨x,hx⟩⟩

open Polynomial

/-- Equalizers of local automorphisms remain henselian. -/
lemma henselian_of_fixed {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [HenselianLocalRing S]
    (i : R →+* S) [IsLocalHom i] (hi : Function.Injective i)
    (h : ∀ x : S, (∀ g : S ≃+* S, g.toRingHom.comp i = i → g x = x) → x ∈ i.range) :
    HenselianLocalRing R where
  is_henselian f hf a ha hu := by
    let p := f.map i
    have hu' : IsUnit (p.derivative.eval (i a)) := by
      rw [derivative_map, eval_map_apply]
      exact hu.map i
    obtain ⟨x,hx,hxa⟩ := HenselianLocalRing.is_henselian p (hf.map _) (i a)
      (by rw [eval_map_apply]; exact fun he => ha (IsUnit.of_map i _ he)) hu'
    rw [← residue_eq_zero_iff, map_sub, sub_eq_zero] at hxa
    have hud : IsUnit (p.derivative.eval x) := by
      apply IsUnit.of_map (residue _) _
      rw [← eval_map_apply, hxa, eval_map_apply]
      exact hu'.map _
    have hfix (g : S ≃+* S) (hg : g.toRingHom.comp i = i) : g x = x := by
      have hp : p.map g.toRingHom = p := by rw [map_map, hg]
      apply Eq.symm
      refine eq_of_simple hx ?_ ?_ hud
      · change p.eval (g.toRingHom x) = 0
        rw [← hp, eval_map_apply, hx, map_zero]
      · have : IsLocalHom g.toRingHom := .of_surjective _ g.surjective
        change residue S x = residue S (g.toRingHom x)
        rw [← ResidueField.map_residue, hxa, ResidueField.map_residue, ← RingHom.comp_apply g.toRingHom i, hg]
    obtain ⟨y, rfl⟩ := h x hfix
    refine ⟨y, hi ?_, ?_⟩
    · rw [map_zero, ← eval_map_apply]; exact hx
    · rw [← residue_eq_zero_iff, map_sub, sub_eq_zero]
      apply (ResidueField.map i).injective
      simpa only [ResidueField.map_residue] using hxa

open IntermediateField

lemma henselian_integers (L : IntermediateField ℚ_[q] (Qpbar q)) :
    HenselianLocalRing (integers L) := by
  refine henselian_of_fixed (algebraMap _ (OBar q)) ?_ (fun x hx => ?_)
  · intro a b e
    exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : OBar q → _) e))
  · have : (x : Qpbar q) ∈ L := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup L, mem_fixedField_iff]
      intro g hg
      have he := hx (gAct _ g) (RingHom.ext fun a => Subtype.ext
        ((IntermediateField.mem_fixingSubgroup_iff ..).mp hg _ a.val.prop))
      exact congrArg (Subtype.val : OBar q → _) he
    exact ⟨⟨⟨x.val,this⟩,x.prop⟩,rfl⟩

instance (q : Nat.Primes) : StrictHenselian (UR q) where
  toHenselianLocalRing := henselian_integers _
  sepClosed := inferInstance

instance (q : Nat.Primes) : StrictHenselian (OBar q) where
  sepClosed := inferInstance

variable (q)

/-- Passing to the generic point is restriction to D(q). -/
lemma away_integers (K : Type*) [NormedField K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[q] K] :
    IsLocalization.Away (q.val : integers K) K := by
  refine IsLocalization.Away.mk _ ?_ (fun x => ?_) ?_
  · exact isUnit_iff_ne_zero.mpr fun e => p_int_ne_zero q K (Subtype.ext e)
  · by_cases hx : x = 0
    · exact ⟨0,0,by rw [hx, zero_mul, map_zero]⟩
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (inv_pos.mpr (norm_pos_iff.mpr hx))
      (norm_p_integers_lt_one q K)
    refine ⟨n, ⟨x * algebraMap (integers K) K q.val ^ n, ?_⟩, rfl⟩
    rw [mem_integers, norm_mul, norm_pow]
    exact le_trans (mul_le_mul_of_nonneg_left hn.le (norm_nonneg x))
      (mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx)).le
  · exact fun a b h => ⟨0, congrArg _ (Subtype.ext h)⟩

instance : IsLocalization.Away (q.val : UR q) (UrFrac q) := away_integers ..

instance : IsLocalization.Away (q.val : OBar q) (Qpbar q) := away_integers ..

end OAI.NumberTheory.Transcendence.Modularity.LLC
