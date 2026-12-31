module

public import OAI.NumberTheory.Langlands.WeilAtlas.Pin.Reciprocity
public import OAI.NumberTheory.Langlands.CFT.LocalAPI
public import OAI.NumberTheory.Langlands.RingHom.Continuous
public import OAI.NumberTheory.Langlands.SecondCountable
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
public import OAI.NumberTheory.Langlands.CFT.Hilbert90
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
public import OAI.NumberTheory.Langlands.ClosureHom.ClosureContinuous
public import OAI.NumberTheory.Langlands.DegreeMap
public import Mathlib.Topology.Algebra.Group.Units

import OAI.NumberTheory.Langlands.RingHom.ExplicitNorm
import OAI.NumberTheory.Langlands.LocalFieldTime
import OAI.NumberTheory.Langlands.LocalNorm
import OAI.NumberTheory.Langlands.ResidueGalSurjective
import OAI.NumberTheory.Langlands.CFT.Local.Frob
import OAI.NumberTheory.Langlands.InertiaIndex
import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import OAI.NumberTheory.Langlands.LocalFieldFinite
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Local Weil formation
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.LocalAssembly

open Analysis.Langlands Langlands

open Langlands.WeilAtlas Langlands.CFT

structure Obj where
  carrier : Type
  [nn : NontriviallyNormedField carrier]
  [localFld : LocalFld carrier]

instance : CoeSort Obj Type := ⟨Obj.carrier⟩
attribute [instance] Obj.nn Obj.localFld

theorem continuous_of_comp {K L M : Type}
    [NontriviallyNormedField K] [LocalFld K] [NontriviallyNormedField L] [LocalFld L]
    [NontriviallyNormedField M] [LocalFld M]
    (f : K →+* L) (g : L →+* M) (hf : Continuous f) (h : Continuous (g.comp f)) :
    Continuous g := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  let := normedAlgebraOfIsometry (g.comp f) ((g.comp f).isometry_of_continuous_local h)
  have := LocalFld.finiteDimensional K L
  let φ : L →ₐ[K] M := { g with commutes' := fun _ => rfl }
  exact (isometry_of_isAlgebraic φ).continuous

abbrev site : Site where
  Obj := Obj
  carrier := Obj.carrier
  good f := Continuous f
  id _ := continuous_id
  comp_iff g hf := ⟨continuous_of_comp _ g hf, fun h => h.comp hf⟩
  finite := RingHom.finite_of_continuous_local _
  open_extension K H op := by
    let L := IntermediateField.fixedField H
    have e : L.fixingSubgroup = H :=
      InfiniteGalois.fixingSubgroup_fixedField ⟨_, H.isClosed_of_isOpen op⟩
    have : FiniteDimensional K L := by rwa [← InfiniteGalois.isOpen_iff_finite, e]
    exact ⟨{ carrier := L }, .ofIntermediate L, continuous_algebraMap K L,
      (ClosureHom.ofIntermediate_range L).trans e⟩

abbrev LObj := site.Obj

abbrev pack (K : Type) [NontriviallyNormedField K] [LocalFld K] : LObj := { carrier := K }

variable {K L : LObj}

theorem cf (f : Arrow K L) : Continuous f.base := f.good

theorem proper_norm {f : K →+* L} (hf : Continuous f) :
    IsProperMap f.normUnits := by
  have e := f.isometry_of_continuous_local hf
  have c := Units.continuous_map (RingHom.continuous_algebraNorm e)
  apply isProperMap_of_comp_of_t2 c (show Continuous (localTime K) from (localTime K).continuous)
  rw [show ⇑(localTime K) ∘ _ = ⇑(localTime L) from ?_]
  · exact isProperMap_localTime L
  · ext x
    apply Multiplicative.toAdd.injective
    rw [Function.comp_apply, localTime_apply, localTime_apply, ← RingHom.modulus_algebraNorm e x]
    rfl

theorem norm_product {M : LObj} {f : K →+* L} {g : K →+* M} [Fintype (Exts f g)]
    (cf : Continuous f) (cg : Continuous g) (hg : g.IsGalois) (e : Exts f g) (x) :
    Units.map g.toMonoidHom (f.normUnits x) =
      ∏ e : Exts f g, Units.map e.val.toMonoidHom x := by
  apply RingHom.normUnits_emb g (f.finite_of_continuous_local cf) (fun a : Exts f g => a.val)
    Subtype.val_injective (fun a => a.prop)
  exact (Nat.card_eq_fintype_card (α := Exts f g)).symm.trans
    (hg.card_emb f e.1 e.prop (g.finite_of_continuous_local cg))

variable [LocalFormation]

abbrev P : Formation site where
  A K := Kˣ
  sc _ := Units.isEmbedding_val₀.secondCountableTopology
  map f := Units.map f.toMonoidHom
  id _ := by ext; rfl
  comp _ _ := by ext; rfl
  emb h := IsClosedEmbedding.units_map (RingHom.isometry_of_continuous_local _ h).isClosedEmbedding
  norm f := f.normUnits
  norm_proper := proper_norm
  norm_product := norm_product
  ρ f := unitAct f.base
  act _ _ x := Units.ext (coe_unitAct _ _ x)
  descent f a := (unit_invariants f.gal f.fin a).mpr
  van f := hilbert90 f.fin
  inv f := localInv f.base
  isInv f := LocalFormation.laws.isInvariant f.gal f.good
  inv_res f g _ _ sq _ hi hj x := LocalFormation.laws.res f.gal f.good g.gal g.good hi hj sq x

variable {B : LObj} {T : Atlas P B} {a : Arrow B K}
  {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D)

theorem normalized [IsUltrametricDist K] [IsUltrametricDist L]
    (f : GArrow K L) (x : D)
    (gen : Generates (p.proj f x))
    (frob : ∀ y, ‖y‖ ≤ 1 → ‖p.proj f x y - y ^ resCard K‖ < 1)
    (unr : ∀ g : f.base.Gal, (∀ y, ‖y‖ ≤ 1 → ‖g y - y‖ < 1) → g = 1) :
    ((ordHom K (p.cl x)).toAdd : ZMod f.base.degree) = 1 := by
  have := f.fin.gal
  let := Fintype.ofFinite f.base.Gal
  obtain ⟨χ, hχ⟩ := exists_char gen
  obtain ⟨R, hR, -, ht⟩ := (p.strict_res f.toArrow).relative (g := f)
  have h := R.symbol_trace x gen χ hχ
  rw [hR] at h
  have hh : brSymbol f.base χ (p.cl x) = localFund f.base := by
    rw [brSymbol_apply]
    exact Eq.trans (by congr 1; exact (ht x).symm) h
  have hi := congrArg (localInv f.base) hh
  rw [LocalFormation.laws.unram f.gal f.good _ frob _ (fun g hg => by rw [unr g hg, map_one]),
    localInv_fund f.gal f.good] at hi
  rw [← sub_eq_zero, ← Int.cast_one, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [← QZ.addOrderOf_frac _ f.pos.ne', addOrderOf_dvd_iff_zsmul_eq_zero,
    sub_zsmul, one_zsmul, ← sub_eq_add_neg, sub_eq_zero]
  rw [f.card] at hχ
  nth_rw 1 [← hχ]
  exact congrArg Multiplicative.toAdd hi

variable [IsUltrametricDist K]

section
open Langlands.AbsGal IsLocalRing

omit [LocalFormation]

theorem aFrob_pow (y : AlgClosure K) (hy : ‖y‖ ≤ 1) : ‖aFrob K y - y ^ resCard K‖ < 1 := by
  let x : integers (AlgClosure K) := ⟨y, hy⟩
  have : integers.gal K _ (aFrob K) x - x ^ resCard K ∈ maximalIdeal _ := by
    rw [← residue_eq_zero_iff, map_sub, map_pow, ← residueGal_residue, residueGal_eq_frob,
      degree_aFrob, ZHat.frob_one, finiteFrob_apply]
    exact sub_self _
  rw [integers.mem_maximalIdeal, AddSubgroupClass.coe_sub, integers.coe_gal] at this
  exact this

theorem norm_emb (f : Arrow K L) (y) : ‖f.emb f.fin y‖ = ‖y‖ := by
  have h := (f.isometry_bar f.good).norm_map_of_map_zero (map_zero _) (f.emb f.fin y)
  rw [← h, f.bar_emb,
    norm_algebraMap'']

theorem q_frob (f : GArrow K L) (y) (hy : ‖y‖ ≤ 1) :
    ‖f.q (aFrob K) y - y ^ resCard K‖ < 1 := by
  rw [← norm_emb f.toArrow, map_sub, map_pow, GArrow.q, f.emb_res]
  exact aFrob_pow _ (by rw [norm_emb]; exact hy)

private theorem unram (n : ℕ) [NeZero n] :
    ∃ L : LObj, ∃ f : GArrow K L, f.base.degree = n ∧
      (∀ g : f.base.Gal, (∀ y, ‖y‖ ≤ 1 → ‖g y - y‖ < 1) → g = 1) ∧
      ∃ s, Generates s ∧
        (∀ y, ‖y‖ ≤ 1 → ‖(s : f.base.Gal) y - y ^ resCard K‖ < 1) ∧
        (∀ σ, f.q σ = s → ZHat.toZMod n (AbsGal.degree K σ).toAdd = 1) := by
  let k := (ZHat.toZMod n).toAddMonoidHom.toMultiplicative.comp (degree K).toMonoidHom
  have onto : Function.Surjective k := (ZHat.toZMod_surjective n).comp (degree_surjective K)
  have kh : (k (aFrob K)).toAdd = 1 := by
    change ZHat.toZMod n (degree K (aFrob K)).toAdd = _
    rw [degree_aFrob]
    exact map_one _
  have op : IsOpen (k.ker : Set (AbsGal K)) := by
    exact (isOpen_discrete {(0 : ZMod n)}).preimage ((ZHat.continuous_toZMod n).comp
      (show Continuous (fun x => (degree K x).toAdd) from (degree K).continuous))
  obtain ⟨L, g, hg⟩ := Arrow.exists_arrow K k.ker op
  let f : GArrow K L :=
    ⟨g, (g.normal_range_iff g.fin).mp (hg.symm ▸ k.normal_ker)⟩
  have := (f.base.ultra_iff f.good).mp ‹IsUltrametricDist K›
  have hf : f.range = k.ker := hg
  have eq (σ τ) : f.q σ = f.q τ ↔ k σ = k τ := by
    rw [← div_eq_one, ← map_div, f.one_iff, hf, MonoidHom.mem_ker, map_div, div_eq_one]
  have deg : f.base.degree = n := by
    rw [← f.index_range f.fin, hf]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective k onto).toEquiv).trans
      (show Nat.card (ZMod n) = n by rw [Nat.card_eq_fintype_card, ZMod.card])
  refine ⟨L, f, deg, ?_, f.q (aFrob K), ?_, q_frob f, fun σ h =>
    (congrArg Multiplicative.toAdd ((eq _ _).mp h)).trans kh⟩
  · have he : ramIndex K L = 1 := (f.inertia_le_range f.good).mp (by
      rw [hf]
      intro σ hσ
      change degree K σ = 1 at hσ
      exact (congrArg _ hσ).trans (map_one (ZHat.toZMod n).toAddMonoidHom.toMultiplicative))
    intro g hg
    apply (Local.ramIndex_one_iff (cf f.toArrow) f.gal).mp he
    simpa only [Local.FrobPow, pow_zero, pow_one] using hg
  · intro x
    obtain ⟨σ, rfl⟩ := f.onto x
    refine ⟨(k σ).toAdd.val, ?_⟩
    rw [← map_pow, eq, map_pow]
    change (k σ).toAdd.val • (k (aFrob K)).toAdd = (k σ).toAdd
    rw [kh, nsmul_one, ZMod.natCast_zmod_val]

end

theorem degree_compat (x : D) :
    (AbsGal.degree K (p.gal x)).toAdd = ↑(ordHom K (p.cl x)).toAdd := by
  apply ZHat.ext
  intro n _
  obtain ⟨L, f, rfl, hu, s, hs, he, hd⟩ := unram (K := K) n
  have := (f.base.ultra_iff f.good).mp ‹IsUltrametricDist K›
  let k := ((ZHat.toZMod f.base.degree).toAddMonoidHom.toMultiplicative.comp
    (AbsGal.degree K).toMonoidHom).comp p.gal.toMonoidHom
  let j := ((Int.castRingHom (ZMod f.base.degree)).toAddMonoidHom.toMultiplicative.comp
    (ordHom K).toMonoidHom).comp p.cl.toMonoidHom
  have h (y) (hy : p.proj f y = s) : k y = j y := by
    apply Multiplicative.toAdd.injective
    exact (hd _ hy).trans (normalized p f y (hy.symm ▸ hs) (hy.symm ▸ he) hu).symm
  obtain ⟨y, hy⟩ := p.onto f s
  obtain ⟨m, hm⟩ := hs (p.proj f x)
  have hh := h (x / y ^ m * y) (by simp only [map_mul, map_div, map_pow, hy, hm, div_self', one_mul])
  rw [map_mul, map_mul, map_div, map_div, map_pow, map_pow, h y hy, mul_left_inj,
    div_left_inj] at hh
  rw [map_intCast]
  exact hh

end OAI.NumberTheory.Langlands.LocalAssembly
