module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Units
public import OAI.NumberTheory.Transcendence.Modularity.CM.Spec
public import OAI.NumberTheory.Transcendence.Arith.CFT.CompactRange
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Building the two-adic and complex avatars

We first extend a character with prescribed local behavior on
an open subgroup (taking advantage of finite global units). Then
we correct its residual character with a finite twist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Arith Arith.Local Filter

open Place NumberField IsLocalRing
open scoped Topology

variable (K : IntermediateField ℚ ℂ) [NumberField K] (p : Nat.Primes)

abbrev idelicUnits := Idele.level (∅ : Set (Place K))

namespace Imag

variable {K} (k : Imag K)
include k

lemma rank : Module.finrank ℚ K = 2 := (index_GK K).symm.trans k.index

lemma complex : IsTotallyComplex K := by
  rw [totallyComplex_iff_archConj]
  intro g
  simp [archConj,Subgroup.mul_mem_iff_of_index_two k.index,k.nonreal]

lemma mult (v : InfinitePlace K) : v.mult = 2 := by
  have := k.complex
  simp

lemma singleton : Subsingleton (InfinitePlace K) := by
  have h := InfinitePlace.sum_mult_eq (K := K)
  simp [k.rank, k.mult] at h
  exact Fintype.card_le_one_iff_subsingleton.mp (by omega)

lemma finite_units : Finite (𝓞 K)ˣ := by
  apply Finite.of_surjective (Subtype.val : NumberField.Units.torsion K → _)
  intro u
  refine ⟨⟨u, (NumberField.Units.mem_torsion K).mpr fun v => ?_⟩,rfl⟩
  have h := NumberField.Units.sum_mult_mul_log u
  rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)
    (fun w _ h => (h (k.singleton.allEq w v)).elim)] at h
  rw [k.mult, mul_eq_zero] at h
  rw [← Real.exp_log (NumberField.Units.pos_at_place u v), h.resolve_left (by norm_num), Real.exp_zero]

end Imag

lemma compact_range (φ : Idele K →ₜ* (OBar p)ˣ)
    (hφ : ∀ x, φ (Idele.diag x) = 1) : IsCompact (Set.range φ) := by
  obtain ⟨s,hs,h⟩ := Idele.compact_reps K
  suffices φ '' s = Set.range φ from this ▸ hs.image φ.continuous
  apply Set.Subset.antisymm (Set.image_subset_range ..)
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,h⟩ := h x
  refine ⟨y,hy,?_⟩
  symm
  rw [← div_eq_one, ← map_div]
  by_contra hn
  obtain ⟨U,hU,hu⟩ := exists_separator p _ hn
  apply hu
  apply h (U.comap φ.toMonoidHom) (hU.preimage φ.continuous)
  rintro _ ⟨t,rfl⟩
  change φ _ ∈ U
  rw [hφ]
  exact U.one_mem

lemma extend_trivial_diag (U : Subgroup (Idele K)) (hu : IsOpen (U : Set (Idele K)))
    (hd : ∀ x, Idele.diag x ∈ U → x = 1) (D : U →ₜ* (OBar p)ˣ) :
    ∃ φ : Idele K →ₜ* (OBar p)ˣ,
      (∀ x, φ (Idele.diag x) = 1) ∧ ∀ x : U, φ x = D x := by
  let q := QuotientGroup.mk' (Idele.diag (K := K)).range
  have hq : Function.Injective (q.comp U.subtype) := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨y,hy⟩ := (QuotientGroup.eq_one_iff x.val).mp hx
    rw [hd y (hy ▸ x.prop), map_one] at hy
    exact Subtype.ext hy.symm
  obtain ⟨G,hG⟩ := exists_extend p (H := U)
    (G := Idele K ⧸ Idele.diag.range) (q.comp U.subtype) hq D.toMonoidHom
  have hc : Continuous (G.comp q) := by
    apply continuous_of_continuousAt_one
    apply ContinuousOn.continuousAt _ (hu.mem_nhds U.one_mem)
    exact continuousOn_iff_continuous_domRestrict.mpr (D.continuous.congr (fun x => (hG x).symm))
  refine ⟨⟨_,hc⟩,fun x => ?_,hG⟩
  have : q (Idele.diag x) = 1 := (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
  change G (q _) = 1
  rw [this, map_one]

/-- distinguished finite place -/
abbrev special : FinPlace K := finPlace K (embed p)

lemma special_prime : (special K p).resPrime = p :=
  Subtype.ext (resPrime_finPlace ..)

/-- The embedding at the distinguished place. -/
def weight : Idele K →ₜ* Qpbar p where
  toFun x := (Local.completionEquiv K (embed p) (x (.fin (special K p))).val).val
  map_one' := congrArg Subtype.val (map_one _)
  map_mul' _ _ := congrArg Subtype.val (map_mul _ _ _)
  continuous_toFun := by
    let v : Place K := .fin (special K p)
    have h : Continuous fun x : Idele K => (x v).val :=
      Units.continuous_val.comp (Idele.continuous_eval v)
    exact continuous_subtype_val.comp ((isometry_completionEquiv K _).continuous.comp h)

lemma weight_diag (x : (↥K)ˣ) :
    weight K p (Idele.diag x) = (ιp p).symm x.val.val :=
  congrArg Subtype.val (completionEquiv_apply K (embed p) x.val)

lemma weight_single {v : FinPlace K} (hv : v ≠ special K p)
    (x : (fin v).Completionˣ) :
    weight K p (Idele.single _ x) = 1 := by
  change (Local.completionEquiv _ _ ((Idele.single _ x) _).val).val = _
  rw [Idele.single_ne (by change fin (special K p) ≠ fin v; simpa using hv.symm), Units.val_one, map_one]
  rfl

lemma norm_weight (x : idelicUnits K) : ‖weight K p x‖ = 1 := by
  change ‖Local.completionEquiv K (embed p) (x.val _).val‖ = _
  rw [norm_completionEquiv]
  exact (mem_subgroup_fin _ _).mp (Idele.mem_level.mp x.prop _ (by simp))

def liftUnit {G M : Type*} [Group G] [Monoid M] [TopologicalSpace G]
    [ContinuousInv G] [TopologicalSpace M] (f : G →ₜ* M) : G →ₜ* Mˣ :=
  ⟨f.toMonoidHom.toHomUnits, Units.continuous_iff.mpr
    ⟨f.continuous, f.continuous.comp continuous_inv⟩⟩

def weightUnit : idelicUnits K →ₜ* (OBar p)ˣ :=
  liftUnit
    { toFun := fun x => ⟨weight K p x.val,(norm_weight K p x).le⟩
      map_one' := Subtype.ext (map_one (weight K p))
      map_mul' := fun _ _ => Subtype.ext (map_mul (weight K p) _ _)
      continuous_toFun := ((weight K p).continuous.comp continuous_subtype_val).subtype_mk _ }

def idSingle (v : Place K) : v.subgroup →* idelicUnits K :=
  ((Idele.single v).comp v.subgroup.subtype).codRestrict _
    (fun x => (Idele.single_mem_level x.val).mpr fun _ => x.prop)

lemma weightUnit_single {v : FinPlace K} (hv : v ≠ special K p)
    (x : (fin v).subgroup) :
    weightUnit K p (idSingle K _ x) = 1 :=
  Units.ext <| Subtype.ext <| weight_single K p hv _

variable {K}

lemma extends_near_units (k : Imag K) (D : idelicUnits K →ₜ* (OBar p)ˣ) :
    ∃ φ : Idele K →ₜ* (OBar p)ˣ, (∀ x, φ (Idele.diag x) = 1) ∧
      (∀ᶠ x : idelicUnits K in 𝓝 1, φ x = D x) ∧
      ∀ x : idelicUnits K, weightUnit K p x = 1 → φ x = D x := by
  have := k.finite_units
  have : Finite (SUnits (↥K) ∅) := Finite.of_equiv _ SUnits.emptyEquiv.symm.toEquiv
  have hs : Set.Finite {u : (OBar p)ˣ | ∃ x ∈ SUnits (↥K) ∅, u.val.val = (ιp p).symm x.val.val} := by
    exact ((Set.toFinite (SUnits (↥K) ∅ : Set (↥K)ˣ)).image
      (fun x => (ιp p).symm x.val.val) |>.preimage
        (f := fun u : (OBar p)ˣ => u.val.val)
        (fun _ _ _ _ h => Units.ext (Subtype.ext h))).subset
        (by rintro u ⟨x,hx,e⟩; exact ⟨x,hx,e.symm⟩)
  obtain ⟨V,hV,hv⟩ := exists_separator_set p _ hs
  let W := V.comap (weightUnit K p).toMonoidHom
  let U := W.map (idelicUnits K).subtype
  have hu : IsOpen (U : Set (Idele K)) :=
    (Idele.isOpen_level _).isOpenEmbedding_subtypeVal.isOpenMap _
      (hV.preimage (weightUnit K p).continuous)
  have le : U ≤ idelicUnits K := by rintro _ ⟨x,-,rfl⟩; exact x.prop
  have hd : ∀ x, Idele.diag x ∈ U → x = 1 := by
    intro x hx
    have xm := (Idele.diag_mem_restricted ∅ x).mp
      (Idele.level_mono (Set.empty_subset _) (le hx))
    obtain ⟨y,hy,e⟩ := hx
    change y.val = _ at e
    have wy : (weightUnit K p y).val.val = (ιp p).symm x.val.val := by
      change weight K p y.val = _
      rw [e, weight_diag]
    rw [hv _ ⟨x,xm,wy⟩ hy] at wy
    refine Units.ext (Subtype.ext ((ιp p).symm.injective ?_))
    exact wy.symm.trans (map_one _).symm
  obtain ⟨φ,hφ,h⟩ := extend_trivial_diag K p U hu hd
    (D.comp ⟨Subgroup.inclusion le,continuous_subtype_val.subtype_mk _⟩)
  refine ⟨φ,hφ,?_,?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt.eventually (hu.mem_nhds U.one_mem)]
      with x hx
    exact h ⟨_,hx⟩
  · intro x hx
    have : x ∈ W := by change weightUnit K p x ∈ V; rw [hx]; exact V.one_mem
    exact h ⟨x.val,x,this,rfl⟩

/-! ### Specifying quadratic inertia -/

variable (v : FinPlace K)

def coord : idelicUnits K →ₜ* (fin v).subgroup where
  toFun x := ⟨x.val (.fin v), Idele.mem_level.mp x.prop _ (by simp)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((Idele.continuous_eval _).comp continuous_subtype_val).subtype_mk _

lemma norm_subgroup (x : (fin v).subgroup) : ‖x.val.val‖ = 1 :=
  (mem_subgroup_fin _ _).mp x.prop

def projVal : (fin v).subgroup →ₜ* integers (fin v).Completion where
  toFun x := ⟨x.val.val,(norm_subgroup v x).le⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _

def reduceVal : (fin v).subgroup →ₜ* res (fin v).Completion :=
  (ContinuousMonoidHom.mk (residue _).toMonoidHom (continuous_residue _)).comp
    (projVal v)

lemma exists_sign (hv : v.resPrime.val ≠ 2) :
    ∃ e : (fin v).subgroup →ₜ* ℤˣ, ∃ x, e x = -1 := by
  classical
  have hp : CharP (res (fin v).Completion) v.resPrime.val :=
    charP_res v.resPrime.val (PPlace.place (p := v.resPrime.val) ⟨v,rfl⟩).Completion
  let := Fintype.ofFinite (res (fin v).Completion)
  obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one' ((ringChar.eq (res (fin v).Completion) _).trans_ne hv)
  obtain ⟨y,hy⟩ := residue_surjective a.val
  have hu := isUnit_of_map_unit (residue _) y (hy.symm ▸ a.isUnit)
  let x : (fin v).subgroup :=
    ⟨Units.map (integers _).subtype.toMonoidHom hu.unit, (mem_subgroup_fin _ _).mpr
      (isUnit_iff_norm.mp hu)⟩
  let Q : res (fin v).Completion →ₜ* ℤ :=
    ⟨(quadraticChar _).toMonoidHom, continuous_of_discreteTopology⟩
  refine ⟨liftUnit (Q.comp (reduceVal v)), x, Units.ext ?_⟩
  exact (congrArg Q hy).trans ha

variable (K)

lemma exists_signs (s : Finset (FinPlace K)) (hs : ∀ v ∈ s, v.resPrime.val ≠ 2) :
    ∃ ε : idelicUnits K →ₜ* ℤˣ, ∀ v,
      (∃ x, ε (idSingle K (fin v) x) ≠ 1) ↔ v ∈ s := by
  classical
  have (v : FinPlace K) : ∃ e : (fin v).subgroup →ₜ* ℤˣ, v ∈ s → ∃ x, e x = -1 := by
    by_cases h : v ∈ s
    · exact (exists_sign v (hs v h)).imp fun _ h' _ => h'
    · exact ⟨1, fun h' => (h h').elim⟩
  choose e he using this
  let ε : idelicUnits K →ₜ* ℤˣ :=
    { toFun x := ∏ v ∈ s, e v (coord v x)
      map_one' := by simp
      map_mul' := by simp [Finset.prod_mul_distrib]
      continuous_toFun := continuous_finsetProd _ fun _ _ =>
        Continuous.comp (map_continuous _) (map_continuous _) }
  refine ⟨ε, fun v => ?_⟩
  have aux (x) (w) (h : w ≠ v) : e w (coord w (idSingle K (fin v) x)) = 1 := by
    have : coord w (idSingle K (fin v) x) = 1 :=
      Subtype.ext (Idele.single_ne (by simpa using h) _)
    rw [this, map_one]
  constructor
  · rintro ⟨x,hx⟩
    by_contra hv
    exact hx (Finset.prod_eq_one fun w hw => aux _ w (ne_of_mem_of_not_mem hw hv))
  · intro hv
    obtain ⟨x,hx⟩ := he v hv
    refine ⟨x, ?_⟩
    have : coord v (idSingle K (fin v) x) = x := Subtype.ext (Idele.single_same ..)
    change ∏ w ∈ s, e w (coord w _) ≠ 1
    rw [Finset.prod_eq_single_of_mem v hv (fun w _ => aux _ w), this, hx]
    decide

lemma exists_eps (hp : p.val = 2) (R : Finset Nat.Primes) :
    ∃ ε : idelicUnits K →ₜ* ℤˣ, ∀ v : FinPlace K, v.resPrime ≠ p →
      ((∃ x, ε (idSingle K (fin v) x) ≠ 1) ↔ v.resPrime ∈ R) := by
  have hs : Set.Finite {v : FinPlace K | v.resPrime ∈ R ∧ v.resPrime ≠ p} :=
    (R.finite_toSet.biUnion (fun q _ => FinPlace.finite_resPrime K q)).subset
      (fun v hv => Set.mem_iUnion₂.mpr ⟨_,hv.1,rfl⟩)
  obtain ⟨ε,h⟩ := exists_signs K hs.toFinset (fun v hv h2 =>
    (hs.mem_toFinset.mp hv).2 (Subtype.ext (h2.trans hp.symm)))
  exact ⟨ε, fun v hv => by rw [h, hs.mem_toFinset,Set.mem_ofPred]; exact and_iff_left hv⟩

variable {K p}

lemma residual_avatar [CFT.Reciprocity] (c : GK K →ₜ* (kBar p)ˣ) :
    ∃ ψ, CFT.Compatible c ψ := by
  have : CompactSpace c.range :=
    isCompact_iff_compactSpace.mp (isCompact_range c.continuous)
  obtain ⟨ψ,h⟩ := CFT.exists_compatible_right
    (ContinuousMonoidHom.mk c.toMonoidHom.rangeRestrict (c.continuous.subtype_mk _))
  let i : c.range →ₜ* (kBar p)ˣ := ⟨c.range.subtype, continuous_subtype_val⟩
  exact ⟨i.comp ψ, fun _ _ h' => congrArg Subtype.val (h h')⟩

def signCast (p : Nat.Primes) : ℤˣ →ₜ* (OBar p)ˣ :=
  ⟨Units.map (Int.castRingHom _).toMonoidHom,continuous_of_discreteTopology⟩

lemma signCast_neg_one (p : Nat.Primes) : signCast p (-1) = -1 :=
  Units.ext (by change ((-1 : ℤ) : OBar p) = -1; simp)

lemma signCast_injective (p : Nat.Primes) : Function.Injective (signCast p) :=
  fun _ _ h => Units.ext (Int.cast_injective (α := OBar p) (congrArg Units.val h))

lemma red_signCast (hp : p.val = 2) (u : ℤˣ) : redUnit p (signCast p u) = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  rw [signCast_neg_one]
  apply Units.ext
  change residue (OBar p) (-1) = 1
  have : CharP (kBar p) 2 := by rw [← hp]; infer_instance
  rw [map_neg,map_one,CharTwo.neg_eq]

lemma trivial_near {G H : Type*} [Monoid G] [TopologicalSpace G] [Monoid H]
    [TopologicalSpace H] [DiscreteTopology H] (f : G →ₜ* H) :
    ∀ᶠ x in 𝓝 1, f x = 1 :=
  f.continuous.continuousAt.eventually (show ∀ᶠ y in 𝓝 (f 1), y = 1 by simp [nhds_discrete])

lemma exists_idelic (hp : p.val = 2) (k : Imag K)
    (ε : idelicUnits K →ₜ* ℤˣ) (ψ : Idele K →ₜ* (kBar p)ˣ)
    (hψ : ∀ x, ψ (Idele.diag x) = 1) (hψ3 : ∀ x, ψ x ^ 3 = 1) :
    ∃ φ : Idele K →ₜ* (OBar p)ˣ,
      (∀ x, φ (Idele.diag x) = 1) ∧
      (∀ᶠ x : idelicUnits K in 𝓝 1, φ x * weightUnit K p x = 1) ∧
      (∀ x : idelicUnits K, weightUnit K p x = 1 → φ x ^ 3 = signCast p (ε x)) ∧
      (∀ x, redUnit p (φ x) = ψ x) := by
  let D := (signCast p).comp ε / weightUnit K p
  obtain ⟨f,hf,h,h'⟩ := extends_near_units p k D
  let r := ψ / (redUnit p).comp f
  refine ⟨f * (teich p).comp r, fun x => ?_, ?_, fun x hx => ?_, fun x => ?_⟩
  · change f _ * teich p (ψ _ / redUnit p (f _)) = _
    simp [hψ,hf]
  · have h2 : ∀ᶠ x : idelicUnits K in 𝓝 1, r x = 1 :=
      trivial_near (r.comp ⟨(idelicUnits K).subtype,continuous_subtype_val⟩)
    have h3 : ∀ᶠ x in 𝓝 1, ε x = 1 :=
      trivial_near ε
    filter_upwards [h,h2,h3] with x h1 hr he
    change f _ * teich p (r _) * _ = _
    rw [h1,hr,map_one,mul_one]
    change signCast p (ε x) / weightUnit K p x * _ = _
    rw [he,map_one,div_mul_cancel]
  · have e : f x = signCast p (ε x) := (h' x hx).trans (by
      change signCast p (ε x) / weightUnit K p x = _
      rw [hx,div_one])
    change (f _ * teich p (ψ _ / redUnit p (f _))) ^ 3 = _
    rw [e,red_signCast hp,div_one,mul_pow,← map_pow (teich p),hψ3,map_one,mul_one,
      ← map_pow]
    congr 1
    rcases Int.units_eq_one_or (ε x) with a|a <;> rw [a] <;> decide
  · change redUnit p (f _ * teich p (ψ _ / redUnit p (f _))) = _
    rw [map_mul,redUnit_teich,mul_div_cancel]

lemma inertia_range [CFT.Reciprocity] {A : Type*} [CommGroup A] [TopologicalSpace A]
    [IsTopologicalGroup A] [TotallyDisconnectedSpace A]
    {C : GK K →ₜ* A} {φ : Idele K →ₜ* A} (h : CFT.Compatible C φ)
    {q : ℕ} [Fact q.Prime] (ι : qbar →+* Qpbar q) :
    C '' (inertiaAt K ι : Set (GK K)) =
      Set.range (fun x => φ (idSingle K (fin (finPlace K ι)) x)) := by
  have : CompactSpace C.range := isCompact_iff_compactSpace.mp (isCompact_range C.continuous)
  let c' : GK K →ₜ* C.range := ⟨C.toMonoidHom.rangeRestrict, C.continuous.subtype_mk _⟩
  let f' : Idele K →ₜ* C.range :=
    ⟨φ.toMonoidHom.codRestrict _ (fun x => h.range.ge ⟨x,rfl⟩), φ.continuous.subtype_mk _⟩
  have hc : CFT.Compatible c' f' := fun _ _ t => Subtype.ext (h t)
  change (Subtype.val ∘ c') '' _ = _
  rw [Set.image_comp]
  change Subtype.val '' ((inertiaAt K ι).map c'.toMonoidHom : Set C.range) = _
  erw [hc.inertiaAt_map ι]
  ext
  constructor
  · rintro ⟨-,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x,hx⟩, rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_, ⟨_,x.prop,rfl⟩, rfl⟩

lemma exists_padic [CFT.Full] (hp : p.val = 2) (k : Imag K)
    (c : GK K →ₜ* (kBar p)ˣ) (h3 : ∀ g, c g ^ 3 = 1) (R : Finset Nat.Primes) :
    ∃ (C : GK K →ₜ* (OBar p)ˣ) (φ : Idele K →ₜ* (OBar p)ˣ),
      Adapted c.toMonoidHom R C.toMonoidHom ∧ CFT.Compatible C φ ∧
      (∀ᶠ x : idelicUnits K in 𝓝 1, φ x * weightUnit K p x = 1) := by
  have := units_tds p
  obtain ⟨ψ,hψ⟩ := residual_avatar c
  obtain ⟨ε,hε⟩ := exists_eps K p hp R
  obtain ⟨φ,hd,hnear,hφ,hred⟩ := exists_idelic hp k ε ψ hψ.diag (by
    intro x; obtain ⟨g,hg⟩ := CFT.exists_link_left x; rw [← hψ hg,h3])
  obtain ⟨C,h⟩ := CFT.exists_compatible_left_of_compact φ hd (compact_range K p φ hd)
  refine ⟨C,φ,⟨C.continuous, fun g => ?_, fun q hqp ι => ?_⟩, h, hnear⟩
  · obtain ⟨x,hx⟩ := CFT.exists_link_right g
    have : redUnit p (C g) = c g := by rw [h hx,hred,hψ hx]
    exact congrArg Units.val this
  let v := finPlace K ι
  have eq : v.resPrime = q := Subtype.ext (resPrime_finPlace ..)
  have hv : v ≠ special K p := fun he => hqp (eq.symm.trans (by rw [he,special_prime]))
  have rule (g) (hg : g ∈ inertiaAt K ι) :
      ∃ x, C.toMonoidHom g ^ 3 = signCast p (ε (idSingle K (fin v) x)) := by
    obtain ⟨x,hx⟩ := (inertia_range h ι).le (Set.mem_image_of_mem C hg)
    exact ⟨x,(congrArg (· ^ 3) hx.symm).trans (hφ _ (weightUnit_single K p hv _))⟩
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨x,r⟩ := rule g hg
    rw [r]
    rcases Int.units_eq_one_or (ε (idSingle K _ x)) with e | e
    · left; rw [e,map_one]
    · right; rw [e,signCast_neg_one]
  have he := hε v (eq.trans_ne hqp)
  rw [eq] at he
  rw [← he]
  constructor
  · rintro ⟨g,hg,hn⟩
    obtain ⟨x,r⟩ := rule g hg
    exact ⟨x,fun h => hn (by rw [r,h,map_one])⟩
  · rintro ⟨x,hx⟩
    obtain ⟨g,hg,e⟩ := (inertia_range h ι).ge ⟨x,rfl⟩
    refine ⟨g,hg,?_⟩
    change C g ^ 3 ≠ _
    rw [e,hφ _ (weightUnit_single K p hv _), ← map_one (signCast p)]
    exact (signCast_injective p).ne hx

/-- A character with the weight factor removed where appropriate:
a smooth idèle character restricting along the diagonal to the
tautological complex embedding. -/
structure FormChar (K : IntermediateField ℚ ℂ) [NumberField K] where
  fn : Idele K →* ℂˣ
  smooth : IsOpen (fn.ker : Set (Idele K))
  diag (x : (↥K)ˣ) : (fn (Idele.diag x)).val = x.val.val

def FormChar.Unram (θ : FormChar K) (v : FinPlace K) : Prop :=
  ∀ x ∈ (fin v).subgroup, θ.fn (Idele.single _ x) = 1

def FormChar.Linked (θ : FormChar K) (C : GK K →* (OBar p)ˣ) : Prop :=
  ∀ q : Nat.Primes, q ≠ p → ∀ ι : qbar →+* Qpbar q, θ.Unram (finPlace K ι) →
    ∀ g, IsGeoFrobK K ι g⁻¹ → ∀ x, (finPlace K ι).ord x = 1 →
      ιp p (C g).val.val = (θ.fn (Idele.single _ x)).val

lemma exists_formChar [CFT.Full] (hp : p.val = 2) (k : Imag K)
    (c : GK K →* (kBar p)ˣ) (hc : Continuous c) (h3 : ∀ g, c g ^ 3 = 1)
    (R : Finset Nat.Primes) :
    ∃ C, Adapted c R C ∧ ∃ θ : FormChar K, θ.Linked C := by
  obtain ⟨C,φ,ha,h,ho⟩ := exists_padic hp k ⟨c,hc⟩ h3 R
  refine ⟨C.toMonoidHom,ha,?_⟩
  let f : Idele K →* ℂ :=
    { toFun := fun x => ιp p ((φ x).val.val * weight K p x)
      map_one' := by simp
      map_mul' := by intros; simp; ring }
  have hopen : IsOpen (f.toHomUnits.ker : Set (Idele K)) := by
    apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
    have hI := (Idele.isOpen_level (∅ : Set (Place K))).isOpenEmbedding_subtypeVal.isOpenMap
    apply mem_of_superset (hI.image_mem_nhds (x := (1 : idelicUnits K)) ho)
    rintro _ ⟨x,hx,rfl⟩
    change φ _ * _ = _ at hx
    exact Units.ext ((congrArg (fun z : (OBar p)ˣ => ιp p z.val.val) hx).trans (map_one _))
  have diag (x : (↥K)ˣ) : f (Idele.diag x) = x.val.val := by
    simp [f,h.diag,weight_diag]
  refine ⟨⟨_,hopen,diag⟩,?_⟩
  intro q hqp ι hu g hg x hx
  have hv : finPlace K ι ≠ special K p := by
    apply ne_of_apply_ne FinPlace.resPrime
    rw [special_prime, (Subtype.ext (resPrime_finPlace ..) : _ = q)]
    exact hqp
  have single (y) :
      f (Idele.single (fin (finPlace K ι)) y) =
        ιp p (φ (Idele.single _ y)).val.val := by
    simp [f, weight_single K p hv]
  have := units_tds p
  change ιp p (C g).val.val = f _
  rw [single, h.frobenius' ι hg _ hx]
  intro y hy
  have ey : f (Idele.single _ y) = 1 := congrArg Units.val (hu y hy)
  rw [single] at ey
  exact Units.ext (Subtype.ext ((ιp p).injective (ey.trans (map_one _).symm)))

end OAI.NumberTheory.Transcendence.Modularity.CM
