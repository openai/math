module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.TestRings
public import Mathlib.RingTheory.MvPowerSeries.Expand
import OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods.HodgeTate.Torus.Derivations

/-!
# Generic parameters in the test category

The universal stage over a stage with n additional parameters.
Taylor tests for detecting zero derivatives.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Modularity IsLocalRing
open scoped DualNumber CNL MvPowerSeries.WithPiTopology

namespace Jar

variable {S : Scheme.{0}} {a b c : Jar S}
variable {ι : Type} [Finite ι]

abbrev ps (a : Jar S) (ι : Type) [Finite ι] : Jar S :=
  a.over (MvPowerSeries ι a) MvPowerSeries.C

def start (a : Jar S) (ι : Type) [Finite ι] : a ⟶ a.ps ι := ⟨_,rfl⟩

open MvPowerSeries

/-- Disc coordinates. -/
abbrev Pad (ι : Type) (a : Jar S) := ι → maximalIdeal a

def drip (f : a ⟶ b) (x : Pad ι a) : Pad ι b :=
  fun i => ⟨_,pour_mem f (x i).property⟩

def seed (a : Jar S) (ι : Type) [Finite ι] : Pad ι (a.ps ι) :=
  fun i => ⟨_,CNL.X_mem i⟩

omit [Finite ι] in
@[simp] lemma drip_zero (f : a ⟶ b) : drip (ι := ι) f 0 = 0 :=
  funext fun _ => Subtype.ext (map_zero _)

omit [Finite ι] in
lemma drip_comp (f : a ⟶ b) (g : b ⟶ c) (x : Pad ι a) :
    drip (f ≫ g) x = drip g (drip f x) := rfl

omit [Finite ι] in
@[simp] lemma drip_id (x : Pad ι a) : drip (𝟙 a) x = x := rfl

lemma ps_exists (f : a ⟶ b) (x : Pad ι b) :
    ∃ g : a.ps ι ⟶ b, a.start ι ≫ g = f ∧ drip g (a.seed ι) = x := by
  obtain ⟨g,e,h⟩ := CNL.exists_evalPS f.val.toIntAlgHom _ (fun i => (x i).property)
  have eq : g.toRingHom.comp C = f.val := RingHom.ext e
  exact ⟨⟨g.toRingHom,by change (a.s.map C).map _ = _; rw [Scheme.pt.map_map,eq,f.along]⟩,
    Pour.ext eq, funext fun i => Subtype.ext (h i)⟩

lemma ps_ring_ext (f g : (a.ps ι).R →+* b)
    (e : ∀ r, f (C r) = g (C r)) (h : ∀ i, f (X i) = g (X i)) :
    f = g := by
  have t := CNL.ps_ext (A := a.R) (σ := ι) (B := b.R) (O := ℤ)
    { f with commutes' := fun i => by
               change f (algebraMap ℤ (MvPowerSeries ι a.R) i) = _
               exact DFunLike.congr_fun (Subsingleton.elim (f.comp (algebraMap ℤ (MvPowerSeries ι a.R))) _) i }
    { g with commutes' := fun i => by
               change g (algebraMap ℤ (MvPowerSeries ι a.R) i) = _
               exact DFunLike.congr_fun (Subsingleton.elim (g.comp (algebraMap ℤ (MvPowerSeries ι a.R))) _) i }
    e h
  exact congrArg AlgHom.toRingHom t

lemma ps_ext (f g : a.ps ι ⟶ b) (e : a.start ι ≫ f = a.start ι ≫ g)
    (h : drip f (a.seed ι) = drip g (a.seed ι)) : f = g :=
  Pour.ext (ps_ring_ext _ _ (fun r => congrArg (fun k : a ⟶ b => k.val r) e)
    (fun i => congrArg (fun z => (z i).val) h))

def castSeed (f : a ⟶ b) (x : Pad ι b) : a.ps ι ⟶ b :=
  (ps_exists f x).choose

@[simp] lemma start_cast (f : a ⟶ b) (x : Pad ι b) :
    a.start ι ≫ castSeed f x = f :=
  (ps_exists f x).choose_spec.1

@[simp] lemma cast_seed (f : a ⟶ b) (x : Pad ι b) :
    drip (castSeed f x) (a.seed ι) = x :=
  (ps_exists f x).choose_spec.2

@[simp] lemma cast_C (f : a ⟶ b) (x : Pad ι b) (r) :
    (castSeed f x).val (C r) = f.val r :=
  congrArg (fun k => Pour.val k r) (start_cast f x)

@[simp] lemma cast_X (f : a ⟶ b) (x : Pad ι b) (i) :
    (castSeed f x).val (X i) = x i :=
  congrArg (fun z => (z i).val) (cast_seed f x)

lemma cast_comp (f : a ⟶ b) (x : Pad ι b) (g : b ⟶ c) :
    castSeed f x ≫ g = castSeed (f ≫ g) (drip g x) :=
  ps_ext _ _ (by rw [← Category.assoc,start_cast,start_cast]) (by simp [drip_comp])

@[simp] lemma cast_self : castSeed (a.start ι) (a.seed ι) = 𝟙 _ :=
  ps_ext _ _ (by simp) (by simp)

lemma cast_zero_val :
    (castSeed (𝟙 a) (0 : Pad ι a)).val = constantCoeff :=
  ps_ring_ext _ _ (fun r => (cast_C _ _ _).trans (by simp)) (fun i => (cast_X _ _ _).trans (by simp))

def extendPS (f : a ⟶ b) (ι : Type) [Finite ι] : a.ps ι ⟶ b.ps ι :=
  castSeed (f ≫ b.start ι) (b.seed ι)

lemma extendPS_val (f : a ⟶ b) :
    (extendPS f ι).val = map f.val :=
  ps_ring_ext _ _
    (fun _ => (cast_C ..).trans (by rw [map_C]; rfl))
    (fun _ => (cast_X ..).trans (by rw [map_X]; rfl))

lemma start_extend (f : a ⟶ b) : a.start ι ≫ extendPS f ι = f ≫ b.start ι :=
  start_cast ..

lemma extend_seed (f : a ⟶ b) : drip (extendPS f ι) (a.seed ι) = b.seed ι :=
  cast_seed ..

variable {p : ℕ}

def flash (hp : p ≠ 0) (x : Pad ι a) : Pad ι a :=
  fun i => ⟨(x i : a)^p,Ideal.pow_mem_of_mem (maximalIdeal a) (x i).property p (Nat.pos_of_ne_zero hp)⟩

omit [Finite ι] in
lemma drip_flash (hp : p ≠ 0) (f : a ⟶ b) (x : Pad ι a) :
    drip f (flash hp x) = flash hp (drip f x) :=
  funext fun _ => Subtype.ext (map_pow ..)

def swell (hp : p ≠ 0) (a : Jar S) (ι : Type) [Finite ι] : a.ps ι ⟶ a.ps ι :=
  castSeed (a.start ι) (flash hp (a.seed ι))

lemma start_swell (hp : p ≠ 0) : a.start ι ≫ swell hp a ι = a.start ι :=
  start_cast ..

lemma swell_seed (hp : p ≠ 0) : drip (swell hp a ι) (a.seed ι) = flash hp (a.seed ι) :=
  cast_seed ..

lemma swell_val (hp : p ≠ 0) :
    (swell hp a ι).val = (expand p hp).toRingHom :=
  ps_ring_ext _ _
    (fun _ => (cast_C ..).trans (expand_C ..).symm)
    (fun _ => (cast_X ..).trans (expand_X ..).symm)

lemma swell_coeff (hp : p ≠ 0) (z : a.ps ι) (m) :
    coeff (p • m) ((swell hp a ι).val z) = coeff m z := by
  rw [swell_val]; exact coeff_expand_smul ..

lemma swell_injective (hp : p ≠ 0) : Function.Injective (swell hp a ι).val :=
  fun _ _ e => MvPowerSeries.ext fun m => by
    rw [← swell_coeff hp,e,swell_coeff]

open DualNumber

/-- Any element whose derivative vanishes under every dual-number variation
of the parameter has coefficients killed by the components of their exponent. -/
lemma ps_stationary_coeff (z : a.ps ι)
    (h : ∀ f : a.ps ι ⟶ (a.ps ι).dual,
      a.start ι ≫ f = a.start ι ≫ (a.ps ι).up →
      f ≫ (a.ps ι).down = 𝟙 _ → f.val z = (a.ps ι).up.val z)
    (m : ι →₀ ℕ) (i : ι) :
    (m i : a) * coeff m z = 0 := by
  let E := ModularPeriods.HodgeTate.Torus.euler (R := a.R) i
  let j : MvPowerSeries ι a →+* (MvPowerSeries ι a)[ε] :=
    { toFun := fun x => ⟨x,E x⟩
      map_zero' := by simp; rfl
      map_one' := by simp; rfl
      map_add' := by intros; simp; rfl
      map_mul' := by
        intro x y
        apply TrivSqZeroExt.ext
        · rfl
        · change E (x * y) = x * E y + E x * y
          simp [mul_comm] }
  have jc : j.comp C = (a.start ι ≫ (a.ps ι).up).val := by
    refine RingHom.ext fun x => ?_
    change (⟨C x,E (C x)⟩ : (MvPowerSeries ι a)[ε]) = ⟨C x,0⟩
    have : C x = algebraMap a (MvPowerSeries ι a) x := (CNL.algebraMap_ps_apply ..).symm
    rw [this, Derivation.map_algebraMap]
  let f : a.ps ι ⟶ (a.ps ι).dual := ⟨j, by
    change (a.s.map C).map _ = _
    rw [Scheme.pt.map_map, jc, Pour.along]⟩
  have eq := h f (Pour.ext jc) (Pour.ext (RingHom.ext fun _ => rfl))
  have : E z = 0 := congrArg TrivSqZeroExt.snd eq
  exact (ModularPeriods.HodgeTate.Torus.coeff_euler i z m).symm.trans (by rw [this,map_zero])

def Falling (a : Jar S) (p : ℕ) : Prop :=
  (p : a) ∈ maximalIdeal a

lemma Falling.push {a b : Jar S} (ha : Falling a p) (f : a ⟶ b) : Falling b p :=
  show (p : b) ∈ maximalIdeal b from by simpa using pour_mem f ha

lemma Falling.unit [Fact p.Prime] (ha : Falling a p) (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : a) := by
  have k : Nat.Coprime p n := (Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr hn
  obtain ⟨x,y,h⟩ : IsCoprime (p : a) (n : a) := by
    simpa using k.isCoprime.map (Int.castRingHom a.R)
  by_contra! e
  have t : (1 : a) ∈ maximalIdeal a := h ▸
    (maximalIdeal a).add_mem (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_left _ _ e)
  exact t isUnit_one

def pare (p : ℕ) (z : a.ps ι) : a.ps ι :=
  fun m => coeff (p • m) z

lemma swell_pare [Fact p.Prime] (hp : p ≠ 0) (ha : Falling a p)
    (z : a.ps ι) (h : ∀ m i, (m i : a) * coeff m z = 0) :
    (swell hp a ι).val (pare p z) = z := by
  refine MvPowerSeries.ext fun m => ?_
  by_cases k : ∀ i, p ∣ m i
  · obtain ⟨n,rfl⟩ : ∃ n : ι →₀ ℕ, m = p • n := by
      let := Fintype.ofFinite ι
      exact ⟨Finsupp.equivFunOnFinite.symm (fun i => (k i).choose),
        Finsupp.ext fun i => by simp; exact (k i).choose_spec⟩
    rw [swell_coeff]
    rfl
  · obtain ⟨i,hi⟩ := not_forall.mp k
    have hz : coeff m z = 0 := (ha.unit _ hi).mul_left_cancel (by rw [mul_zero,h])
    rw [swell_val,hz]
    exact coeff_expand_of_not_dvd _ _ _ hi

lemma constantCoeff_pare (p : ℕ) (z : a.ps ι) :
    constantCoeff (pare p z) = constantCoeff z := by
  change coeff (p • (0 : ι →₀ ℕ)) z = _
  rw [smul_zero,coeff_zero_eq_constantCoeff]

lemma pare_mem (p : ℕ) {z : a.ps ι} (hz : z ∈ maximalIdeal (a.ps ι)) :
    pare p z ∈ maximalIdeal (a.ps ι) := by
  rwa [CNL.ps_mem_iff,constantCoeff_pare,← CNL.ps_mem_iff]

lemma pare_mul (p : ℕ) (r : a) (z : a.ps ι) :
    pare p (C r * z) = C r * pare p z := by
  refine MvPowerSeries.ext fun m => ?_
  rw [coeff_C_mul]
  exact coeff_C_mul ..

lemma extendPS_coeff (f : a ⟶ b) (z : a.ps ι) (m) :
    coeff m ((extendPS f ι).val z) = f.val (coeff m z) := by
  rw [extendPS_val,coeff_map]

lemma extendPS_surj (f : a ⟶ b) (hf : Function.Surjective f.val) :
    Function.Surjective (extendPS f ι).val := by
  intro z
  exact ⟨fun m => (hf (coeff m z)).choose,
    MvPowerSeries.ext fun _ => (extendPS_coeff ..).trans (hf _).choose_spec⟩

lemma cast_zero (f : a ⟶ b) :
    castSeed f (0 : Pad ι b) = castSeed (𝟙 a) 0 ≫ f := by simp [cast_comp]

lemma cast_zero_apply (f : a ⟶ b) (z : a.ps ι) :
    (castSeed f (0 : Pad ι b)).val z = f.val (constantCoeff z) := by
  rw [cast_zero,comp_val,cast_zero_val]
  rfl

section Approximation
open Filter Topology

lemma exists_approx (U : Set a) (h : U ∈ 𝓝 (0 : a)) :
    ∃ (b : Jar S) (_ : Finite b) (f : a ⟶ b),
      Function.Surjective f.val ∧ (RingHom.ker f.val : Set a) ⊆ U := by
  obtain ⟨n,-,hn⟩ := (CNL.isAdic a.R).hasBasis_nhds_zero.mem_iff.mp h
  let I := maximalIdeal a ^ (n+1)
  have i : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal a.R).ne_top
    (Ideal.pow_le_self (Nat.succ_ne_zero n))
  have := CNL.isLocalRing_quotient i
  exact ⟨a.over (a.cnl.quotient I i) (Ideal.Quotient.mk I),
    CNL.finiteQuotient a.R (n+1), ⟨_,rfl⟩, Ideal.Quotient.mk_surjective,
    show (RingHom.ker (Ideal.Quotient.mk I) : Set a) ⊆ U from by
      rw [Ideal.mk_ker]; exact fun _ x => hn (Ideal.pow_le_pow_right (Nat.le_succ n) x)⟩

lemma finite_ext {x y : a}
    (h : ∀ (b : Jar S) [Finite b] (f : a ⟶ b), f.val x = f.val y) :
    x = y := by
  by_contra e
  obtain ⟨b,_,f,_,hf⟩ := exists_approx ({x-y}ᶜ : Set a)
    (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr e).symm)
  exact hf (show x-y ∈ RingHom.ker f.val by simp [h]) rfl

lemma ker_mem [Finite b] (f : a ⟶ b) :
    (RingHom.ker f.val : Set a) ∈ 𝓝 (0 : a) :=
  (show IsOpen (f.val ⁻¹' {0}) from (isOpen_discrete _).preimage
    (CNL.continuous _)).mem_nhds (map_zero _)

lemma finite_sat {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (P : ∀ (b : Jar S) [Finite b], (a ⟶ b) → Set M)
    (cl : ∀ (b : Jar S) [Finite b] (f : a ⟶ b), IsClosed (P b f))
    (ne : ∀ (b : Jar S) [Finite b] (f : a ⟶ b), Function.Surjective f.val → (P b f).Nonempty)
    (map : ∀ (b c : Jar S) [Finite b] [Finite c] (f : a ⟶ b) (g : b ⟶ c),
      P b f ⊆ P c (f ≫ g)) :
    ∃ x, ∀ (b : Jar S) [Finite b] (f : a ⟶ b), x ∈ P b f := by
  let Ix := Σ b : Jar S, Subtype (fun _ : a ⟶ b => Finite b)
  have : Nonempty Ix :=
    let ⟨b,h,f,_⟩ := exists_approx (a := a) _ univ_mem
    ⟨⟨b,f,h⟩⟩
  let t : Ix → Set M := fun i => @P i.1 i.2.2 i.2.1
  have cl' : ∀ i, IsClosed (t i) := fun i => @cl i.1 i.2.2 i.2.1
  have d : Directed (· ⊇ ·) t := by
    rintro ⟨b,f,h⟩ ⟨c,g,k⟩
    obtain ⟨j,u,l,s,K⟩ := exists_approx _ (inter_mem (ker_mem f) (ker_mem g))
    obtain ⟨m,rfl⟩ := factor l s f (fun _ h => (K h).1)
    obtain ⟨n,rfl⟩ := factor l s g (fun _ h => (K h).2)
    exact ⟨⟨j,l,u⟩,map _ _ _ m,map _ _ _ n⟩
  have ne' : ∀ i, (t i).Nonempty := by
    rintro ⟨b,f,h⟩
    obtain ⟨j,u,l,s,K⟩ := exists_approx _ (ker_mem f)
    obtain ⟨m,rfl⟩ := factor l s f K
    exact (ne _ l s).mono (map _ _ _ m)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t
    d ne' (fun i => (cl' i).isCompact) cl'
  exact ⟨x,fun b h f => Set.mem_iInter.mp hx ⟨b,f,h⟩⟩

end Approximation
end Jar
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
