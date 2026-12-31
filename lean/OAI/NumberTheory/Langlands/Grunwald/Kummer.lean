module

public import OAI.NumberTheory.Langlands.PlacesGalois
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import OAI.NumberTheory.Langlands.Place.Approximation
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Kummer method of prescribing characters
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Grunwald
open Filter Topology

variable {K : Type} [Field K]

lemma eigenUnit (χ : AbsGal K →* Kˣ) (ho : IsOpen (χ.ker : Set (AbsGal K))) :
    ∃ β : AlgClosure K, β ≠ 0 ∧
      ∀ g : AbsGal K, g β = algebraMap K _ (χ g) * β := by
  obtain ⟨E,_,_,hE⟩ := (krullTopology_mem_nhds_one_iff_of_normal ..).mp
    (ho.mem_nhds χ.ker.one_mem)
  let R : AbsGal K →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hl : R.ker ≤ χ.ker := by
    rw [show R.ker = _ from E.restrictNormalHom_ker]
    exact hE
  let ψ := R.liftOfSurjective (AlgEquiv.restrictNormalHom_surjective _) ⟨χ,hl⟩
  let f := Units.map (algebraMap K E).toMonoidHom
  have hf : groupCohomology.IsMulCocycle₁ (fun g => f (ψ g)) := by
    intro g h
    dsimp only
    rw [map_mul,map_mul,mul_comm]
    congr 1
    exact Units.ext (g.commutes _).symm
  obtain ⟨b,hb⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units _ hf
  refine ⟨b.val.val, (map_ne_zero E.val).mpr b.ne_zero, fun g => ?_⟩
  have h : R g b.val = algebraMap K E (ψ (R g)) * b.val :=
    congrArg Units.val (div_eq_iff_eq_mul.mp (hb (R g)))
  rw [show ψ (R g) = χ g by
    simp only [ψ, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]] at h
  exact (g.restrictNormal_commutes E b.val).symm.trans (congrArg Subtype.val h)

lemma eigen (χ : AbsGal K →* K) (ho : IsOpen (χ.ker : Set (AbsGal K))) :
    ∃ β : AlgClosure K, β ≠ 0 ∧
      ∀ g : AbsGal K, g β = algebraMap K _ (χ g) * β := by
  apply eigenUnit χ.toHomUnits
  have : χ.toHomUnits.ker = χ.ker := by ext; exact Units.ext_iff
  rwa [this]

variable {k : Type} [Field k] {G : Type} [Group G]

public lemma ker_post (e : K →+* k) (χ : G →* K) : (e.toMonoidHom.comp χ).ker = χ.ker := by
  ext; exact (map_eq_one_iff e e.injective)

public lemma pow_post (e : K →+* k) (χ : G →* K) (n : ℕ) :
    (e.toMonoidHom.comp χ)^n = 1 ↔ χ^n = 1 := by
  simp only [MonoidHom.ext_iff, MonoidHom.pow_apply, MonoidHom.comp_apply, MonoidHom.one_apply]
  change (∀ g, e (χ g)^n = _) ↔ _
  simp only [← map_pow, map_eq_one_iff e e.injective]

public lemma descendHom (e : K →+* k) (χ : G →* k) (h : ∀ g, ∃ z, e z = χ g) :
    ∃ χ' : G →* K, e.toMonoidHom.comp χ' = χ := by
  choose f hf using h
  exact ⟨⟨⟨f, e.injective (by rw [hf,map_one,map_one])⟩,
    fun x y => show f (x*y) = f x * f y from e.injective (by rw [hf,map_mul,map_mul,hf,hf])⟩,
      MonoidHom.ext hf⟩

variable {n : ℕ} [NeZero n] {ζ : K}

public lemma descendRoot (h : IsPrimitiveRoot ζ n) (e : K →+* k) (z) (hz : z^n = 1) :
    ∃ b, e b = z := by
  obtain ⟨i,-,rfl⟩ := (h.map_of_injective e.injective).eq_pow_of_pow_eq_one hz
  exact ⟨_, map_pow e _ _⟩

public lemma kummer (h : IsPrimitiveRoot ζ n) (α : AlgClosure K) (hne : α ≠ 0)
    (a : K) (ha : α^n = algebraMap K _ a) :
    ∃ χ : AbsGal K →* K, IsOpen (χ.ker : Set (AbsGal K)) ∧ χ^n = 1 ∧
      ∀ g : AbsGal K, g α = algebraMap K _ (χ g) * α := by
  let i := algebraMap K (AlgClosure K)
  have hp (g : AbsGal K) : (g α / α)^n = 1 :=
    by rw [div_pow,div_eq_one_iff_eq (pow_ne_zero _ hne), ← map_pow,ha,g.commutes]
  choose f hf using fun g => descendRoot h i _ (hp g)
  have hh g := (eq_div_iff hne).mp (hf g) |>.symm
  let χ : AbsGal K →* K :=
    { toFun := f
      map_one' := i.injective (by rw [hf,map_one]; exact div_self hne)
      map_mul' := fun g h => i.injective <| (mul_left_inj' hne).mp <| by
        rw [← hh,map_mul, AlgEquiv.mul_apply, hh h,map_mul, hh g,
          show g (i _) = _ from g.commutes (f h), ← mul_assoc, mul_comm _ (i (f g))] }
  refine ⟨χ, ?_, MonoidHom.ext (fun g => show f g ^ n = 1 from
    i.injective (by rw [map_pow,hf,hp,map_one])), hh⟩
  have : χ.ker = MulAction.stabilizer _ α := by
    ext g; change f g = 1 ↔ g α = α
    rw [← map_eq_one_iff i i.injective, hf, div_eq_one_iff_eq hne]
  rw [this]
  exact stabilizer_isOpen_of_isIntegral (K := K) α

lemma localOpen {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [CharZero L] {ζ : L}
    (h : IsPrimitiveRoot ζ n) (χ : AbsGal L →* L)
    (ho : IsOpen (χ.ker : Set (AbsGal L))) (hp : χ^n = 1) :
    ∃ a : L, ∀ᶠ x in 𝓝 a, x ≠ 0 ∧
      ∀ α : AlgClosure L, α^n = algebraMap L _ x →
      ∀ g : AbsGal L, g α = algebraMap L _ (χ g) * α := by
  let i := algebraMap L (AlgClosure L)
  obtain ⟨β,hb,hg⟩ := eigen χ ho
  obtain ⟨a,ha⟩ : β^n ∈ Set.range i := by
    dsimp only [i]
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro g
    have hp' : χ g ^ n = 1 := DFunLike.congr_fun hp g
    rw [map_pow,hg,mul_pow, ← map_pow,hp',map_one,one_mul]
  have ha' : a ≠ 0 := (map_ne_zero i).mp (ha.symm ▸ pow_ne_zero _ hb)
  have hm : Set.range (fun x : L => x^n) ∈ 𝓝 1 := by
    have ht := (hasStrictDerivAt_pow n (1:L)).map_nhds_eq (by simp [NeZero.ne])
    rw [one_pow] at ht
    rw [← ht]
    exact range_mem_map
  refine ⟨a, ?_⟩
  have ht : Tendsto (fun x => x / a) (𝓝 a) (𝓝 1) :=
    div_self ha' ▸ tendsto_id.div_const a
  filter_upwards [eventually_ne_nhds ha', ht hm] with x hx hyr
  obtain ⟨y,hy⟩ := hyr
  have hy' : y^n * a = x := (eq_div_iff ha').mp hy
  have hβ : (i y * β)^n = i x :=
    by rw [mul_pow, ← map_pow, ← ha, ← map_mul,hy']
  have hne : i y * β ≠ 0 := fun hh =>
    ((map_ne_zero i).mpr hx) (hβ.symm.trans (by rw [hh,zero_pow (NeZero.ne n)]))
  refine ⟨hx,fun α hα g => ?_⟩
  obtain ⟨z,hz⟩ := descendRoot h i (α / (i y * β))
    (by rw [div_pow,hα,hβ,div_self ((map_ne_zero i).mpr hx)])
  rw [← (eq_div_iff hne).mp hz,map_mul,map_mul,hg]
  dsimp [i]
  rw [g.commutes,g.commutes]
  ring

lemma easyField [NumberField K] (h : IsPrimitiveRoot ζ n)
    {I : Type} [Finite I] (v : I → Place K) (hv : Function.Injective v)
    (ψ : ∀ i, AbsGal (v i).Comp →* K)
    (ho : ∀ i, IsOpen ((ψ i).ker : Set (AbsGal (v i).Comp)))
    (hp : ∀ i, (ψ i)^n = 1) :
    ∃ χ : AbsGal K →* K, IsOpen (χ.ker : Set (AbsGal K)) ∧ χ^n = 1 ∧
      ∀ i g, χ ((v i).loc.galMap g) = ψ i g := by
  rcases isEmpty_or_nonempty I with _|hi
  · exact ⟨1, by simp, by simp, isEmptyElim⟩
  let f i := (v i).loc
  choose a ha using fun i => localOpen (h.map_of_injective (f i).base.injective)
    ((f i).base.toMonoidHom.comp (ψ i))
    (by rw [ker_post]; exact ho _) ((pow_post ..).mpr (hp _))
  obtain ⟨x,hx⟩ := (Place.denseRange_pi v hv).mem_nhds
    (eventually_all.mpr (fun i => (continuous_apply i).continuousAt (x := a) (ha i)))
  have hx' : x ≠ 0 := (map_ne_zero (f hi.some).base).mp (hx hi.some).1
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgClosure K) x) (NeZero.pos n)
  have hne : α ≠ 0 := fun hh =>
    ((map_ne_zero _).mpr hx') (hα.symm.trans (by rw [hh,zero_pow (NeZero.ne n)]))
  obtain ⟨χ,hχ,hp,hg⟩ := kummer h α hne x hα
  refine ⟨χ,hχ,hp,fun i g => ?_⟩
  have h1 : g ((f i).bar α) =
      algebraMap (v i).Comp _ ((f i).base (ψ i g)) * (f i).bar α :=
    (hx i).2 _ (by rw [← map_pow,hα,(f i).commutes]; rfl) g
  rw [← (f i).bar_galMap,hg,map_mul,(f i).commutes] at h1
  exact (f i).base.injective ((algebraMap _ _).injective
    ((mul_left_inj' ((map_ne_zero (f i).bar).mpr hne)).mp h1))

public lemma easy [NumberField K] [IsAlgClosed k] [CharZero k] (h : IsPrimitiveRoot ζ n)
    {I : Type} [Finite I] (v : I → Place K) (hv : Function.Injective v)
    (ψ : ∀ i, AbsGal (v i).Comp →* k)
    (ho : ∀ i, IsOpen ((ψ i).ker : Set (AbsGal (v i).Comp)))
    (hp : ∀ i, (ψ i)^n = 1) :
    ∃ χ : AbsGal K →* k, IsOpen (χ.ker : Set (AbsGal K)) ∧ χ^n = 1 ∧
      ∀ i g, χ ((v i).loc.galMap g) = ψ i g := by
  let e := (IsAlgClosed.lift : K →ₐ[ℚ] k).toRingHom
  choose φ hφ using fun i => descendHom e (ψ i)
    (fun g => descendRoot h e _ (DFunLike.congr_fun (hp i) g))
  obtain ⟨χ,hχ,hp,hg⟩ := easyField h v hv φ
    (fun i => by rw [← ker_post e,hφ]; exact ho _)
    (fun i => by rw [← pow_post e,hφ]; exact hp _)
  refine ⟨e.toMonoidHom.comp χ, by rwa [ker_post], (pow_post ..).mpr hp, fun i g => ?_⟩
  rw [MonoidHom.comp_apply,hg, ← hφ]
  rfl

end OAI.NumberTheory.Langlands.Grunwald
