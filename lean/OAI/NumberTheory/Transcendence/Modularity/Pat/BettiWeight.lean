module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiSymbols
public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiDivided
public import OAI.NumberTheory.Transcendence.Modularity.Aut.GReduction
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTest
public import OAI.NumberTheory.Transcendence.Modularity.CScalar

/-! # Weights and tests

Symbol coefficient convention `ww`: a weight tensor the contragredient
of a test. The weight matrix on a level subgroup of K arises from
the p-component and a structure map out of ℤp.

Over ℂ via ιp the weight matrix action extends globally on GLAd.
`rawWeight` conjugates raw shift action by a weight multiplier.
Thus one can test rawWeight against a test; we get exactly
the level condition with ww coefficients.
-/

@[expose] public section
noncomputable section

open Matrix
open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity

variable {R S : Type} [CommRing R] [CommRing S]

namespace Test

variable {G : Type} [Group G] [TopologicalSpace G]

/-- Contragredient test in coordinates. -/
def cotest (t : Test R G) : Representation R t.H (t.IX → R) where
  toFun g := (t.ρ g⁻¹).vecMulLinear
  map_one' := by ext; simp
  map_mul' g h := by
    refine LinearMap.ext fun v => ?_
    simp

theorem cotest_apply (t : Test R G) (g) (x) :
    t.cotest g x = x ᵥ* t.ρ g⁻¹ := rfl

theorem cotest_inv_apply (t : Test R G) (g) (x) (i) :
    t.cotest g⁻¹ x i = ∑ j, t.ρ g j i * x j := by
  rw [cotest_apply, inv_inv]
  exact dotProduct_comm _ _

theorem dot_cotest (t : Test R G) (g) (x y) :
    (t.cotest g x) ⬝ᵥ y = x ⬝ᵥ (t.rep.ρ g⁻¹ y) := by
  rw [cotest_apply, rep_ρ_apply, dotProduct_mulVec]

theorem cotest_map (t : Test R G) (σ : R →+* S) (g : t.H) (x) :
    σ ∘ (t.cotest g x) = (t.map σ).cotest g (σ ∘ x) :=
  funext (σ.map_vecMul (t.ρ g⁻¹) x)

theorem cotest_ker (t : Test R G) {g : t.H} (h : g.val ∈ t.ker) :
    t.cotest g = 1 := by
  have e : t.ρ g⁻¹ = 1 := (t.mem_ker.mp (t.ker.inv_mem h)).choose_spec
  exact LinearMap.ext fun x => by simp [cotest_apply, e]

end Test

namespace Pat

open scoped CScalar
open DP

variable (p : Primes) (m i : ℕ)

def zmat : GLAd.K →* Mat ℤ_[p] :=
  (Units.coeHom _).comp ((GLq.integral p).toMonoidHom.comp (GLAd.comp p))

@[simp]
theorem zmat_entry (k) (i j) :
    (zmat p k i j : ℚ_[p]) = k.val p i j := by
  rw [show zmat p k i j = GLq.integral p (GLAd.comp p k) i j from rfl,
    GLq.coe_integral_apply, GLAd.val_comp]

variable (cs : ℤ_[p] →+* R)

def pmat : GLAd.K →* Mat R :=
  cs.mapMatrix.toMonoidHom.comp (zmat p)

theorem pmat_apply (k) : pmat p cs k = (zmat p k).map cs := rfl

theorem pmat_congr {k l : GLAd.K} (h : k.val p = l.val p) :
    pmat p cs k = pmat p cs l := by
  have e : zmat p k = zmat p l := by
    refine Matrix.ext fun i j => Subtype.ext ?_
    rw [zmat_entry, zmat_entry, h]
  rw [pmat_apply, pmat_apply, e]

theorem pmat_tame {k : GLAd.K} (h : k.val p = 1) :
    pmat p cs k = 1 :=
  (pmat_congr p cs (l := 1) h).trans (map_one _)

theorem pmat_map {cs' : ℤ_[p] →+* S} (σ : R →+* S) (h : σ.comp cs = cs') (k) :
    (pmat p cs k).map σ = pmat p cs' k := by
  subst cs'
  rfl

theorem pmat_localKp {n : ℕ} (hz : (p.val : R) ^ n = 0)
    {k : GLAd.K} (hk : k.val p ∈ GLq.Kp p n) :
    pmat p cs k = 1 := by
  have h : GLq.red p n (GLAd.comp p k) = GLq.red p n (GLAd.comp p 1) := by
    simpa [GLq.mem_Kp_red] using (GLq.mem_Kp_red p n (GLAd.comp p k)).mp (by simpa)
  rw [← map_one (pmat p cs), pmat_apply, pmat_apply]
  ext i j
  have t : zmat p k i j - zmat p 1 i j ∈ RingHom.ker (PadicInt.toZModPow n) := by
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    simpa only [GLq.red_apply] using! congrArg (fun u : Matrix.GeneralLinearGroup _ _ => u i j) h
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at t
  obtain ⟨a, ha⟩ := t
  rw [Matrix.map_apply, Matrix.map_apply, ← sub_eq_zero, ← map_sub, ha, map_mul, map_pow,
    map_natCast, hz, zero_mul]

theorem pmat_Kp {n : ℕ} (hz : (p.val : R) ^ n = 0)
    {k : GLAd.K} (hk : k.val ∈ GLAd.Kp (p.val ^ n)) :
    pmat p cs k = 1 :=
  pmat_localKp p cs hz
    (by simpa only [Nat.factorization_pow_self p.prop] using (GLAd.mem_Kp _ _).mp hk p)

def cmat : GLAd →* Mat ℂ :=
  (algebraMap ℚ_[p] ℂ).mapMatrix.toMonoidHom.comp
    ((Units.coeHom _).comp (Modularity.R.eval GLq.K p))

theorem cmat_apply (g) :
    cmat p g = (g p).val.map (algebraMap ℚ_[p] ℂ) := by
  simp [cmat]

theorem cmat_K (k : GLAd.K) :
    cmat p k = pmat p (algebraMap ℤ_[p] ℂ) k := by
  rw [cmat_apply, pmat_apply]
  ext i j
  rw [Matrix.map_apply, Matrix.map_apply, ← zmat_entry]
  rfl

theorem cmat_tame {g} (h : g p = 1) : cmat p g = 1 := by
  rw [cmat_apply, h, Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem cmat_ad (a : GLQr) :
    cmat p (GLQr.ad a) = a.val.val.map (algebraMap ℚ ℂ) := by
  rw [cmat_apply, GLQr.ad_eq, GLAd.rat_apply]
  ext
  simp

variable {H : Subgroup GLAd}
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W]

section Wide

/-- Generic weight-twisted coefficients. -/
def wide (p : Primes) (m i : ℕ) (cs : ℤ_[p] →+* R)
    (τ : Representation R H V) (ht : H ≤ GLAd.K) :
    Representation R H (Col m V) :=
  tensor m i ((pmat p cs).comp (Subgroup.inclusion ht)) τ

variable (τ : Representation R H V) (ht : H ≤ GLAd.K)

theorem wide_apply (k) (c) :
    wide p m i cs τ ht k c = linear R V m i (pmat p cs (Subgroup.inclusion ht k)) (τ k ∘ c) :=
  rfl

theorem wide_one {k} (h : pmat p cs (Subgroup.inclusion ht k) = 1) (c) :
    wide p m i cs τ ht k c = τ k ∘ c := by
  rw [wide_apply, h, map_one, Module.End.one_apply]

theorem wide_map {cs' : ℤ_[p] →+* S} (τ' : Representation S H W)
    {σ : R →+* S} (h : σ.comp cs = cs')
    (f : V →ₛₗ[σ] W) (k) (hf : ∀ v, f (τ k v) = τ' k (f v)) (c) :
    f ∘ (wide p m i cs τ ht k c) = wide p m i cs' τ' ht k (f ∘ c) := by
  unfold wide
  symm
  apply tensor_map
  · exact pmat_map p cs σ h _
  · exact hf

end Wide

def compV {σ : R →+* S} (f : V →ₛₗ[σ] W) (I : Type) :
    (I → V) →ₛₗ[σ] (I → W) where
  toFun := (f ∘ ·)
  map_add' _ _ := funext fun _ => map_add f _ _
  map_smul' _ _ := funext fun _ => f.map_smulₛₗ ..

theorem compV_apply {σ : R →+* S} (f : V →ₛₗ[σ] W) (I) (x) :
    compV f I x = f ∘ x := rfl

theorem compV_injective {σ : R →+* S} {f : V →ₛₗ[σ] W} (h : Function.Injective f) (I) :
    Function.Injective (compV f I) := fun _ _ e => funext fun j => h (congrFun e j)

theorem compV_surjective {σ : R →+* S} {f : V →ₛₗ[σ] W} (h : Function.Surjective f) (I) :
    Function.Surjective (compV f I) := fun y => by
  choose x hx using fun j => h (y j)
  exact ⟨x, funext hx⟩

/-! ## Test coefficients -/

section WW

variable (t : Test R GLAd) (ht : t.H ≤ GLAd.K)

/-- Weight times a dual test. -/
def ww : Representation R t.H (Fin (m + 1) → t.IX → R) :=
  wide p m i cs t.cotest ht

theorem ww_apply (g) (c) :
    ww p m i cs t ht g c =
      linear R (t.IX → R) m i (pmat p cs (Subgroup.inclusion ht g)) (t.cotest g ∘ c) := rfl

theorem ww_zero_zero (g) (c) :
    ww p 0 0 cs t ht g c = t.cotest g ∘ c := by
  rw [ww_apply, linear_zero, pow_zero, one_smul]

theorem ww_one {g} (h : pmat p cs (Subgroup.inclusion ht g) = 1) (c) :
    ww p m i cs t ht g c = t.cotest g ∘ c := by rw [ww_apply, h, map_one]; rfl

theorem ww_tame {g : t.H} (h : g.val p = 1) (c) :
    ww p m i cs t ht g c = t.cotest g ∘ c :=
  ww_one p m i cs t ht (pmat_tame p cs h) _

theorem ww_tame_ker {g : t.H} (h : g.val p = 1) (hg : g.val ∈ t.ker) :
    ww p m i cs t ht g = 1 :=
  LinearMap.ext fun c => by rw [ww_tame _ _ _ _ _ _ h, t.cotest_ker hg]; rfl

theorem ww_localKp {n : ℕ} (hz : (p.val : R) ^ n = 0) {g : t.H} (h : g.val p ∈ GLq.Kp p n) (c) :
    ww p m i cs t ht g c = t.cotest g ∘ c := ww_one p m i cs t ht (pmat_localKp p cs hz h) _

theorem ww_Kp {n : ℕ} (hz : (p.val : R) ^ n = 0)
    {g : t.H} (h : g.val ∈ GLAd.Kp (p.val ^ n)) (c) :
    ww p m i cs t ht g c = t.cotest g ∘ c :=
  ww_one p m i cs t ht (pmat_Kp p cs hz h) _

theorem ww_congr {g h : t.H} (hp : g.val p = h.val p) (htest : t.ρ g = t.ρ h) :
    ww p m i cs t ht g = ww p m i cs t ht h := by
  have hc : t.cotest g = t.cotest h := by
    have e : t.ρ g⁻¹ = t.ρ h⁻¹ :=
      left_inv_eq_right_inv (a := t.ρ g)
        (by rw [← map_mul, inv_mul_cancel, map_one])
        (by rw [htest, ← map_mul, mul_inv_cancel, map_one])
    exact LinearMap.ext fun _ => by rw [t.cotest_apply, t.cotest_apply, e]
  exact LinearMap.ext fun _ => by
    rw [ww_apply, ww_apply, hc, pmat_congr p cs (l := Subgroup.inclusion ht h) hp]

/-- Entrywise map. -/
def gridMap {a b : Type} (σ : R →+* S) :
    (a → b → R) →ₛₗ[σ] (a → b → S) :=
  compV (compV σ.toSemilinearMap _) _

theorem gridMap_apply {a b : Type} (σ : R →+* S) (x : a → b → R) (u v) :
    gridMap σ x u v = σ (x u v) := rfl

theorem gridMap_injective {a b : Type} {σ : R →+* S} (hσ : Function.Injective σ) :
    Function.Injective (gridMap (a := a) (b := b) σ) :=
  compV_injective (compV_injective hσ _) _

theorem gridMap_surjective {a b : Type} {σ : R →+* S} (hσ : Function.Surjective σ) :
    Function.Surjective (gridMap (a := a) (b := b) σ) :=
  compV_surjective (compV_surjective hσ _) _

variable {cs' : ℤ_[p] →+* S} (σ : R →+* S)

theorem ww_map (h : σ.comp cs = cs') (g : t.H) (c) :
    gridMap σ (ww p m i cs t ht g c) = ww p m i cs' (t.map σ) ht g (gridMap σ c) :=
  wide_map p m i cs t.cotest ht (t.map σ).cotest h (compV σ.toSemilinearMap _) g
    (fun v => t.cotest_map σ g v) c

theorem ww_map_symbols (h : σ.comp cs = cs') {f}
    (hf : f ∈ Symbols (ww p m i cs t ht)) :
    gridMap σ ∘ f ∈ Symbols (ww p m i cs' (t.map σ) ht) :=
  map_mem_symbols _ (ww_map p m i cs t ht σ h) hf

theorem ww_map_symbols_iff (h : σ.comp cs = cs') (hσ : Function.Injective σ) {f} :
    gridMap σ ∘ f ∈ Symbols (ww p m i cs' (t.map σ) ht) ↔ f ∈ Symbols (ww p m i cs t ht) :=
  map_mem_symbols_iff _ (ww_map p m i cs t ht σ h) (gridMap_injective hσ)

end WW

/-! ## Global action over ℂ -/

/-- Weight representation over ℂ, via the p-component. -/
def weight : Representation ℂ GLAd (Col m ℂ) :=
  (linear ℂ ℂ m i).comp (cmat p)

theorem weight_apply (g) (v) :
    weight p m i g v = wt ℂ m i (cmat p g) *ᵥ v := rfl

theorem weight_tame {g} (h : g p = 1) :
    weight p m i g = 1 := by
  unfold weight
  rw [MonoidHom.comp_apply, cmat_tame p h, map_one]

def rawWeightAction : Representation ℂ GLAd (Ind → Col m ℂ) where
  toFun g := ((weight p m i g).compLeft _).comp (rawAction ℂ _ g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul]; rfl

/-- Twisted action on the full function space. -/
abbrev rawWeight := Rep.of (rawWeightAction p m i)

theorem rawWeight_apply (g) (f) :
    (rawWeight p m i).ρ g f = weight p m i g ∘ shift g f := rfl

theorem rawWeight_tame {g} (h : g p = 1) (f) :
    (rawWeight p m i).ρ g f = shift g f := by
  rw [rawWeight_apply, weight_tame _ _ _ h]; rfl

theorem IsSymbol.weight {f} (hf : IsSymbol f) (g) :
    IsSymbol ((rawWeight p m i).ρ g f) := (hf.shift g).map (Pat.weight p m i g)

theorem weight_eq (g) (x y) :
    weight p m i g x = y ↔ x = weight p m i g⁻¹ y :=
  ⟨fun h => by rw [← h, Representation.inv_self_apply],
    fun h => by rw [h, Representation.self_inv_apply]⟩

theorem isLevel_weight_iff (f) :
    IsLevel ((weight p m i).comp H.subtype) f ↔ f ∈ (rawWeight p m i).Fixed H := by
  rw [Rep.mem_Fixed]
  refine ⟨fun h k hk => funext fun ⟨a, g⟩ => (weight_eq ..).mpr (h a g ⟨k, hk⟩), ?_⟩
  intro h a g k
  exact (weight_eq p m i k.val _ _).mp (congrFun (h k k.prop) (a, g))

variable (t : Test ℂ GLAd) (ht : t.H ≤ GLAd.K)

/-- Reading the inverse action in column j of the array of coefficients. -/
theorem ww_column (g : t.H) (c) (j) :
    (fun r => ww p m i (algebraMap ℤ_[p] ℂ) t ht g⁻¹ c r j) =
      weight p m i g.val⁻¹ (∑ l, t.ρ g l j • fun r => c r l) := by
  rw [ww_apply, ← cmat_K]
  change (LinearMap.proj (R := ℂ) j) ∘ linear _ _ _ _ _ _ = _
  rw [← linear_comm]
  apply congrArg (weight p m i g.val⁻¹)
  ext
  simp [Test.cotest_inv_apply]

theorem isLevel_ww_iff (f) :
    IsLevel (ww p m i (algebraMap ℤ_[p] ℂ) t ht) f ↔
      t.AreColumns (rawWeight p m i) (fun j y r => f y r j) := by
  change _ ↔ ∀ (k : t.H) j, weight p m i k ∘ shift k (fun y r => f y r j) =
    ∑ l, t.ρ k l j • (fun y r => f y r l)
  simp only [funext_iff (α := Ind), Function.comp_apply, shift,
    Finset.sum_apply, Pi.smul_apply, weight_eq, ← ww_column p m i t ht]
  exact ⟨fun h k j x => by rw [h], fun h a g k =>
    funext fun r => funext fun j => congrFun (h k j (a, g)) r⟩

theorem isSymbol_columns_iff {I J : Type} {M : Type} [AddCommGroup M] (f : Ind → I → J → M) :
    IsSymbol f ↔ ∀ j, IsSymbol (fun y r => f y r j) := by
  refine ⟨fun h j => ⟨⟨fun a b g => ?_⟩, fun a g ha => ?_⟩, fun h =>
    ⟨⟨fun a b g => funext fun r => funext fun j => congrFun ((h j).mul a b g) r⟩,
      fun a g ha => funext fun r => funext fun j => congrFun ((h j).upper a g ha) r⟩⟩
  · rw [h.mul]; rfl
  · rw [h.upper a g ha]; rfl

theorem mem_ww_iff (f) :
    f ∈ Symbols (ww p m i (algebraMap ℤ_[p] ℂ) t ht) ↔
      (∀ j, IsSymbol (fun y r => f y r j)) ∧
      t.AreColumns (rawWeight p m i) (fun j y r => f y r j) := by
  rw [mem_symbols, isSymbol_columns_iff, isLevel_ww_iff]

theorem ww_matrix (u : Test R GLAd) (hu : u.H ≤ GLAd.K) (g) (c) :
    Matrix.of (ww p m i cs u hu g c) =
      wt R m i (pmat p cs (Subgroup.inclusion hu g)) * (Matrix.of c * u.ρ g⁻¹) := by
  rw [ww_apply]
  ext
  rw [of_apply, linear_apply, Finset.sum_apply]
  rfl

end Pat
end OAI.NumberTheory.Transcendence.Modularity
