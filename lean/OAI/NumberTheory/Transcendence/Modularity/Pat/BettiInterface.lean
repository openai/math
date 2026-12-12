module

public import OAI.NumberTheory.Transcendence.Modularity.Pat.BettiWeight
public import OAI.NumberTheory.Transcendence.Modularity.Aut.LocalAdOp
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmPi
public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet

/-! # Hecke on symbols; interfaces for lifting and for Eichler

Operators on raw spaces and levels always via the adelic convention.
The full coefficient-lifting and Eichler results have separate proofs.

* `SymbolLifting`: lift across coefficient surjections after applying
  an Eisenstein-annihilating polynomial.
* `EichlerInjection`: both copies of the cusp forms into the symbols;
  explicit control of cokernel even with the full group action.
* `ParBoundary`: kernel of scalar restriction is Eisenstein.

-/

@[expose] public section
noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open GLAd

variable {R S V W : Type} [CommRing R] [CommRing S]
  [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W]

variable {H : Subgroup GLAd} {ρ : Representation R H V}
variable {p q : Primes}

/-! ## Operator stability -/

theorem isLevel_iff (f) :
    IsLevel ρ f ↔ ∀ k : H, (raw R V).ρ k f = (ρ k⁻¹).compLeft _ f :=
  ⟨fun h k => funext fun ⟨a, g⟩ => h a g k, fun h a g k => congrFun (h k) (a, g)⟩

/-- Trivial on a deeper level. -/
def TrivialOn (ρ : Representation R H V) (M : Subgroup GLAd) : Prop :=
  ∀ g ∈ M, ∃ h : g ∈ H, ρ ⟨g, h⟩ = 1

variable {M : Subgroup GLAd}

theorem TrivialOn.le (h : TrivialOn ρ M) : M ≤ H :=
  fun _ hg => (h _ hg).choose

theorem TrivialOn.eq (h : TrivialOn ρ M) (k : H) (hk : k.val ∈ M) : ρ k = 1 :=
  (h _ hk).choose_spec

theorem TrivialOn.anti (h : TrivialOn ρ M) {L} (hle : L ≤ M) : TrivialOn ρ L :=
  fun g hg => h g (hle hg)

theorem TrivialOn.congr (h : TrivialOn ρ M) {k l : H} (e : l.val⁻¹ * k.val ∈ M) :
    ρ k = ρ l := by
  calc
    _ = ρ (l * (l⁻¹ * k)) := by rw [mul_inv_cancel_left]
    _ = _ := by rw [map_mul, h.eq (l⁻¹ * k) e, mul_one]

theorem TrivialOn.fixed (h : TrivialOn ρ M) {f} (hf : IsLevel ρ f) :
    f ∈ (raw R V).Fixed M := by
  refine (Rep.mem_Fixed _).mpr fun k hk => ?_
  let l : H := ⟨k, h.le hk⟩
  rw [show k = l.val from rfl, (isLevel_iff _).mp hf, h.eq _ (M.inv_mem hk)]
  rfl

theorem trivialOn_trivial : TrivialOn (.trivial R H V) H :=
  fun _ hg => ⟨hg, rfl⟩

theorem trivialOn_cotest (t : Test R GLAd) : TrivialOn t.cotest t.ker :=
  fun _ hg => ⟨t.ker_le hg, t.cotest_ker hg⟩

theorem TrivialOn.wide (h : TrivialOn ρ M)
    (p m i) (cs) (ht : H ≤ K) (hp : ∀ g ∈ M, g p = 1) :
    TrivialOn (Pat.wide p m i cs ρ ht) M := by
  intro g hg
  let k : H := ⟨g, h.le hg⟩
  refine ⟨k.prop, LinearMap.ext fun v => ?_⟩
  rw [wide_one _ _ _ _ ρ ht (k := k) (pmat_tame p cs (hp g hg)), h.eq k hg]
  rfl

variable {J : Subgroup (GLq q)}

theorem TrivialOn.fixedAt (h : TrivialOn ρ (J.map (single q))) {f} (hf : IsLevel ρ f) :
    f ∈ fixedAt (raw R V) J :=
  fixed_le_fixedAt _ (fun _ hg => Subgroup.mem_map_of_mem _ hg) (h.fixed hf)

theorem TrivialOn.wide_single (h : TrivialOn ρ (J.map (single q)))
    (hp : p ≠ q) (m i) (cs) (ht : H ≤ K) :
    TrivialOn (Pat.wide p m i cs ρ ht) (J.map (single q)) :=
  h.wide _ _ _ _ _ (by rintro _ ⟨g, -, rfl⟩; exact Modularity.R.single_ne _ hp _)

theorem trivialOn_ww (hp : p ≠ q) (m i) (cs) (t : Test R GLAd) (ht : t.H ≤ K)
    (h : ∀ g ∈ J, single q g ∈ t.ker) :
    TrivialOn (ww p m i cs t ht) (J.map (single q)) :=
  ((trivialOn_cotest t).anti (Subgroup.map_le_iff_le_comap.mpr h)).wide_single hp m i cs ht

variable {f : Ind → V} {a : Module.End R (Ind → V)}

theorem IsCocycle.of_local (hf : IsCocycle f) (ha : a ∈ localAlg (raw R V) q) :
    IsCocycle (a f) :=
  local_mem _ ha (M := (cocycles R V).toSubmodule) (fun _ => hf.shift _)

theorem IsSymbol.of_local (hf : IsSymbol f) (ha : a ∈ localAlg (raw R V) q) :
    IsSymbol (a f) :=
  local_mem _ ha (M := (allSymbols R V).toSubmodule) (fun _ => hf.shift _)

theorem local_commutes (ha : a ∈ localAlg (raw R V) q) (t : Module.End R V) (x : Ind → V) :
    a (t.compLeft _ x) = t.compLeft _ (a x) :=
  LinearMap.congr_fun (commute_local_of (raw R V) ha (b := t.compLeft Ind) (fun _ => rfl)).eq x

theorem IsLevel.of_levelOp (hf : IsLevel ρ f) (ha : IsLevelOp (raw R V) J a)
    (h : TrivialOn ρ (J.map (single q))) (h' : ∀ g ∈ H, g q ∈ J) :
    IsLevel ρ (a f) := by
  refine (isLevel_iff _).mpr fun k => ?_
  rw [← ha.comm (h.fixedAt hf) (h' k k.prop), (isLevel_iff _).mp hf, local_commutes ha.mem]

theorem IsLevel.opT [GLq.Hecke] (hf : IsLevel ρ f) (ht : H ≤ K)
    (h : TrivialOn ρ ((GLq.K q).map (single q))) :
    IsLevel ρ (opT (raw R V) q f) :=
  hf.of_levelOp (level_opT _ q) h (fun _ hg => (mem_K _).mp (ht hg) q)

theorem IsLevel.opS (hf : IsLevel ρ f) (q) : IsLevel ρ (opS (raw R V) q f) := by
  refine (isLevel_iff _).mpr fun k => ?_
  rw [← opS_comm_ρ, (isLevel_iff _).mp hf, local_commutes (local_opS _ _)]

theorem levelOp_symbols (ha : IsLevelOp (raw R V) J a)
    (h : TrivialOn ρ (J.map (single q))) (h' : ∀ g ∈ H, g q ∈ J) (hf : f ∈ Symbols ρ) :
    a f ∈ Symbols ρ :=
  ⟨hf.1.of_local ha.mem, hf.2.of_levelOp ha h h'⟩

theorem opT_symbols [GLq.Hecke] (ht : H ≤ K)
    (h : TrivialOn ρ ((GLq.K q).map (single q))) (hf : f ∈ Symbols ρ) :
    opT (raw R V) q f ∈ Symbols ρ :=
  ⟨hf.1.of_local (local_opT _ _), hf.2.opT ht h⟩

theorem opS_symbols (q) (hf : f ∈ Symbols ρ) :
    opS (raw R V) q f ∈ Symbols ρ :=
  ⟨hf.1.of_local (local_opS _ _), hf.2.opS q⟩

theorem opT_ww [GLq.Hecke] (hp : p ≠ q) {m i} {cs : ℤ_[p] →+* R}
    {t : Test R GLAd} {ht : t.H ≤ K} (h : ∀ g ∈ GLq.K q, single q g ∈ t.ker)
    {x} (hx : x ∈ Symbols (ww p m i cs t ht)) :
    opT (raw R _) q x ∈ Symbols (ww p m i cs t ht) :=
  opT_symbols ht (trivialOn_ww hp _ _ cs t ht h) hx

theorem opT_scalar [GLq.Hecke] (ht : H ≤ K) (h : ∀ g ∈ GLq.K q, single q g ∈ H)
    {x} (hx : x ∈ Scalar H R) : opT (raw R R) q x ∈ Scalar H R :=
  opT_symbols ht (trivialOn_trivial.anti (Subgroup.map_le_iff_le_comap.mpr h)) hx

theorem comp_opT (R S : Type) [CommRing R] [CommRing S] [Module R V] [Module S W]
    {F : Type} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) (q) (x : Ind → V) :
    i ∘ (opT (raw R V) q x) = opT (raw S W) q (i ∘ x) := by
  exact map_opT (raw R V) q (raw S W)
    (AddMonoidHom.compLeft (AddMonoidHomClass.toAddMonoidHom i) Ind) x (fun _ => rfl)

theorem comp_opS (R S : Type) [CommRing R] [CommRing S] [Module R V] [Module S W]
    (i : V → W) (q) (x : Ind → V) :
    i ∘ (opS (raw R V) q x) = opS (raw S W) q (i ∘ x) := rfl

/-! ## Lifting interface

The obstruction polynomial includes eigenvalues
`q^i * (q^{m-j} + q^{j+1})`, j=0,...,m. We use explicit `aeval` with
the ordinary raw Hecke operators.
-/

def obstructionRoot (q : Primes) (m i j : ℕ) : ℕ :=
  q.val ^ i * (q.val ^ (m - j) + q.val ^ (j + 1))

open Polynomial

def obstruction (R : Type) [CommRing R] (q : Primes) (m i : ℕ) : R[X] :=
  ∏ j ∈ Finset.range (m + 1), (X - C (obstructionRoot q m i j : R))

theorem obstruction_map (σ : R →+* S) (q) (m i) :
    (obstruction R q m i).map σ = obstruction S q m i := by
  simp [obstruction, Polynomial.map_prod]

theorem obstruction_of_one {q : Primes} (h : (q.val : R) = 1) (m i) :
    obstruction R q m i = (X - C 2) ^ (m + 1) := by
  simp [obstruction, obstructionRoot, h, one_add_one_eq_two]

theorem obstruction_zero_zero (R : Type) [CommRing R] (q) :
    obstruction R q 0 0 = X - C (q.val + 1 : R) := by
  simp [obstruction, obstructionRoot, add_comm]

class SymbolLifting : Prop where
  /-- Obstruction killed by explicit polynomial. The coefficient map
  here can be any equivariant semilinear surjection. -/
  lift {R S V W : Type} [CommRing R] [CommRing S]
    [AddCommGroup V] [AddCommGroup W] [Module R V] [Module S W]
    {H : Subgroup GLAd} {p q : Primes} {m i : ℕ}
    {cs : ℤ_[p] →+* R} {τ : Representation R H V} {ht : H ≤ K}
    {ρ' : Representation S H W} {σ : R →+* S}
    {M N : ℕ}
    (hM : 3 ≤ M) (hneat : H ≤ Kp M)
    (hN : N ≠ 0) (hτ : TrivialOn τ (Kp N))
    (hp : p ≠ q) (hq : q.val ≡ 1 [MOD N])
    (u : DP.Col m V →ₛₗ[σ] W)
    (hu : ∀ k v, u (wide p m i cs τ ht k v) = ρ' k (u v))
    (hs : Function.Surjective u)
    {f} (hf : f ∈ Symbols ρ') :
    ∃ d ∈ Symbols (wide p m i cs τ ht),
      u ∘ d = aeval (opT (raw S W) q) (obstruction S q m i) f

theorem lift_ww [SymbolLifting] {m i : ℕ} {cs : ℤ_[p] →+* R} {cs' : ℤ_[p] →+* S}
    {t : Test R GLAd} {ht : t.H ≤ K} {σ : R →+* S}
    {M N : ℕ}
    (hM : 3 ≤ M) (hneat : t.H ≤ Kp M)
    (hN : N ≠ 0) (hτ : Kp N ≤ t.ker)
    (hp : p ≠ q) (hq : q.val ≡ 1 [MOD N])
    (h : σ.comp cs = cs') (hs : Function.Surjective σ)
    {x} (hx : x ∈ Symbols (ww p m i cs' (t.map σ) ht)) :
    ∃ d ∈ Symbols (ww p m i cs t ht),
      gridMap σ ∘ d = aeval (opT (raw S _) q) (obstruction S q m i) x :=
  SymbolLifting.lift hM hneat hN ((trivialOn_cotest t).anti hτ) hp hq _
    (ww_map p m i cs t ht σ h) (gridMap_surjective hs) hx

/-- Eisenstein boundary formula for scalar symbols at any level. -/
class ParBoundary : Prop where
  opT_ker {R : Type} [CommRing R] {H : Subgroup GLAd}
    {N : ℕ} (hN : N ≠ 0) (hl : Kp N ≤ H) (ht : H ≤ K)
    {q : Primes} (hq : q.val ≡ 1 [MOD N])
    (c : Scalar H R) (hc : Scalar.restrict c = 0) :
    opT (raw R R) q c.val = (q.val + 1 : R) • c.val

/-! ## Eichler interface -/

abbrev doubled (m i : ℕ) :=
  Rep.pi (fun _ : Fin 2 => A.twisted (m + 2) i)

/-- Injective intertwiner to symbols. The cokernel condition
on principal level uses q ≡ 1 (mod the level). Note the target
action includes weight, so we needn't exclude q=p in the statement. -/
structure EichlerMap (p : Primes) (m i : ℕ) where
  j : (doubled m i).Hom' (rawWeight p m i)
  inj : Function.Injective j
  symbol (f : doubled m i) : IsSymbol (j f)
  cokernel {N : ℕ} (hN : N ≠ 0)
    {q : Primes} (hq : q.val ≡ 1 [MOD N]) {c}
    (hc : IsSymbol c) (hc' : c ∈ (rawWeight p m i).Fixed (Kp N)) :
    ∃ f, j f = opT (rawWeight p m i) q c -
       ((q.val : ℂ) ^ i * (1 + q.val ^ (m + 1))) • c

class EichlerInjection : Prop where
  exists_map (p : Primes) (m i : ℕ) : Nonempty (EichlerMap p m i)

theorem rawWeight_opT {m i} (hp : p ≠ q) (x) :
    opT (rawWeight p m i) q x = opT (raw ℂ _) q x :=
  map_opT (rawWeight p m i) q (raw ℂ _) (AddMonoidHom.id _) x
    (fun _ => rawWeight_tame p m i (Modularity.R.single_ne _ hp _) x)

theorem rawWeight_opS {m i} (hp : p ≠ q) (x) :
    opS (rawWeight p m i) q x = opS (raw ℂ _) q x :=
  rawWeight_tame p m i (Modularity.R.single_ne _ hp _) x

theorem rawWeight_column_opT {m i} (hp : p ≠ q) {J : Type} (j : J)
    (x : Ind → Fin (m + 1) → J → ℂ) :
    opT (rawWeight p m i) q (fun y r => x y r j) =
      fun y r => opT (raw ℂ _) q x y r j := by
  rw [rawWeight_opT hp]
  exact (comp_opT ℂ ℂ ((LinearMap.proj (R:=ℂ) j).compLeft _) q x).symm

theorem rawWeight_column_opS {m i} (hp : p ≠ q) {J : Type} (j : J)
    (x : Ind → Fin (m + 1) → J → ℂ) :
    opS (rawWeight p m i) q (fun y r => x y r j) =
      fun y r => opS (raw ℂ _) q x y r j := by
  rw [rawWeight_opS hp]
  rfl

end OAI.NumberTheory.Transcendence.Modularity.Pat
