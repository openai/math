module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd
public import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Symbols and parabolic classes

Coordinates used in the Betti contribution to the modularity proof.

On the finite adelic group (`GLAd`), consider arrows from g to a*g,
for rational matrices a of positive determinant. A symbol is a function
on arrows, additive under composition, zero over the upper-triangular subgroup.
`Symbols` imposes in addition a level condition, possibly with coefficients.
You can think of these as modular symbols (compact support).
For intuition: a symbol records differences for pairs
of cusps. The arrow can record the difference for a cusp and
the base cusp, and change-of-reference additivity is the composition law.

`Par` gives parabolic classes, on loops only, with trivial coefficients.
Reflection of H¹: data componentwise on stabilizers.
There's a natural restriction from symbols (trivial coefficients).

These models are defined directly as submodules.
We need no cohomological comparison in the definitions.
The proofs use the literal spaces, with identification with geometric
cohomology where required supplied separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Pat

open GLQr

/-- Arrows. `(a,g)` denotes the arrow from `g` to `ad a * g`. -/
abbrev Ind := GLQr × GLAd

variable {R S V W : Type} [CommRing R] [CommRing S]
  [AddCommGroup V] [AddCommGroup W]

/-- Shift the arrows on the right. -/
def shift (x : GLAd) (f : Ind → V) : Ind → V :=
  fun y => f (y.1, y.2 * x)

structure IsCocycle (f : Ind → V) : Prop where
  mul (a b : GLQr) (g) : f (a * b, g) = f (a, ad b * g) + f (b, g)

structure IsSymbol (f : Ind → V) : Prop extends IsCocycle f where
  upper (a : GLQr) (g) : a.val 1 0 = 0 → f (a, g) = 0

def IsLevel {K : Subgroup GLAd} [Module R V] (ρ : Representation R K V)
    (f : Ind → V) : Prop :=
  ∀ a g (k : K), f (a, g * k) = ρ k⁻¹ (f (a, g))

variable {f f' : Ind → V}

namespace IsCocycle

theorem shift (hf : IsCocycle f) (x : GLAd) : IsCocycle (shift x f) where
  mul a b g := by simp [Pat.shift, hf.mul, mul_assoc]

theorem one (hf : IsCocycle f) (g) : f (1, g) = 0 := by
  simpa using hf.mul 1 1 g

theorem inv (hf : IsCocycle f) (a g) : f (a⁻¹, g) = -f (a, (ad a)⁻¹ * g) := by
  simpa [hf.one, eq_neg_iff_add_eq_zero, add_comm] using (hf.mul a a⁻¹ g).symm

theorem map (hf : IsCocycle f) {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) : IsCocycle (i ∘ f) where
  mul a b g := by simp [hf.mul]

theorem add (hf : IsCocycle f) (hf' : IsCocycle f') : IsCocycle (f + f') where
  mul a b g := by simp only [Pi.add_apply, hf.mul, hf'.mul]; rw [add_add_add_comm]

theorem smul [Module R V] (hf : IsCocycle f) (r : R) : IsCocycle (r • f) :=
  hf.map (LinearMap.lsmul R V r)

theorem zero : IsCocycle (0 : Ind → V) := ⟨by simp⟩

end IsCocycle

namespace IsSymbol

theorem shift (hf : IsSymbol f) (x : GLAd) : IsSymbol (shift x f) :=
  ⟨hf.toIsCocycle.shift _, fun a _ h => hf.upper a _ h⟩

theorem map (hf : IsSymbol f) {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) : IsSymbol (i ∘ f) :=
  ⟨hf.toIsCocycle.map i, fun _ _ h => by simp [hf.upper _ _ h]⟩

theorem add (hf : IsSymbol f) (hf' : IsSymbol f') : IsSymbol (f + f') :=
  ⟨hf.toIsCocycle.add hf'.toIsCocycle, fun _ _ h => by simp [hf.upper _ _ h, hf'.upper _ _ h]⟩

theorem smul [Module R V] (hf : IsSymbol f) (r : R) : IsSymbol (r • f) :=
  hf.map (LinearMap.lsmul R V r)

theorem zero : IsSymbol (0 : Ind → V) := ⟨.zero, fun _ _ _ => rfl⟩

end IsSymbol

variable {K L : Subgroup GLAd}

namespace IsLevel

variable [Module R V] {ρ : Representation R K V}

theorem map [Module S W] {τ : Representation S K W} (hf : IsLevel ρ f)
    {i : V → W} (hi : ∀ k v, i (ρ k v) = τ k (i v)) : IsLevel τ (i ∘ f) :=
  fun a g k => by rw [Function.comp_apply, hf, hi]; rfl

theorem add (hf : IsLevel ρ f) (hf' : IsLevel ρ f') : IsLevel ρ (f + f') :=
  fun _ _ _ => by simp [hf _ _ _, hf' _ _ _]

theorem smul (hf : IsLevel ρ f) (r : R) : IsLevel ρ (r • f) :=
  fun _ _ _ => by simp [hf _ _ _]

theorem zero : IsLevel ρ 0 :=
  fun _ _ _ => by simp

theorem shift (hf : IsLevel ρ f)
    {x : GLAd} {τ : Representation R L V}
    (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K)
    (e : ∀ k : L, ρ ⟨_, h k k.prop⟩ = τ k) :
    IsLevel τ (shift x f) := by
  intro a g k
  let j : K := ⟨_, h _ k⁻¹.property⟩
  have ej : (j⁻¹).val = x⁻¹ * k * x := by simp [j, mul_assoc]
  unfold Pat.shift
  rw [← show ρ j = τ k⁻¹ from e k⁻¹]
  simpa only [ej, mul_assoc, mul_inv_cancel_left, inv_inv] using hf a (g * x) j⁻¹

theorem trivial (hf : IsLevel (.trivial R K V) f) {k} (hk : k ∈ K) (a g) :
    f (a, g * k) = f (a, g) :=
  hf a g ⟨k, hk⟩

end IsLevel

section
variable (R V) [Module R V]

def rawAction : Representation R GLAd (Ind → V) where
  toFun x := LinearMap.funLeft R V fun y => (y.1, y.2 * x)
  map_one' := LinearMap.ext fun f => funext fun y => congrArg f (by simp)
  map_mul' x z := LinearMap.ext fun f => funext fun y => congrArg f (by simp [mul_assoc])

/-- Action on all functions, by shift. -/
abbrev raw := Rep.of (rawAction R V)

theorem raw_apply (x) (f : Ind → V) : (raw R V).ρ x f = shift x f := rfl

def cocycles : Subrepresentation (rawAction R V) where
  toSubmodule :=
    { carrier := {g | IsCocycle g}
      zero_mem' := IsCocycle.zero
      add_mem' := IsCocycle.add
      smul_mem' := fun r _ h => IsCocycle.smul h r }
  apply_mem_toSubmodule x _ h := IsCocycle.shift h x

def allSymbols : Subrepresentation (rawAction R V) where
  toSubmodule :=
    { carrier := {g | IsSymbol g}
      zero_mem' := IsSymbol.zero
      add_mem' := IsSymbol.add
      smul_mem' := fun r _ h => IsSymbol.smul h r }
  apply_mem_toSubmodule x _ h := IsSymbol.shift h x

variable {R V}

def level (ρ : Representation R K V) : Submodule R (Ind → V) where
  carrier := {g | IsLevel ρ g}
  zero_mem' := IsLevel.zero
  add_mem' := IsLevel.add
  smul_mem' := fun r _ h => IsLevel.smul h r

def Symbols (ρ : Representation R K V) : Submodule R (Ind → V) :=
  (allSymbols R V).toSubmodule ⊓ level ρ

variable {ρ : Representation R K V}

theorem mem_symbols :
    f ∈ Symbols ρ ↔ IsSymbol f ∧ IsLevel ρ f := Iff.rfl

variable [Module S W] {τ : Representation S K W}

theorem map_mem_symbols {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) (hi : ∀ k v, i (ρ k v) = τ k (i v)) (hf : f ∈ Symbols ρ) :
    i ∘ f ∈ Symbols τ :=
  ⟨IsSymbol.map hf.1 _, IsLevel.map hf.2 hi⟩

theorem map_mem_symbols_iff {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) (hi : ∀ k v, i (ρ k v) = τ k (i v)) (inj : Function.Injective i) :
    i ∘ f ∈ Symbols τ ↔ f ∈ Symbols ρ := by
  refine ⟨?_, map_mem_symbols i hi⟩
  rw [mem_symbols, mem_symbols]
  rintro ⟨hf, hlev⟩
  refine ⟨⟨⟨fun a b g => inj ?_⟩, fun a g h => inj ?_⟩, fun a g k => inj ?_⟩
  · rw [map_add]; exact hf.mul ..
  · rw [map_zero]; exact hf.upper _ _ h
  · rw [hi]; exact hlev ..

def Symbols.map {i : R →+* S} (t : V →ₛₗ[i] W) (h : ∀ k v, t (ρ k v) = τ k (t v)) :
    Symbols ρ →ₛₗ[i] Symbols τ where
  toFun c := ⟨_, map_mem_symbols t h c.prop⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add t _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => t.map_smulₛₗ ..)

end

abbrev Scalar (K : Subgroup GLAd) (R : Type) [CommRing R] : Submodule R (Ind → R) :=
  Symbols (Representation.trivial R K R)

/-! ## Loops -/

/-- Stabilizer of g modulo K. -/
def loop (K : Subgroup GLAd) (g : GLAd) : Subgroup GLQr :=
  K.comap ((MulAut.conj g).symm.toMonoidHom.comp ad)

variable {g : GLAd} {a : GLQr}

theorem mem_loop : a ∈ loop K g ↔ g⁻¹ * ad a * g ∈ K := Iff.rfl

theorem loop_shift (x : GLAd)
    (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) :
    loop L g ≤ loop K (g * x) :=
  fun _ ha => mem_loop.mpr (by simpa [mul_assoc] using h _ (mem_loop.mp ha))

theorem loop_level {k} (hk : k ∈ K) (g) :
    loop K (g * k) = loop K g := by
  ext
  simp only [mem_loop, mul_inv_rev, mul_assoc]
  rw [K.mul_mem_cancel_left (K.inv_mem hk), ← mul_assoc _ g, ← mul_assoc, K.mul_mem_cancel_right hk]

theorem conj_mem_loop (b : GLQr) :
    b * a * b⁻¹ ∈ loop K (ad b * g) ↔ a ∈ loop K g := by
  simp [mem_loop, mul_assoc]

def turn (K : Subgroup GLAd) (g : GLAd) : loop K g →* K :=
  (((MulAut.conj g).symm.toMonoidHom.comp ad).comp (loop K g).subtype).codRestrict K (fun z => z.prop)

theorem turn_val (b : loop K g) : (turn K g b).val = g⁻¹ * ad b.val * g := rfl

theorem arr_turn (b : loop K g) : ad b.val * g = g * turn K g b := by
  simp [turn_val, mul_assoc]

theorem arr_level [Module R V] (hf : IsLevel (.trivial R K V) f) {b : GLQr}
    (hb : b ∈ loop K g) (c) :
    f (c, ad b * g) = f (c, g) := by
  rw [show ad b * g = _ from arr_turn ⟨_, hb⟩]
  exact hf _ _ _

/-! ## Parabolic classes -/

/-- Parabolic data. We state the conditions on loops since off of them
the value of a representative won't matter. -/
structure ParData (K : Subgroup GLAd) (f : Ind → V) : Prop where
  mul {g : GLAd} {a b : GLQr} : a ∈ loop K g → b ∈ loop K g → f (a * b, g) = f (a, g) + f (b, g)
  level {g : GLAd} {a : GLQr} : a ∈ loop K g → ∀ k ∈ K, f (a, g * k) = f (a, g)
  conj {g : GLAd} {a : GLQr} : a ∈ loop K g → ∀ b : GLQr, f (b * a * b⁻¹, ad b * g) = f (a, g)
  upper {g : GLAd} {a : GLQr} : a ∈ loop K g → a.val 1 0 = 0 → f (a, g) = 0

structure IsPar (K : Subgroup GLAd) (f : Ind → V) : Prop extends ParData K f where
  support {g : GLAd} {a : GLQr} : a ∉ loop K g → f (a, g) = 0

theorem ParData.of_symbol [Module R V]
    (hf : IsSymbol f) (hl : IsLevel (.trivial R K V) f) :
    ParData K f where
  mul _ hb := by rw [hf.mul, arr_level hl hb]
  level _ _ hk := hl.trivial hk ..
  conj {g a} ha b := by
    have e := hf.mul (b * a * b⁻¹) b g
    rw [inv_mul_cancel_right, hf.mul, arr_level hl ha, add_comm] at e
    exact add_right_cancel e.symm
  upper _ := hf.upper _ _

theorem ParData.shift (hf : ParData K f) {x : GLAd}
    (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) :
    ParData L (shift x f) where
  mul ha hb := hf.mul (loop_shift _ h ha) (loop_shift _ h hb)
  level ha k hk := by simpa [Pat.shift, mul_assoc] using hf.level (loop_shift _ h ha) _ (h k hk)
  conj ha b := by simpa [Pat.shift, mul_assoc] using hf.conj (loop_shift _ h ha) b
  upper ha := hf.upper (loop_shift _ h ha)

namespace IsPar

theorem map (hf : IsPar K f) {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) : IsPar K (i ∘ f) where
  mul ha hb := by simp [hf.mul ha hb]
  level ha _ hk := congrArg i (hf.level ha _ hk)
  conj ha b := congrArg i (hf.conj ha b)
  upper ha u := by simp [hf.upper ha u]
  support ha := by simp [hf.support ha]

theorem of_injective {F : Type*} [FunLike F V W] [AddMonoidHomClass F V W]
    (i : F) (inj : Function.Injective i) (hf : IsPar K (i ∘ f)) :
    IsPar K f where
  mul ha hb := inj (by rw [map_add]; exact hf.mul ha hb)
  level ha _ hk := inj (hf.level ha _ hk)
  conj ha b := inj (hf.conj ha b)
  upper ha u := inj (by rw [map_zero]; exact hf.upper ha u)
  support ha := inj (by rw [map_zero]; exact hf.support ha)

theorem add (hf : IsPar K f) (hf' : IsPar K f') : IsPar K (f + f') where
  mul ha hb := by simp only [Pi.add_apply, hf.mul ha hb, hf'.mul ha hb]; rw [add_add_add_comm]
  level ha _ hk := by rw [Pi.add_apply, hf.level ha _ hk, hf'.level ha _ hk]; rfl
  conj ha b := by rw [Pi.add_apply, hf.conj ha, hf'.conj ha]; rfl
  upper ha u := by simp [hf.upper ha u, hf'.upper ha u]
  support ha := by simp [hf.support ha, hf'.support ha]

theorem zero : IsPar K (0 : Ind → V) where
  mul _ _ := (zero_add 0).symm
  level _ _ _ := rfl
  conj _ _ := rfl
  upper _ _ := rfl
  support _ := rfl

end IsPar

def Par (K : Subgroup GLAd) (R : Type) [CommRing R] : Submodule R (Ind → R) where
  carrier := {z | IsPar K z}
  zero_mem' := IsPar.zero
  add_mem' := IsPar.add
  smul_mem' := fun r _ h => IsPar.map h (LinearMap.lsmul R R r)

namespace Par

theorem ext {c d : Par K R}
    (h : ∀ g, ∀ a ∈ loop K g, c.val (a, g) = d.val (a, g)) : c = d := by
  ext ⟨a, g⟩
  by_cases ha : a ∈ loop K g
  · exact h g a ha
  · rw [c.prop.support ha, d.prop.support ha]

/-- Make a class by trimming arbitrary values off loops. -/
def make {c : Ind → R} (h : ParData K c) : Par K R := by
  classical
  refine ⟨fun y => if y.1 ∈ loop K y.2 then c y else 0, ?_⟩
  exact {
    mul := fun ha hb => by simpa [ha, hb, (loop _ _).mul_mem ha hb] using h.mul ha hb
    level := fun ha k hk => by simpa [ha, loop_level hk] using h.level ha k hk
    conj := fun ha b => by simpa [ha, conj_mem_loop] using h.conj ha b
    upper := fun ha u => by simpa [ha] using h.upper ha u
    support := fun ha => ite_eq_right ha }

theorem make_apply {c : Ind → R} (h : ParData K c) (ha : a ∈ loop K g) :
    (make h).val (a, g) = c (a, g) := by
  classical
  exact ite_eq_left ha

def map (i : R →+* S) : Par K R →ₛₗ[i] Par K S where
  toFun c := ⟨_, c.prop.map i⟩
  map_add' _ _ := Subtype.ext (funext fun _ => map_add i _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ => map_mul i _ _)

theorem map_apply (i : R →+* S) (c : Par K R) (y) :
    (map i c).val y = i (c.val y) := rfl

theorem map_injective (i : R →+* S) (hi : Function.Injective i) :
    Function.Injective (map (K := K) i) :=
  fun _ _ e => Subtype.ext <| funext fun _ => hi (congrFun (congrArg Subtype.val e) _)

/-- Assemble a linear map into parabolic classes by specifying the coordinates up to restriction. -/
def lift [Module R V] (t : V →ₗ[R] (Ind → R)) (h : ∀ v, ParData K (t v)) :
    V →ₗ[R] Par K R where
  toFun v := make (h v)
  map_add' _ _ := ext fun _ _ ha => by
    rw [make_apply _ ha, map_add, Submodule.coe_add, Pi.add_apply, Pi.add_apply,
      make_apply _ ha, make_apply _ ha]
  map_smul' _ _ := ext fun _ _ ha => by
    rw [make_apply _ ha, map_smul, Submodule.coe_smul_of_tower, Pi.smul_apply, Pi.smul_apply,
      make_apply _ ha]; rfl

theorem lift_apply [Module R V] (t : V →ₗ[R] (Ind → R)) (h : ∀ v, ParData K (t v))
    (v : V) (ha : a ∈ loop K g) : (lift t h v).val (a, g) = t v (a, g) := make_apply (h v) ha

/-- Right shift and level change on parabolic data. -/
def pull (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) : Par K R →ₗ[R] Par L R :=
  lift ((rawAction R R x).comp (Par K R).subtype)
    (fun c => c.prop.toParData.shift h)

theorem pull_apply (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K)
    (c : Par K R) (ha : a ∈ loop L g) :
    (pull x h c).val (a, g) = c.val (a, g * x) := make_apply (c.prop.toParData.shift h) ha

theorem map_pull (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K)
    (i : R →+* S) (c : Par K R) :
    map i (pull x h c) = pull x h (map i c) :=
  ext fun _ _ ha => by rw [map_apply, pull_apply _ _ _ ha, pull_apply _ _ _ ha, map_apply]

theorem pull_pull {M : Subgroup GLAd}
    (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) (y : GLAd) (j : ∀ k ∈ M, y⁻¹ * k * y ∈ L)
    (c : Par K R) :
    pull y j (pull x h c) = pull (K := K) (L := M) (y * x)
      (fun k hk => by simpa [mul_assoc] using h _ (j k hk)) c :=
  ext fun _ _ ha => by
    rw [pull_apply _ _ _ ha, pull_apply _ _ _ (loop_shift _ j ha), pull_apply _ _ _ ha, mul_assoc]

theorem pull_level {k} (hk : k ∈ K) (c : Par K R) :
    pull (L := K) k
      (fun _ h => K.mul_mem (K.mul_mem (K.inv_mem hk) h) hk) c = c :=
  ext fun _ _ ha => by rw [pull_apply _ _ _ ha, c.prop.level ha _ hk]

end Par

namespace Scalar

def restrict : Scalar K R →ₗ[R] Par K R :=
  Par.lift (Scalar K R).subtype (fun c => ParData.of_symbol c.prop.1 c.prop.2)

theorem restrict_apply (c : Scalar K R) (ha : a ∈ loop K g) :
    (restrict c).val (a, g) = c.val (a, g) :=
  Par.make_apply (ParData.of_symbol c.prop.1 c.prop.2) ha

def pull (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) :
    Scalar K R →ₗ[R] Scalar L R :=
  ((rawAction R R x).comp (Scalar K R).subtype).codRestrict (Scalar L R)
    fun c => ⟨c.prop.1.shift x, c.prop.2.shift h (fun _ => rfl)⟩

theorem pull_val (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) (c : Scalar K R) :
    (pull x h c).val = shift x c.val := rfl

def map (i : R →+* S) : Scalar K R →ₛₗ[i] Scalar K S :=
  Symbols.map i.toSemilinearMap (fun _ _ => rfl)

theorem map_apply (i : R →+* S) (c : Scalar K R) (y : Ind) :
    (map i c).val y = i (c.val y) := rfl

theorem restrict_pull (x : GLAd) (h : ∀ k ∈ L, x⁻¹ * k * x ∈ K) (c : Scalar K R) :
    restrict (pull x h c) = Par.pull x h (restrict c) :=
  Par.ext fun _ _ ha => by
    rw [restrict_apply _ ha, Par.pull_apply _ _ _ ha,
      restrict_apply _ (loop_shift _ h ha)]; rfl

theorem restrict_map (i : R →+* S) (c : Scalar K R) :
    restrict (map i c) = Par.map i (restrict c) :=
  Par.ext fun _ _ ha => by rw [restrict_apply _ ha, Par.map_apply, restrict_apply _ ha]; rfl

end Scalar

end OAI.NumberTheory.Transcendence.Modularity.Pat
