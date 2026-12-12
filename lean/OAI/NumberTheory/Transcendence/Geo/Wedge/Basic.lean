module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers: auxiliary API

We use Mathlib's exterior powers `⋀[R]^n M` behind a semireducible
wrapper `Wedge R n M`, to reduce the cost of typeclass inference
and kernel checking. We re-export basic API; see `Wedge.wedge` for
the generator map (named `ιMulti` in Mathlib).

We additionally give
* `Wedge.induction` and `Wedge.ext` (also for semilinear maps),
* `Wedge.congr` and semilinear variants of `map` and `lift`,
* `Wedge.mul`: the wedge product as a bilinear map, with flexible indices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

def Wedge (R : Type*) [CommRing R] (n : ℕ) (M : Type*) [AddCommGroup M] [Module R M] :=
  ↥(⋀[R]^n M)

namespace Wedge

variable {R : Type*} [CommRing R]
  {M : Type*} [AddCommGroup M] [Module R M]
  {N : Type*} [AddCommGroup N] [Module R N]
  {S : Type*} [CommRing S] {σ : R →+* S}
  {P : Type*} [AddCommGroup P] [Module S P]
  {Q : Type*} [AddCommGroup Q] [Module S Q]
  {a b n : ℕ}

instance : AddCommGroup (Wedge R n M) :=
  inferInstanceAs (AddCommGroup (⋀[R]^n M))

instance : Module R (Wedge R n M) :=
  inferInstanceAs (Module R (⋀[R]^n M))

variable (R M) in
def equiv (n : ℕ) : Wedge R n M ≃ₗ[R] ⋀[R]^n M :=
  LinearEquiv.refl _ _

variable (R) in
def wedge (n : ℕ) : M [⋀^Fin n]→ₗ[R] Wedge R n M :=
  exteriorPower.ιMulti R n

@[simp] lemma equiv_wedge (v : Fin n → M) :
    equiv R M n (wedge R n v) = exteriorPower.ιMulti R n v := rfl

@[simp] lemma equiv_symm_ιMulti (v : Fin n → M) :
    (equiv R M n).symm (exteriorPower.ιMulti R n v) = wedge R n v := rfl

variable (R M) in
lemma wedge_span (n : ℕ) :
    Submodule.span R (Set.range (wedge R n (M := M))) = ⊤ :=
  exteriorPower.ιMulti_span R n M

def liftEquiv : (M [⋀^Fin n]→ₗ[R] N) ≃ₗ[R] (Wedge R n M →ₗ[R] N) :=
  exteriorPower.alternatingMapLinearEquiv

def lift (f : M [⋀^Fin n]→ₗ[R] N) : Wedge R n M →ₗ[R] N :=
  liftEquiv f

@[simp] lemma lift_wedge (f : M [⋀^Fin n]→ₗ[R] N) (v : Fin n → M) :
    lift f (wedge R n v) = f v :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti f v

def map (n : ℕ) (f : M →ₗ[R] N) : Wedge R n M →ₗ[R] Wedge R n N :=
  exteriorPower.map n f

@[simp] lemma map_wedge (f : M →ₗ[R] N) (v : Fin n → M) :
    map n f (wedge R n v) = wedge R n (f ∘ v) :=
  exteriorPower.map_apply_ιMulti ..

@[simp] lemma map_id : map n (LinearMap.id : M →ₗ[R] M) = LinearMap.id :=
  exteriorPower.map_id

lemma map_comp {L : Type*} [AddCommGroup L] [Module R L]
    (g : N →ₗ[R] L) (f : M →ₗ[R] N) :
    map n (g.comp f) = (map n g).comp (map n f) :=
  exteriorPower.map_comp f g

@[elab_as_elim]
lemma induction (motive : Wedge R n M → Prop)
    (zero : motive 0)
    (ι : ∀ v, motive (wedge R n v))
    (add : ∀ x y, motive x → motive y → motive (x + y))
    (smul : ∀ (c : R) x, motive x → motive (c • x))
    (x : Wedge R n M) : motive x := by
  have : x ∈ Submodule.span R (Set.range (wedge R n)) := by
    rw [wedge_span]
    trivial
  induction this using Submodule.span_induction with
  | zero => exact zero
  | mem _ h => obtain ⟨v, rfl⟩ := h; exact ι _
  | add _ _ _ _ a b => exact add _ _ a b
  | smul _ _ _ a => exact smul _ _ a

lemma ext {f g : Wedge R n M →ₛₗ[σ] P}
    (h : ∀ v, f (wedge R n v) = g (wedge R n v)) :
    f = g := by
  apply LinearMap.ext
  intro x
  induction x using Wedge.induction with
  | zero => rw [map_zero, map_zero]
  | ι => exact h _
  | add _ _ a b => rw [map_add, map_add, a, b]
  | smul _ _ a => rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, a]

def congr (n : ℕ) (e : M ≃ₗ[R] N) : Wedge R n M ≃ₗ[R] Wedge R n N :=
  LinearEquiv.ofLinearMap (map n e.toLinearMap) (map n e.symm.toLinearMap)
    (by rw [← map_comp]; simp [map_id])
    (by rw [← map_comp]; simp [map_id])

@[simp] lemma congr_symm (e : M ≃ₗ[R] N) : (congr n e).symm = congr n e.symm := rfl
@[simp] lemma congr_toLinearMap (e : M ≃ₗ[R] N) :
    (congr n e).toLinearMap = map n e.toLinearMap := rfl
lemma congr_apply (e : M ≃ₗ[R] N) (x : Wedge R n M) :
    congr n e x = map n e.toLinearMap x := rfl
@[simp] lemma congr_wedge (e : M ≃ₗ[R] N) (v : Fin n → M) :
    congr n e (wedge R n v) = wedge R n (e ∘ v) :=
  map_wedge ..

section

variable (f : M →ₛₗ[σ] P) (g : P [⋀^Fin n]→ₗ[S] Q)

theorem exists_liftComp :
    ∃ u : Wedge R n M →ₛₗ[σ] Q, ∀ v, u (wedge R n v) = g (f ∘ v) := by
  let := Module.compHom Q σ
  let h : M [⋀^Fin n]→ₗ[R] Q := {
    toFun v := g (f ∘ v)
    map_update_add' _ _ _ _ := by
      simp [Function.comp_update, AlternatingMap.map_update_add]
    map_update_smul' _ _ _ _ := by
      rw [Function.comp_update, Function.comp_update, LinearMap.map_smulₛₗ,
        AlternatingMap.map_update_smul]; rfl
    map_eq_zero_of_eq' v _ _ e ne := g.map_eq_zero_of_eq (f ∘ v) (congrArg f e) ne }
  let l := lift h
  exact ⟨{ toFun := l, map_add' := map_add l, map_smul' := l.map_smul },
    lift_wedge h⟩

def liftComp : Wedge R n M →ₛₗ[σ] Q :=
  (exists_liftComp f g).choose

@[simp] lemma liftComp_wedge (v : Fin n → M) :
    liftComp f g (wedge R n v) = g (f ∘ v) :=
  (exists_liftComp f g).choose_spec v

end

def mapₛₗ (n : ℕ) (f : M →ₛₗ[σ] P) : Wedge R n M →ₛₗ[σ] Wedge S n P :=
  liftComp f (wedge S n)

@[simp] lemma mapₛₗ_wedge (f : M →ₛₗ[σ] P) (v : Fin n → M) :
    mapₛₗ n f (wedge R n v) = wedge S n (f ∘ v) :=
  liftComp_wedge ..

lemma mapₛₗ_eq_map (f : M →ₗ[R] N) :
    mapₛₗ n f = map n f :=
  ext fun v ↦ (mapₛₗ_wedge f v).trans (map_wedge ..).symm

def val : Wedge R n M →ₗ[R] ExteriorAlgebra R M :=
  (⋀[R]^n M).subtype

lemma val_injective : Function.Injective (val (R := R) (M := M) (n := n)) :=
  fun _ _ ↦ Subtype.ext

lemma val_mem (x : Wedge R n M) : val x ∈ ⋀[R]^n M := x.prop

@[simp] lemma val_wedge (v : Fin n → M) :
    val (wedge R n v) = ExteriorAlgebra.ιMulti R n v := rfl

def mul (h : a + b = n) : Wedge R a M →ₗ[R] Wedge R b M →ₗ[R] Wedge R n M :=
  LinearMap.mk₂ _ (fun x y ↦ ⟨val x * val y, by
    rw [← h, ExteriorAlgebra.exteriorPower, pow_add]
    exact Submodule.mul_mem_mul (val_mem x) (val_mem y)⟩)
    (fun _ _ _ ↦ Subtype.ext (add_mul ..))
    (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc ..))
    (fun _ _ _ ↦ Subtype.ext (mul_add ..))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm ..))

@[simp] lemma val_mul (h : a + b = n) (x : Wedge R a M) (y : Wedge R b M) :
    val (mul h x y) = val x * val y := rfl

@[simp] lemma mul_wedge (h : a + b = n) (v : Fin a → M) (w : Fin b → M) :
    mul h (wedge R a v) (wedge R b w) =
      wedge R n (Fin.append v w ∘ Fin.cast h.symm) := by
  subst n
  exact Subtype.ext (ExteriorAlgebra.ιMulti_mul_ιMulti ..)

protected lemma mul_assoc {c a' b' : ℕ} (h : a + b = a') (h' : a' + c = n) (hh : b + c = b')
    (x : Wedge R a M) (y : Wedge R b M) (z : Wedge R c M) :
    mul h' (mul h x y) z = mul (show a + b' = n by omega) x (mul hh y z) :=
  Subtype.ext (_root_.mul_assoc ..)

lemma mapₛₗ_mul (f : M →ₛₗ[σ] P) (h : a + b = n) (x : Wedge R a M) (y : Wedge R b M) :
    mapₛₗ n f (mul h x y) = mul h (mapₛₗ a f x) (mapₛₗ b f y) := by
  refine DFunLike.congr_fun (Wedge.ext (f := (mapₛₗ n f).comp ((mul h).flip y))
    (g := ((mul h).flip (mapₛₗ b f y)).comp (mapₛₗ a f)) (fun v ↦ ?_)) x
  refine DFunLike.congr_fun (Wedge.ext (f := (mapₛₗ n f).comp (mul h (wedge R a v)))
    (g := (mul h (mapₛₗ a f (wedge R a v))).comp (mapₛₗ b f)) (fun w ↦ ?_)) y
  subst n
  simp only [LinearMap.comp_apply, mul_wedge, mapₛₗ_wedge]
  congr 1
  funext i
  cases i using Fin.addCases <;> simp

protected lemma map_mul (f : M →ₗ[R] N) (h : a + b = n) (x : Wedge R a M) (y : Wedge R b M) :
    map n f (mul h x y) = mul h (map a f x) (map b f y) := by
  simp only [← mapₛₗ_eq_map, mapₛₗ_mul]

lemma wedge_span_of_span {s : Set M} (hs : Submodule.span R s = ⊤) (n : ℕ) :
    Submodule.span R (wedge R n '' {v | Set.range v ⊆ s}) = ⊤ :=
  exteriorPower.ιMulti_span_of_span R n M hs

lemma map_surjective {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (map n f) :=
  exteriorPower.map_surjective hf

variable (R M) in
def zeroEquiv : Wedge R 0 M ≃ₗ[R] R :=
  exteriorPower.zeroEquiv R M

variable (R M) in
def oneEquiv : Wedge R 1 M ≃ₗ[R] M :=
  exteriorPower.oneEquiv R M

@[simp] lemma zeroEquiv_wedge (v : Fin 0 → M) : zeroEquiv R M (wedge R 0 v) = 1 :=
  exteriorPower.zeroEquiv_ιMulti v

@[simp] lemma oneEquiv_wedge (v : Fin 1 → M) : oneEquiv R M (wedge R 1 v) = v 0 :=
  exteriorPower.oneEquiv_ιMulti v

lemma zeroEquiv_symm_apply (x : R) :
    (zeroEquiv R M).symm x = x • wedge R 0 Fin.elim0 :=
  (zeroEquiv R M).injective (by simp)

lemma oneEquiv_symm_apply (x : M) :
    (oneEquiv R M).symm x = wedge R 1 (fun _ ↦ x) :=
  (oneEquiv R M).injective (by simp)

lemma mul_zero_left (x : Wedge R 0 M) (y : Wedge R n M) :
    mul (zero_add n) x y = zeroEquiv R M x • y := by
  obtain ⟨c, rfl⟩ := (zeroEquiv R M).symm.surjective x
  apply val_injective
  simp [zeroEquiv_symm_apply]

lemma mul_zero_right (x : Wedge R n M) (y : Wedge R 0 M) :
    mul (add_zero n) x y = zeroEquiv R M y • x := by
  obtain ⟨c, rfl⟩ := (zeroEquiv R M).symm.surjective y
  apply val_injective
  simp [zeroEquiv_symm_apply]

@[simp] lemma val_oneEquiv_symm (x : M) :
    val ((oneEquiv R M).symm x) = ExteriorAlgebra.ι R x := by
  simp [oneEquiv_symm_apply]

lemma wedge_succ (v : Fin (n+1) → M) :
    wedge R (n+1) v =
      mul (Nat.add_comm 1 n) ((oneEquiv R M).symm (v 0)) (wedge R n (v ∘ Fin.succ)) := by
  apply val_injective
  rw [val_wedge, val_mul, val_oneEquiv_symm, val_wedge]
  exact ExteriorAlgebra.ιMulti_succ_apply ..

end Wedge
end OAI.NumberTheory.Transcendence
