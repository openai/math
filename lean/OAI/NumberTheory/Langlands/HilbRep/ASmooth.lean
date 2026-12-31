module

public import OAI.NumberTheory.Langlands.MGL.Arch
public import OAI.LieTheory.Langlands.Lie
public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.HilbRep.Map
public import OAI.NumberTheory.Langlands.LieInstance

/-!
# Smooth vectors for adelic GL

`π.ASmooth` is a subspace of `π.arch.Smooth`: vectors smooth for the
archimedean factors and fixed by some neighborhood of the identity in the
finite factors.

We **do not** install the LF topology. Use the subspace topology for the
archimedean smooth vectors, and where appropriate impose continuity
separately at each fixed level.

* `π.aVal : π.ASmooth →L[ℂ] π` inclusion
* `π.aρ` action, `π.adρs` iterated derived action
* `π.aLevel m` submodule of vectors of level m (fixed by level K(m))
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.HilbRep

open MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "A" => ArchGL n F
local notation "K" => FinGL n F

variable (π : HilbRep (MGL n (Adele F)))

/-- Restriction to the archimedean factors. -/
abbrev arch : HilbRep A :=
  π.comp ofArch continuous_ofArch

/-- Adelic smooth vectors. -/
def aSub : Submodule ℂ π.arch.Smooth where
  carrier := {x | ∀ᶠ k : K in 𝓝 1, π.ρ k x.val = x.val}
  zero_mem' := Eventually.of_forall fun k => map_zero _
  add_mem' {x y} hx hy := (hx.and hy).mono fun k h => by
    rw [Smooth.val_add, map_add, h.1, h.2]
  smul_mem' c x hx := hx.mono fun k h => by rw [Smooth.val_smul, map_smul, h]

lemma mem_aSub {x : π.arch.Smooth} :
    x ∈ π.aSub ↔ ∀ᶠ k : K in 𝓝 1, π.ρ k x.val = x.val := Iff.rfl

abbrev ASmooth : Type := π.aSub

def aVal : π.ASmooth →L[ℂ] π :=
  π.arch.sVal.comp π.aSub.subtypeL

lemma aVal_apply (v : π.ASmooth) : π.aVal v = v.val.val := rfl

lemma aVal_injective : Function.Injective π.aVal :=
  fun _ _ h => Subtype.ext (Smooth.ext h)

def aLevel (m : ℕ) : Submodule ℂ π.ASmooth :=
  (π.fixed (levelK n F m)).comap π.aVal.toLinearMap

lemma mem_aLevel {v : π.ASmooth} {m : ℕ} :
    v ∈ π.aLevel m ↔ ∀ k ∈ levelK n F m, π.ρ k (π.aVal v) = π.aVal v := Iff.rfl

lemma finite_intertwines (k : K) :
    π.arch.Intertwines π.arch (π.ρ k) := by
  intro a x
  change π.ρ k.val (π.ρ (ofArch a) x) = π.ρ (ofArch a) (π.ρ k.val x)
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
    (commute_ofArch _ k.property).eq]

/-- Action on archimedean smooth vectors. -/
def archAct (g : G) : π.arch.Smooth →L[ℂ] π.arch.Smooth :=
  (π.arch.sρ (MGL.arch g)).comp
    (smoothMap _ (π.finite_intertwines (finite g)))

lemma val_archAct (g : G) (x : π.arch.Smooth) :
    (π.archAct g x).val = π.ρ g x.val := by
  change π.ρ (ofArch _) (π.ρ (finite g) x.val) = _
  rw [← mul_apply_eq_comp, ← map_mul, ofArch_mul_finite]

lemma archAct_mem (g : G) {x : π.arch.Smooth} (hx : x ∈ π.aSub) :
    π.archAct g x ∈ π.aSub := by
  let f (k : K) : K := ⟨g⁻¹ * k.val * g, mem_finGL_iff_arch.mpr (by simp)⟩
  have hf : Continuous f :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  have h1 : f 1 = 1 := Subtype.ext (by simp [f])
  have ht : Tendsto f (𝓝 1) (𝓝 1) := by simpa only [h1] using hf.tendsto 1
  rw [mem_aSub] at hx ⊢
  filter_upwards [ht.eventually hx] with k hk
  rw [val_archAct, ← mul_apply_eq_comp, ← map_mul,
    show k.val * g = g * (f k).val by simp [f, mul_assoc],
    map_mul, mul_apply_eq_comp, hk]

/-- Action on smooth vectors. -/
def aρ : G →* π.ASmooth →L[ℂ] π.ASmooth where
  toFun g := (π.archAct g).restrict (fun _ => π.archAct_mem g)
  map_one' := ContinuousLinearMap.ext fun v => Subtype.ext (Smooth.ext (by
    change (π.archAct 1 v.val).val = v.val.val
    rw [val_archAct, map_one]
    rfl))
  map_mul' g g' := ContinuousLinearMap.ext fun v => Subtype.ext (Smooth.ext (by
    change (π.archAct (g * g') v.val).val = (π.archAct g (π.archAct g' v.val)).val
    simp only [val_archAct, map_mul]
    rfl))

@[simp]
lemma aVal_aρ (g : G) (v : π.ASmooth) :
    π.aVal (π.aρ g v) = π.ρ g (π.aVal v) :=
  π.val_archAct g v.val

lemma val_aρ_ofArch (a : A) (v : π.ASmooth) :
    (π.aρ (ofArch a) v).val = π.arch.sρ a v.val :=
  Smooth.ext (π.aVal_aρ ..)

lemma mem_aLevel_iff {m : ℕ} {v : π.ASmooth} :
    v ∈ π.aLevel m ↔ ∀ k ∈ levelK n F m, π.aρ k v = v := by
  simp only [mem_aLevel, ← aVal_aρ, π.aVal_injective.eq_iff]

lemma aρ_ofArch_mem (a : A) {m : ℕ} {v : π.ASmooth} (hv : v ∈ π.aLevel m) :
    π.aρ (ofArch a) v ∈ π.aLevel m := by
  rw [mem_aLevel_iff] at *
  intro k hk
  rw [← mul_apply_eq_comp, ← map_mul, ← (commute_ofArch _ (levelK_le_finGL m hk)).eq,
    map_mul, mul_apply_eq_comp, hv k hk]

lemma fixed_dρs (xs : List (LieAlg A)) (k : K) {x : π.arch.Smooth}
    (h : π.ρ k x.val = x.val) :
    π.ρ k (π.arch.dρs xs x).val = (π.arch.dρs xs x).val := by
  have hx : smoothMap _ (π.finite_intertwines k) x = x := Smooth.ext h
  have he := smoothMap_dρs _ (π.finite_intertwines k) xs x
  rw [hx] at he
  exact congrArg Smooth.val he

def adρs (xs : List (LieAlg A)) : π.ASmooth →L[ℂ] π.ASmooth :=
  (π.arch.dρs xs).restrict (fun _ hx =>
    ((π.mem_aSub).mp hx).mono fun k hk => π.fixed_dρs xs k hk)

lemma val_adρs (xs : List (LieAlg A)) (v : π.ASmooth) :
    (π.adρs xs v).val = π.arch.dρs xs v.val := rfl

lemma adρs_mem (xs : List (LieAlg A)) {m : ℕ} {v : π.ASmooth}
    (hv : v ∈ π.aLevel m) : π.adρs xs v ∈ π.aLevel m :=
  fun k hk => π.fixed_dρs xs ⟨k, levelK_le_finGL m hk⟩ (x := v.val) (hv k hk)

def adρ (X : LieAlg A) := π.adρs [X]

end OAI.NumberTheory.Langlands.HilbRep
