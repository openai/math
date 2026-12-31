module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Stretch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Shell

/-!
# A family of rays out of the reference lattice

At a given point of our disk, the payload determines a triangular
map (`blade` below). On localization it's an isomorphism, so
moving straight rays along it preserves geometry. Image of the padded
lattice independent of point; hence cost of each point of the ray
is independent too (critical to analyticity).
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
open Digit
open AddMonoidHom (inl inr fst snd)

variable {p : ℕ} [Fact p.Prime]
variable {D E : Type} [AddCommGroup D] [AddCommGroup E]

variable (T : ℝ) (m : ℕ)
variable (B : DA p D →ₗ[AinfC p] DA p E)

/-- Triangular map `(x,y) ↦ (d∙x, y-Bx)`. -/
def blade : DA p (D × E) →ₗ[AinfC p] DA p (D × E) :=
  DA.map p (inl D E) ∘ₗ (den p T m • DA.map p (fst D E)) +
  DA.map p (inr D E) ∘ₗ (DA.map p (snd D E) - B ∘ₗ DA.map p (fst D E))

lemma blade_loc (v) :
    locMap (blade T m B) v =
    DA.loc p (inl D E) (denMap p T m D (DA.loc p (fst D E) v)) +
    DA.loc p (inr D E) (DA.loc p (snd D E) v - locMap B (DA.loc p (fst D E) v)) := by
  rw [blade, map_add, locMap_comp, locMap_comp, map_smul, map_sub, locMap_comp]
  rfl

variable {T} in
lemma blade_injective (hT : 0 < T) (hD : ∀ x : D, (p^m) • x = 0) :
    Function.Injective (locMap (blade T m B)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  rw [blade_loc] at hv
  have h : DA.loc p (fst D E) v = 0 := by
    apply (denMap_bijective m hT hD).1
    simpa only [map_add, DA.loc_fst_inl, DA.loc_fst_inr, add_zero, map_zero]
      using congrArg (DA.loc p (fst D E)) hv
  rw [h, map_zero, map_zero, zero_add, map_zero, sub_zero] at hv
  rw [← DA.loc_prod v, h, hv, map_zero, add_zero]

private lemma same_mod {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f g : M →ₗ[R] N} {U : Submodule R M} {V : Submodule R N}
    (h : ∀ x ∈ U, g x - f x ∈ V) :
    U.map f ⊔ V = U.map g ⊔ V := by
  refine le_antisymm (sup_le ?_ le_sup_right) (sup_le ?_ le_sup_right)
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x,hx,rfl⟩, _, V.neg_mem (h x hx), by abel⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x,hx,rfl⟩, _, h x hx, by abel⟩

lemma map_blade {U : DRaw p D} {V : DRaw p E} (a : D →+ E)
    (h : ∀ v ∈ U, locMap B v - DA.loc p a (denMap p T m D v) ∈ V)
    (σ : D × E →+ D × E) (hσ : ∀ x y, σ (x,y) = (x,y - a x)) :
    (dprod U V).map (locMap (blade T m B)) =
      (dprod (U.map (denMap p T m D)) V).map (DA.loc p σ) := by
  have l : σ.comp (inl D E) + (inr D E).comp a = inl D E := by
    refine AddMonoidHom.ext fun x => ?_
    change σ (x,0) + (0,a x) = _
    rw [hσ]
    exact Prod.ext (add_zero _) (sub_add_cancel _ _)
  have r : σ.comp (inr D E) = inr D E := by
    refine AddMonoidHom.ext fun y => ?_
    change σ (0,y) = (0,y)
    rw [hσ, map_zero, sub_zero]
  have r' : (locMap (blade T m B)) ∘ₗ DA.loc p (inr D E) = DA.loc p (inr D E) := by
    ext x
    rw [LinearMap.comp_apply, blade_loc, DA.loc_fst_inr, DA.loc_snd_inr,
      map_zero, map_zero, zero_add, map_zero, sub_zero]
  rw [dprod, dprod, Submodule.map_sup, Submodule.map_sup,
    ← Submodule.map_comp, ← Submodule.map_comp, r', ← Submodule.map_comp,
    ← Submodule.map_comp, ← Submodule.map_comp, ← DA.loc_comp, ← DA.loc_comp, r]
  apply same_mod
  intro x hx
  refine ⟨_, h x hx, ?_⟩
  have l' := congrArg (DA.loc p) l
  rw [DA.loc_add, DA.loc_comp _ (inr D E)] at l'
  rw [map_sub, LinearMap.comp_apply, LinearMap.comp_apply, blade_loc, DA.loc_fst_inl,
    DA.loc_snd_inl, zero_sub, map_neg]
  have k := DFunLike.congr_fun l' (denMap p T m D x)
  rw [LinearMap.add_apply, LinearMap.comp_apply] at k
  rw [← k]
  abel

lemma map_blade_zero {U : DRaw p D} {V : DRaw p E}
    (h : ∀ v ∈ U, locMap B v ∈ V) :
    (dprod U V).map (locMap (blade T m B)) =
      dprod (U.map (denMap p T m D)) V := by
  rw [map_blade _ _ _ 0 _ (AddMonoidHom.id _) (by simp),
    DA.loc_id, Submodule.map_id]
  intro v hv
  rw [DA.loc_zero, LinearMap.zero_apply, sub_zero]
  exact h v hv

variable (p D E) in
/-- Plain positive ray: heat the second factor. -/
def plain (t : ℝ) : DShell p (D × E) :=
  direct (padded p T m D) (delta t (physical p E).std)

variable (p D E) in
/-- Base of ray: reference state times origin. -/
def start : DShell p (D × E) :=
  direct (denShell p T m D) (physical p E).std

/-- Positive ray after applying the triangular map. -/
def swing (t : ℝ) : DShell p (D × E) :=
  stretch (locMap (blade T m B)) (plain p D E T m t)

variable (p D E) in
lemma plain_zero :
    plain p D E T m 0 = direct (padded p T m D) (physical p E).std := by
  rw [plain]
  congr 1
  funext u
  rw [Digit.delta, zero_mul, shift_zero]

lemma swing_zero : swing T m B 0 = start p D E T m := by
  rw [swing, plain_zero]
  exact funext fun _ => map_blade_zero _ _ _
    (fun v hv => map_std_le _ ⟨v, padded_le_std _ _ _ _ _ hv, rfl⟩)

lemma delta_le_swing {t} (ht : 0 ≤ t) :
    delta t (start p D E T m) ≤ swing T m B t := by
  rw [← swing_zero _ _ B, swing, swing, ← stretch_delta, plain_zero, ← direct_delta]
  exact stretch_mono _ (direct_mono (fun _ => shift_le (by positivity)) le_rfl)

section

variable [Finite D] [Finite E] [PPower p D] [PPower p E] [ShellAPI]

variable {T m}

lemma valid_plain (hT : 0 < T) {t} : IsShell (plain p D E T m t) :=
  (valid_padded m hT).direct (isShellOn_std.delta t)

variable (hT : 0 < T) (hD : ∀ v : D, (p^m) • v = 0)

include hT hD

variable (E) in
lemma valid_start : IsShell (start p D E T m) :=
  (valid_den _ hT hD).direct isShellOn_std

lemma valid_swing {t} (ht : 0 ≤ t) : IsShell (swing T m B t) :=
  stretch_valid (map_std_le _) (valid_plain hT) ((valid_start _ hT hD).delta _)
    (delta_le_swing _ _ _ ht)

lemma dSq_swing {t s} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    (physical p (D × E)).dSq (swing T m B t) (swing T m B s) =
      (t-s)^2 * (physical p E).mass := by
  refine (dSq_stretch (blade_injective m B hT hD) (valid_plain hT) (valid_plain hT)
    (valid_swing _ hT hD ht) (valid_swing _ hT hD hs)).trans ?_
  refine (dSq_direct (valid_padded m hT) (isShellOn_std.delta _) (valid_padded m hT)
    (isShellOn_std.delta _)).trans ?_
  change (physical p D).dSq _ _ + (physical p E).dSq
    ((physical p E).delta _ _) ((physical p E).delta _ _) = _
  rw [Geometry.dSq_self _ (valid_padded m hT), zero_add,
    Geometry.dSq_delta_delta _ isShellOn_std isShellOn_std,
    Geometry.dSq_self _ isShellOn_std, sub_self, mul_zero, zero_add, zero_add]

lemma cost_swing {t} (ht : 0 ≤ t) :
    (physical p (D × E)).cost (swing T m B t) =
      (physical p (D × E)).cost (plain p D E T m t) -
      (physical p (D × E)).cost (plain p D E T m 0) +
      (physical p (D × E)).cost (start p D E T m) := by
  rw [← swing_zero _ _ B, ← sub_eq_iff_eq_add]
  exact cost_diff_stretch (blade_injective m B hT hD) (valid_plain hT) (valid_plain hT)
    (valid_swing _ hT hD ht) (valid_swing _ hT hD le_rfl)

end

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
