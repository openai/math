module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.ShellDefs
public import OAI.NumberTheory.Langlands.Digit.Direct
import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.DenomCost

/-!
# The sensor denominator acting on shell lattices
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Passive

open Digit

variable {p : ℕ} [Fact p.Prime]
variable {T : ℝ} (m : ℕ) {D : Type} [AddCommGroup D]

lemma loc_smul_congr {n : ℕ} (hD : ∀ x : D, (p^n) • x = 0)
    {a b : AinfC p} (hab : (p : AinfC p)^n ∣ a - b)
    (x : Loc p (DA p D)) : a • x = b • x := by
  suffices (a - b) • LinearMap.id = (0 : Loc p (DA p D) →ₗ[AinfC p] Loc p (DA p D)) by
    rw [← sub_eq_zero, ← sub_smul]
    exact DFunLike.congr_fun this x
  obtain ⟨w, hw⟩ := hab
  apply loc_ext
  intro y
  change (a - b) • inc p _ y = 0
  rw [hw, ← map_smul, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul,
    DA.nsmul_eq_zero p hD, map_zero]

variable {n : ℕ}

private lemma pays_loc (hT : 0 < T) (hD : ∀ x : D, (p^n) • x = 0) :
    ∃ y : AinfC p, ∀ x : Loc p (DA p D),
      qmul p _ (n * toll p T m) x = (den p T m * y) • x := by
  have hq := mul_nonneg (Nat.cast_nonneg n) (toll_nonneg p hT m)
  obtain ⟨y, hy⟩ := pays p (depth_den p hT m).shallow n hq (by push_cast; exact le_rfl)
  exact ⟨y, fun x => (qmul_of_nonneg hq x).trans (loc_smul_congr hD hy x)⟩

lemma denMap_bijective (hT : 0 < T) (hD : ∀ x : D, (p^n) • x = 0) :
    Function.Bijective (denMap p T m D) := by
  let q := n * toll p T m
  obtain ⟨y, hy⟩ := pays_loc m hT hD
  have hb := qmul_bijective p (DA p D) q
  constructor
  · intro x x' h
    apply hb.1
    rw [hy, hy, mul_comm, mul_smul, mul_smul]
    rw [← denMap_apply, h, denMap_apply]
  · intro x
    obtain ⟨x, rfl⟩ := hb.2 x
    exact ⟨y • x, by rw [denMap_apply, ← mul_smul, ← hy]⟩

lemma qshift_le_map_den (hT : 0 < T) (hD : ∀ x : D, (p^n) • x = 0)
    (U : Raw p (DA p D)) :
    qshift (n * toll p T m) U ≤ U.map (denMap p T m D) := by
  obtain ⟨y, hy⟩ := pays_loc m hT hD
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, U.smul_mem y hx, by rw [hy, mul_smul]; rfl⟩

lemma den_single (hT : 0 < T) (hD : ∀ x : D, p • x = 0)
    (U : Raw p (DA p D)) :
    U.map (denMap p T m D) = qshift (toll p T m) U := by
  have hd : ∀ x : D, (p^1) • x = 0 := by rw [pow_one]; exact hD
  apply le_antisymm
  · have hn := toll_nonneg p hT m
    obtain ⟨y,hy⟩ := pays_back p (depth_den p hT m).deep hn
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨_, U.smul_mem y hx, ?_⟩
    rw [qmul_of_nonneg hn, ← mul_smul, denMap_apply]
    exact (loc_smul_congr hd (by rw [pow_one]; exact hy) x).symm
  · have h := qshift_le_map_den m hT hd U
    rwa [Nat.cast_one, one_mul] at h

variable (p T D) in
lemma padded_le_std (u) : padded p T m D u ≤ std p _ :=
  shift_le (le_max_right ..)

lemma den_le_std (u) : denShell p T m D u ≤ std p _ := by
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.smul_mem _ _ (padded_le_std _ _ _ _ _ hx)

variable (p) in
lemma padding_eq (hT : 0 < T) {u} (hu : u ≤ 0) :
    padding p T m u = T * Real.exp (-u) - toll p T m * logP p :=
  max_eq_left (sub_nonneg.mpr ((toll_le p hT m).trans
    (le_mul_of_one_le_right hT.le (Real.one_le_exp (neg_nonneg.mpr hu)))))

lemma den_digit (hT : 0 < T) (hD : ∀ x : D, p • x = 0) :
    Set.EqOn (denShell p T m D) (delta T (physical p D).std) (slit p) := by
  intro u hu
  rw [denShell, den_single m hT hD, padded, qshift_shift, padding_eq _ _ hT hu.2,
    add_sub_cancel]
  rfl

lemma den_betweenOn (hn : 0 < n) (hT : 0 < T) (hD : ∀ x : D, (p^n) • x = 0) :
    BetweenOn 0 (n*T) (denShell p T m D) (-logP p) 0 := by
  rw [betweenOn_zero]
  intro u hu
  refine ⟨le_trans ?_ (qshift_le_map_den m hT hD (padded p T m D u)), den_le_std m u⟩
  rw [padded, qshift_shift]
  apply shift_anti
  push_cast
  have h : padding p T m u ≤ n * padding p T m u :=
    le_mul_of_one_le_left (le_max_right ..) (Nat.one_le_cast.mpr hn)
  rw [padding_eq _ _ hT hu.2] at h ⊢
  linarith only [h]

/-- On the slit, shift by padding equals a fixed q-shift followed by
a temperature shift. -/
private lemma valid_with_pad [ShellAPI] [Finite D] [PPower p D]
    (hT : 0 < T) {U : Raw p (DA p D)} (hU : IsLat U) :
    IsShell (fun u => shift (padding p T m u) U) := by
  let q := -(toll p T m)
  have h : IsShell (fun _ => qshift q U) :=
    ShellFacts.step (StepOn.const _) (fun _ _ => hU.qshift _)
  refine (h.delta T).congr ?_
  intro u hu
  dsimp only
  rw [delta, shift_qshift, qshift_shift, padding_eq _ _ hT hu.2]
  simp only [q, Rat.cast_neg, neg_mul, sub_eq_add_neg]
  rw [add_comm]

lemma valid_padded [ShellAPI] [Finite D] [PPower p D] (hT : 0 < T) :
    IsShell (padded p T m D) :=
  valid_with_pad m hT (isLat_std ..)

lemma valid_den [ShellAPI] [Finite D] (hT : 0 < T)
    (hD : ∀ x : D, (p^n) • x = 0) :
    IsShell (denShell p T m D) := by
  have : PPower p D := ⟨n,hD⟩
  unfold denShell padded
  simp only [map_shift]
  apply valid_with_pad m hT
  refine ⟨0, (↑(n * toll p T m : ℚ)) * logP p, ?_⟩
  rw [between_std_iff, shift_q]
  refine ⟨qshift_le_map_den m hT hD _, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.smul_mem _ _ hx

section Natural

variable {E : Type} [AddCommGroup E] (p T)

lemma loc_den (f : D →+ E) (x) :
    DA.loc p f (denMap p T m D x) = denMap p T m E (DA.loc p f x) :=
  map_smul (DA.loc p f) (den p T m) x

lemma loc_mem_den (f : D →+ E) (u) {x} (hx : x ∈ denShell p T m D u) :
    DA.loc p f x ∈ denShell p T m E u := by
  obtain ⟨x,hx,rfl⟩ := hx
  refine ⟨_, ?_, (loc_den ..).symm⟩
  apply shift_mono (map_std_le (DA.map p f))
  rw [← map_shift]
  exact ⟨_,hx,rfl⟩

lemma project_den (f : D →+ E) (hf : Function.Surjective f) :
    project f (denShell p T m D) = denShell p T m E := by
  funext u
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact loc_mem_den p T m f u hx
  · rintro _ ⟨x,hx,rfl⟩
    rw [padded, ← DA.map_std p hf, ← map_shift] at hx
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨_, ⟨x,hx,rfl⟩, loc_den ..⟩

variable {p T}

lemma restrict_den [Finite E] (hT : 0 < T)
    (hD : ∀ x : D, (p^n) • x = 0)
    (hE : ∀ x : E, (p^n) • x = 0)
    (f : D →+ E) (hf : Function.Injective f) :
    Digit.restrict f (denShell p T m E) = denShell p T m D := by
  have : PPower p E := ⟨n,hE⟩
  funext u
  refine le_antisymm ?_ (fun x hx => loc_mem_den p T m f u hx)
  intro x hx
  obtain ⟨x,rfl⟩ := (denMap_bijective m hT hD).2 x
  change DA.loc p f (denMap p T m D x) ∈ denShell p T m E u at hx
  rw [loc_den] at hx
  obtain ⟨y,hy,he⟩ := hx
  refine ⟨x, ?_, rfl⟩
  rw [padded, ← DA.comap_std p hf, ← comap_shift]
  change DA.loc p f x ∈ padded p T m E u
  exact ((denMap_bijective m hT hE).1 he) ▸ hy

end Natural

variable (p T D)

lemma direct_den (E : Type) [AddCommGroup E] :
    denShell p T m (D × E) = direct (denShell p T m D) (denShell p T m E) := by
  funext u
  rw [direct_apply]
  apply le_antisymm
  · exact fun _ hx => mem_dprod.mpr ⟨loc_mem_den _ _ _ _ u hx, loc_mem_den _ _ _ _ u hx⟩
  · apply sup_le <;>
      rintro _ ⟨x,hx,rfl⟩ <;>
      exact loc_mem_den _ _ _ _ _ hx

end OAI.NumberTheory.Langlands.GaloisReciprocity.Passive
