module

public import OAI.NumberTheory.Langlands.WD.StringEnd
public import OAI.NumberTheory.Langlands.WD.Restrict
import Mathlib.RingTheory.Flat.Basic

/-!
# Operations on strings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

open Function

variable {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (X Y : FRep k W) (hx : X.OpenKer) (hy : Y.OpenKer) (m : ℕ)

theorem string_congr (h : X = Y) : string X hx m = string Y hy m := by
  subst h
  rfl

theorem comp_string (f : W' →* W) (hf : Compatible f) :
    (string X hx m).comp f hf =
      string (X.comp f) (hx.comp f hf.continuous) m := by
  refine WD.ext (k := k) (W := W') (Fin (m + 1) → X) ?_ (fun _ => rfl)
  intro g x
  funext i
  change (string X hx m).r.ρ (f g) x i =
    (string (X.comp f) (hx.comp f hf.continuous) m).r.ρ g x i
  rw [ρ_string, ρ_string, hf.q_zpow_deg]
  rfl

theorem twistChar_string (χ : W →* k) (hχ : IsOpen (χ.ker : Set W)) :
    (string X hx m).twistChar χ hχ =
      string (X.twist χ) (hx.twist χ hχ) m := by
  refine WD.ext (k := k) (W := W) (Fin (m + 1) → X) ?_ (fun _ => rfl)
  intro g x
  funext i
  change χ g • (string X hx m).r.ρ g x i =
    (string (X.twist χ) (hx.twist χ hχ) m).r.ρ g x i
  rw [ρ_string, ρ_string]
  exact smul_comm _ _ _

theorem unram_string (a : kˣ) :
    (string X hx m).unram a = string (X.unram a) (hx.unram a) m :=
  twistChar_string X hx m (unramChar W a) (isOpen_ker_unramChar W a)

theorem tate_string (b : ℤ) :
    (string X hx m).tate b = string (X.tateWeil b) (hx.tateWeil b) m :=
  unram_string X hx m (qUnit W k ^ b)

/-! ### Sums -/

theorem string_prod :
    (string (X.prod Y) (hx.prod hy) m).Iso ((string X hx m).prod (string Y hy m)) := by
  let f := stringMap (hx.prod hy) hx m (X.fst Y)
  let g := stringMap (hx.prod hy) hy m (X.snd Y)
  refine (f.prod g).iso ⟨?_, ?_⟩
  · intro x y he
    funext i
    exact Prod.ext (congrFun (congrArg Prod.fst he) i) (congrFun (congrArg Prod.snd he) i)
  · rintro ⟨x, y⟩
    exact ⟨fun i => (x i, y i), rfl⟩

theorem string_pi {ι : Type} [Finite ι] (X : ι → FRep k W) (hx : ∀ i, (X i).OpenKer)
    (m : ℕ) :
    (string (FRep.pi X) (.pi hx) m).Iso (pi fun i => string (X i) (hx i) m) := by
  let proj (i : ι) : (FRep.pi X).Hom (X i) :=
    FRep.Hom.mk' _ _ (LinearMap.proj i) fun _ _ => rfl
  let f := Hom.pi fun i => stringMap (.pi hx) (hx i) m (proj i)
  refine f.iso ⟨?_, ?_⟩
  · intro x y he
    funext j i
    exact congrFun (congrFun he i) j
  · intro y
    exact ⟨fun j i => y i j, rfl⟩

/-- Length one means zero monodromy. -/
theorem string_zero : (string X hx 0).Iso (ofZero X hx) :=
  string_iso X hx 0 (ofZero X hx) X.idHom (by simp)
    (by rw [pow_zero]; exact injective_id)
    (by simp)

/-! ### Tensor with zero monodromy -/

theorem string_tensor_right (B : WD k W) (hB : B.N = 0) :
    ((string X hx m).tensor B).Iso (string (X.tensor B.r) (hx.tensor B.openKer) m) := by
  let A := string X hx m
  let f : (X.tensor B.r).Hom (A.tensor B).r := (head X hx m).tensorMap B.r.idHom
  symm
  apply string_iso _ _ _ _ f
  · intro z
    rw [N_tensor_right A B hB, LinearMap.rTensor_pow]
    rw [show A.N ^ (m + 1) = 0 from N_string_pow X hx m]
    simp
  · rw [N_tensor_right A B hB, LinearMap.rTensor_pow]
    change Injective ((A.N ^ m).rTensor B ∘ₗ (gen X hx m 0).rTensor B)
    rw [← LinearMap.rTensor_comp]
    apply Module.Flat.rTensor_preserves_injective_linearMap
    intro x y he
    change ((string X hx m).N ^ m) (gen X hx m 0 x) =
      ((string X hx m).N ^ m) (gen X hx m 0 y) at he
    rw [N_pow_gen, N_pow_gen, zero_add] at he
    exact gen_injective X hx m le_rfl he
  · rw [r_tensor, FRep.dim_tensor, dim_string, FRep.dim_tensor, mul_assoc]

theorem tensor_string_left (A : WD k W) (hA : A.N = 0) :
    (A.tensor (string X hx m)).Iso (string (A.r.tensor X) (A.openKer.tensor hx) m) :=
  (A.tensor_comm _).trans
    ((string_tensor_right X hx m A hA).trans ((X.tensor_comm A.r).string ..))

theorem string_eq_tensor :
    (string X hx m).Iso ((ofZero X hx).tensor (string 1 FRep.openKer_one m)) :=
  ((tensor_string_left 1 FRep.openKer_one m (ofZero X hx) rfl).trans
    ((X.tensor_one).string ..)).symm

/-! ### Dual -/

theorem pair_N_pow (A : WD k W) (n : ℕ) (z : A.dual) (x : A) :
    A.pair ((A.dual.N ^ n) z) x = (-1) ^ n * A.pair z ((A.N ^ n) x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pair_N, ih, pow_succ', neg_one_mul,
      pow_succ, Module.End.mul_apply, neg_mul]

theorem N_pow_dual_eq_zero (A : WD k W) (n : ℕ) (h : A.N ^ n = 0) :
    A.dual.N ^ n = 0 := by
  apply LinearMap.ext
  intro z
  apply dual_ext
  intro x
  rw [pair_N_pow, h, LinearMap.zero_apply, map_zero, mul_zero]
  rfl

private theorem dual_string_aux :
    (string X hx m).dual.Iso
      (string (X.tateWeil m).dual (hx.tateWeil m).dual m) := by
  let f : (X.tateWeil m).dual.Hom (string X hx m).dual.r :=
    (coord X hx m (Fin.last m)).dualMap
  symm
  apply string_iso _ _ _ _ f
  · intro z
    rw [N_pow_dual_eq_zero _ _ (N_string_pow X hx m)]
    rfl
  · rintro z w he
    change ((string X hx m).dual.N ^ m) (f z) = _ at he
    apply LinearMap.ext
    intro x
    have e := congrArg (fun a => (string X hx m).pair a (gen X hx m 0 x)) he
    beta_reduce at e
    rw [pair_N_pow, pair_N_pow, N_pow_gen, zero_add] at e
    have e := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) e
    change (X.tateWeil m).pair z (gen X hx m m x (Fin.last m)) =
      (X.tateWeil m).pair w (gen X hx m m x (Fin.last m)) at e
    rw [gen_apply, Fin.val_last, ite_eq_left rfl] at e
    exact e
  · rw [r_dual, FRep.dim_dual, dim_string, FRep.dim_dual, FRep.dim_tateWeil]

theorem dual_string :
    (string X hx m).dual.Iso
      (string (X.dual.tateWeil (-(m : ℤ))) (hx.dual.tateWeil _) m) := by
  refine (dual_string_aux X hx m).trans (FRep.Iso.string _ _ _ ?_)
  rw [FRep.dual_tateWeil]

end OAI.NumberTheory.Langlands.WD
