module

public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More

/-!
# The cold branch action

Representation and basic properties of slot cuts stable by the powers
or split into branches.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness

open Stage Obj OAI.NumberTheory.HeckeWeil.AR

structure BAction (D : Script) {C : Stage} (V : C.Obj) where
  act : D.Bop → (V ⟶ₒ V)
  act_one : act 1 = 1
  act_add {T U : D.Bop} : T.Rat → U.Rat → act (T+U) = act T + act U
  act_mul {T U : D.Bop} : T.Rat → U.Rat → act (T*U) = act T * act U

namespace BAction

variable {D : Script} {C : Stage} {V : C.Obj} (P : BAction D V)

/-- Vertical action (same on each branch). -/
abbrev vert (T : D.R) : V ⟶ₒ V := P.act (D.lift T)

/-- Projection onto a set of branches. -/
abbrev pr (A : Set D.Br) : V ⟶ₒ V := P.act (D.proj A)

def branch (σ : D.Br) (X : V.Cut) : V.Cut := (P.pr {σ}).map X

/-- Stability under the powers. -/
def Stable (X : V.Cut) : Prop :=
  ∀ q d, (P.vert (D.pow q d)).Stable X

def Split (X : V.Cut) : Prop :=
  ∀ σ, P.branch σ X ≤ X

@[simp] theorem act_zero : P.act 0 = 0 := by
  simpa using (P.act_add D.rat_zero D.rat_zero).symm

attribute [simp] act_one


variable {T U : D.Bop}

theorem act_neg (h : T.Rat) : P.act (-T) = -P.act T := by
  rw [eq_neg_iff_add_eq_zero, ← P.act_add h.neg h, neg_add_cancel, P.act_zero]

theorem act_sub (h : T.Rat) (k : U.Rat) : P.act (T-U) = P.act T - P.act U := by
  rw [sub_eq_add_neg, P.act_add h k.neg, P.act_neg k, sub_eq_add_neg]

theorem act_sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop} (h : ∀ i ∈ s, (f i).Rat) :
    P.act (∑ i ∈ s, f i) = ∑ i ∈ s, P.act (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    simp only [Finset.sum_insert hs]
    simp only [Finset.forall_mem_insert] at h
    rw [P.act_add h.1 (.sum _ h.2), ih h.2]

theorem act_commute (h : T.Rat) (k : U.Rat) (e : Commute T U) :
    Commute (P.act T) (P.act U) := by
  unfold Commute SemiconjBy
  rw [← P.act_mul h k, ← P.act_mul k h, e.eq]

theorem pr_commute (A) (h : T.Rat) : Commute (P.pr A) (P.act T) :=
  P.act_commute (D.rat_proj _) h (D.proj_commute ..)

@[simp] theorem pr_sq (A) : P.pr A * P.pr A = P.pr A := by
  unfold pr
  rw [← P.act_mul (D.rat_proj _) (D.rat_proj _), D.proj_sq]


theorem ortho : Ortho (fun σ => P.pr {σ}) where
  sq σ := P.pr_sq _
  mul {σ τ} h := by
    unfold pr
    rw [← P.act_mul (D.rat_proj _) (D.rat_proj _), D.proj_mul_singleton]
    simp [Ne.symm h]

theorem sum_pr : ∑ σ, P.pr {σ} = 1 := by
  rw [← P.act_sum _ (fun _ _ => D.rat_proj _), D.sum_proj, P.act_one]

@[simp] theorem vert_zero : P.vert 0 = 0 := by simp [vert]

@[simp] theorem vert_one : P.vert 1 = 1 := by simp [vert]

theorem vert_add {T U : D.R} (h : T.Rat D.n) (k : U.Rat D.n) :
    P.vert (T+U) = P.vert T + P.vert U := by
  rw [vert, map_add]; exact P.act_add (D.rat_lift h) (D.rat_lift k)

theorem vert_mul {T U : D.R} (h : T.Rat D.n) (k : U.Rat D.n) :
    P.vert (T*U) = P.vert T * P.vert U := by
  rw [vert, map_mul]; exact P.act_mul (D.rat_lift h) (D.rat_lift k)

theorem vert_pow_commute (h : T.Rat) (q d) :
    Commute (P.vert (D.pow q d)) (P.act T) :=
  P.act_commute (D.rat_lift (D.rat_pow ..)) h ((D.scalar_lift (D.scalar_pow ..)).commute _)

theorem vert_pow_bijective (q d) : Function.Bijective (P.vert (D.pow q d)) := by
  refine Function.bijective_iff_has_inverse.mpr ⟨P.vert (D.pow q (-d)), ?_, ?_⟩

  · intro x
    rw [← Hom.mul_apply, ← P.vert_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add,
      neg_add_cancel, D.pow_zero, vert_one, Hom.one_apply]
  · intro x
    rw [← Hom.mul_apply, ← P.vert_mul (D.rat_pow ..) (D.rat_pow ..), ← D.pow_add,
      add_neg_cancel, D.pow_zero, vert_one, Hom.one_apply]

theorem pr_mul_act (σ) (h : T.Rat) :
    P.pr {σ} * P.act T = P.vert (T σ) * P.pr {σ} := by
  rw [← (P.pr_commute _ (D.rat_lift (h σ))).eq]
  unfold pr
  rw [← P.act_mul (D.rat_proj _) h, ← P.act_mul (D.rat_proj _) (D.rat_lift (h σ)),
    D.proj_mul_bop]

theorem act_mul_pr (σ) (h : T.Rat) :
    P.act T * P.pr {σ} = P.vert (T σ) * P.pr {σ} := by
  rw [← (P.pr_commute _ h).eq, P.pr_mul_act _ h]

theorem act_single (σ) {T : D.R} (h : T.Rat D.n) :
    P.act (D.single σ T) = P.pr {σ} * P.vert T :=
  P.act_mul (D.rat_proj _) (D.rat_lift h)


variable {X Y : V.Cut}

@[simp] theorem branch_bot (σ) : P.branch σ ⊥ = ⊥ := Hom.map_bot _

theorem branch_sup (σ X Y) : P.branch σ (X ⊔ Y) = P.branch σ X ⊔ P.branch σ Y :=
  Hom.map_sup ..

theorem branch_iSup [C.Full] {ι : Sort*} (σ) (X : ι → V.Cut) :
    P.branch σ (⨆ i, X i) = ⨆ i, P.branch σ (X i) := Hom.map_iSup ..

@[gcongr] theorem branch_mono (σ) : Monotone (P.branch σ) := Hom.map_mono _

@[fun_prop] theorem continuous_branch [C.Full] (σ) : Continuous (P.branch σ) :=
  Hom.continuous_map _

theorem branch_act (σ) (h : T.Rat) (X) :
    P.branch σ ((P.act T).map X) = (P.vert (T σ)).map (P.branch σ X) := by
  unfold branch
  rw [← Hom.mul_map, P.pr_mul_act _ h, Hom.mul_map]

theorem branch_vert (σ) {T : D.R} (h : T.Rat D.n) (X) :
    P.branch σ ((P.vert T).map X) = (P.vert T).map (P.branch σ X) :=
  P.branch_act σ (D.rat_lift h) X

theorem branch_single (σ) {T : D.R} (h : T.Rat D.n) (X) :
    (P.act (D.single σ T)).map X = P.branch σ ((P.vert T).map X) := by
  rw [P.act_single σ h, Hom.mul_map]; rfl


open Classical in
theorem branch_pr (σ A X) :
    P.branch σ ((P.pr A).map X) = if σ ∈ A then P.branch σ X else ⊥ := by
  rw [pr, P.branch_act _ (D.rat_proj _), D.proj_apply]
  split_ifs <;> simp

@[simp] theorem branch_branch_self (σ X) :
    P.branch σ (P.branch σ X) = P.branch σ X := by
  unfold branch; rw [← Hom.mul_map, pr_sq]

theorem branch_branch_ne {σ τ} (hne : σ ≠ τ) (X) :
    P.branch σ (P.branch τ X) = ⊥ := by
  unfold branch; rw [← Hom.mul_map, P.ortho.mul hne, Hom.zero_map]

@[simp] theorem split_bot : P.Split ⊥ := fun _ => Hom.Stable.bot
@[simp] theorem split_top : P.Split ⊤ := fun _ => le_top

@[simp] theorem split_branch (σ X) : P.Split (P.branch σ X) :=
  fun τ => P.ortho.stable_map _ τ σ

@[simp] theorem stable_bot : P.Stable ⊥ := fun _ _ => Hom.Stable.bot
@[simp] theorem stable_top : P.Stable ⊤ := fun _ _ => Hom.Stable.top

theorem closed_split [C.Full] : IsClosed {X | P.Split X} := by
  unfold Split
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => Hom.isClosed_stable _

theorem closed_stable [C.Full] : IsClosed {X | P.Stable X} := by
  simp only [Stable, Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => Hom.isClosed_stable _

theorem branch_le_imp_le (h : ∀ σ, P.branch σ X ≤ Y) : X ≤ Y :=
  Ortho.le_of_map_le P.sum_pr h

variable {P}


namespace Stable

theorem inf (h : P.Stable X) (k : P.Stable Y) : P.Stable (X ⊓ Y) :=
  fun q d => Hom.Stable.inf (h q d) (k q d)

theorem sup (h : P.Stable X) (k : P.Stable Y) : P.Stable (X ⊔ Y) :=
  fun q d => Hom.Stable.sup (h q d) (k q d)

theorem iSup [C.Full] {ι : Sort*} {X : ι → V.Cut} (h : ∀ i, P.Stable (X i)) :
    P.Stable (⨆ i, X i) :=
  fun q d => Hom.Stable.iSup fun i => h i q d

theorem map (h : P.Stable X) (k : T.Rat) : P.Stable ((P.act T).map X) :=
  fun q d => Hom.Stable.map (h q d) (P.vert_pow_commute k q d).eq

theorem comap (h : P.Stable X) (k : T.Rat) : P.Stable ((P.act T).comap X) :=
  fun q d => Hom.Stable.comap (h q d) (P.vert_pow_commute k q d).eq

end Stable

namespace Split

theorem inf (h : P.Split X) (k : P.Split Y) : P.Split (X ⊓ Y) :=
  fun σ => Hom.Stable.inf (h σ) (k σ)

theorem sup (h : P.Split X) (k : P.Split Y) : P.Split (X ⊔ Y) :=
  fun σ => Hom.Stable.sup (h σ) (k σ)

theorem iSup [C.Full] {ι : Sort*} {X : ι → V.Cut} (h : ∀ i, P.Split (X i)) :
    P.Split (⨆ i, X i) :=
  fun σ => Hom.Stable.iSup fun i => h i σ

theorem map (h : P.Split X) (k : T.Rat) : P.Split ((P.act T).map X) :=
  fun σ => Hom.Stable.map (h σ) (P.pr_commute _ k).eq

theorem comap (h : P.Split X) (k : T.Rat) : P.Split ((P.act T).comap X) :=
  fun σ => Hom.Stable.comap (h σ) (P.pr_commute _ k).eq

end Split

theorem Stable.branch (h : P.Stable X) (σ) : P.Stable (P.branch σ X) :=
  h.map (D.rat_proj _)

theorem Stable.pow [C.Strict] (h : P.Stable X) (q d) :
    (P.vert (D.pow q d)).map X = X :=
  eq_of_len_eq (h q d) (Hom.len_map_of_injective (P.vert_pow_bijective q d).1 _)

variable (P) in
theorem branch_inf (σ) (h : P.Split X) (k : P.Split Y) :
    P.branch σ (X ⊓ Y) = P.branch σ X ⊓ P.branch σ Y :=
  Hom.map_inf (P.pr_sq _) (h σ) (k σ)

namespace Split

theorem pr (h : P.Split X) (A) : (P.pr A).Stable X := by
  apply P.branch_le_imp_le
  intro σ
  rw [P.branch_pr]
  split_ifs
  · exact h σ
  · exact bot_le

theorem le_iff (k : P.Split Y) :
    X ≤ Y ↔ ∀ σ, P.branch σ X ≤ P.branch σ Y :=
  ⟨fun h σ => P.branch_mono σ h, fun h => P.branch_le_imp_le fun σ => (h σ).trans (k σ)⟩

theorem eq_of_branch_eq (h : P.Split X) (k : P.Split Y)
    (e : ∀ σ, P.branch σ X = P.branch σ Y) : X = Y :=
  le_antisymm (k.le_iff.mpr fun σ => (e σ).le) (h.le_iff.mpr fun σ => (e σ).ge)

theorem len (h : P.Split X) : len X = ∑ σ, len (P.branch σ X) :=
  P.ortho.len_eq_sum P.sum_pr h

theorem gap (h : P.Split X) (k : P.Split Y) :
    gap X Y = ∑ σ, gap (P.branch σ X) (P.branch σ Y) :=
  P.ortho.gap_eq_sum P.sum_pr h k


theorem iSup_branch [C.Full] (h : P.Split X) : (⨆ σ, P.branch σ X) = X :=
  Ortho.iSup_map P.sum_pr h

theorem inf_range (h : P.Split X) (σ) :
    X ⊓ (P.pr {σ}).range = P.branch σ X :=
  (Hom.map_eq_inf (P.pr_sq _) (h σ)).symm

end Split

variable (P) in
theorem branch_K (σ) (hx : P.Split X) (hy : P.Split Y) (h : T.Rat) :
    P.branch σ (X ⊓ (P.act T).comap Y) =
      P.branch σ X ⊓ (P.vert (T σ)).comap (P.branch σ Y) := by
  apply le_antisymm
  · refine le_inf (P.branch_mono σ inf_le_left) ?_
    rw [← (P.vert _).gc, ← P.branch_act _ h]
    apply P.branch_mono; exact ((P.act T).gc ..).mpr inf_le_right
  · rw [← (hx.inf (hy.comap h)).inf_range]
    refine le_inf (le_inf (inf_le_left.trans (hx σ)) ?_)
      (inf_le_left.trans (Hom.map_le_range ..))
    intro x hx'
    obtain ⟨y,_,rfl⟩ := Hom.mem_map.mp hx'.1
    rw [Hom.mem_comap, ← Hom.mul_apply, P.act_mul_pr _ h, Hom.mul_apply]
    exact hy σ hx'.2

variable (P) in
theorem branch_I (σ) (h : T.Rat) (X Y) :
    P.branch σ ((P.act T).map X ⊔ Y) =
      (P.vert (T σ)).map (P.branch σ X) ⊔ P.branch σ Y := by
  rw [P.branch_sup, P.branch_act _ h]

section
variable [C.Full] (P)

/-- Collect branches from various cuts. -/
def patch (X : D.Br → V.Cut) := ⨆ σ, P.branch σ (X σ)


@[simp] theorem split_patch (X) : P.Split (P.patch X) :=
  Split.iSup fun _ => P.split_branch _ _

@[simp] theorem branch_patch (σ X) : P.branch σ (P.patch X) = P.branch σ (X σ) :=
  P.ortho.map_iSup_map X σ

theorem stable_patch {X} (h : ∀ σ, P.Stable (X σ)) : P.Stable (P.patch X) :=
  Stable.iSup fun σ => (h σ).branch σ

end

end BAction
end OAI.NumberTheory.ShaFiniteness
