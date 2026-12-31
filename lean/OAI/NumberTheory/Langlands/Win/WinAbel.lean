module

public import OAI.NumberTheory.Langlands.WinBasic
public import OAI.NumberTheory.Langlands.SbFactor
import Mathlib.Tactic.Choose

/-! Windows over an abelian category are again abelian, with exact evaluations.
Coordinates are families of coordinates. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac} [Abel C] {X Y Z : Win C}

namespace IsSub

variable {S : ∀ a b, Sb (X a b)} (H : IsSub X S)

theorem sends (H : IsSub X S) {a b c d} (h : a ≤ c) (k : b ≤ d) :
    (X.ch a b c d).Sends (S a b) (S c d) := Mor.sends_iff_push.mpr (H h k)

@[instance_reducible]
def obj : Win C := mkLE (fun a b => (S a b).obj) (fun h k => (H.sends h k).restrict)
  (fun a b => by
    apply (S a b).incl_monic.cancel.mp
    simp)
  (fun {_ _ _ _ e f} h k l m => by
    apply (S e f).incl_monic.cancel.mp
    rw [Mor.seq_assoc, Mor.Sends.restrict_incl, ← Mor.seq_assoc, Mor.Sends.restrict_incl,
      Mor.Sends.restrict_incl, Mor.seq_assoc, X.ch_trans h k l m])

@[instance_reducible]
def quot : Win C := mkLE (fun a b => (S a b).quot) (fun h k => (H.sends h k).onQuot)
  (fun a b => by
    apply (S a b).proj_epic.cancel.mp
    simp)
  (fun {a b _ _ _ _} h k l m => by
    apply (S a b).proj_epic.cancel.mp
    rw [← Mor.seq_assoc, Mor.Sends.proj_onQuot, Mor.seq_assoc, Mor.Sends.proj_onQuot,
      Mor.Sends.proj_onQuot, ← Mor.seq_assoc, X.ch_trans h k l m])

def incl : Mor H.obj X := mkMor (fun a b => (S a b).incl) fun h k => by
  unfold obj
  rw [mkLE_ch _ _ _ _ h k, Mor.Sends.restrict_incl]

def proj : Mor X H.quot := mkMor (fun a b => (S a b).proj) fun h k => by
  unfold quot
  rw [mkLE_ch _ _ _ _ h k, Mor.Sends.proj_onQuot]

@[simp] theorem seg_incl (a b) : H.incl.seg a b = (S a b).incl := rfl
@[simp] theorem seg_proj (a b) : H.proj.seg a b = (S a b).proj := rfl

end IsSub

theorem isSub_ker (f : Mor X Y) : IsSub X (fun a b => (f.seg a b).ker) := by
  rintro a b c d h k _ ⟨x,hx,rfl⟩
  rw [Mor.mem_ker] at *
  rw [← Mor.seq_apply, f.seg_nat h k, Mor.seq_apply, hx, Mor.map_zero]

theorem isSub_range (f : Mor X Y) : IsSub Y (fun a b => (f.seg a b).range) := by
  rintro a b c d h k _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact ⟨_, by rw [← Mor.seq_apply (f.seg a b), ← f.seg_nat h k, Mor.seq_apply]⟩

variable (C) in
@[instance_reducible]
def model : ModelA (Win C) where
  El X := ∀ a b, El (X a b)
  act f :=
    { toFun := fun x a b => f.seg a b (x a b)
      map_zero' := by ext; exact Mor.map_zero _
      map_add' := by intros; ext; exact Mor.map_add _ _ _ }
  act_aid x := by ext; exact Mor.aid_apply _
  act_seq f g x := by ext; exact Mor.seq_apply _ _ _
  act_add f g x := by ext; exact Mor.add_apply _ _ _

private def single {a b} (x : El (X a b)) : (model C).El X :=
  fun c d => if h : a = c ∧ b = d then h.1 ▸ h.2 ▸ x else 0

private theorem single_self {a b} (x : El (X a b)) : single x a b = x := by simp [single]

private theorem act_single (f : Mor X Y) {a b} (x : El (X a b)) :
    (model C).act f (single x) = single (f.seg a b x) := by
  funext c d
  change f.seg c d (single x c d) = _
  unfold single
  split
  · rename_i h
    rcases h with ⟨rfl,rfl⟩
    rfl
  · simp

private theorem inj (f : Mor X Y) :
    Function.Injective ((model C).act f) ↔ ∀ a b, (f.seg a b).Monic := by
  constructor
  · intro h a b x y he
    have : single x = single y := h (by rw [act_single, act_single, he])
    rw [← single_self x, this, single_self]
  · intro h x y he
    funext a b
    exact h a b (congrFun (congrFun he a) b)

private theorem ran (f : Mor X Y) (y : (model C).El Y) :
    (∃ x, (model C).act f x = y) ↔ ∀ a b, ∃ x, f.seg a b x = y a b := by
  constructor
  · rintro ⟨x,rfl⟩ a b
    exact ⟨x a b, rfl⟩
  · intro h
    choose x hx using h
    exact ⟨x, funext fun a => funext (hx a)⟩

private theorem surj (f : Mor X Y) :
    Function.Surjective ((model C).act f) ↔ ∀ a b, (f.seg a b).Epic := by
  constructor
  · intro h a b y
    rw [← single_self y]
    exact (ran _ _).mp (h _) a b
  · exact fun h y => (ran _ _).mpr fun a b => h a b _

private theorem exactness (f : Mor X Y) (g : Mor Y Z) :
    (∀ y, (model C).act g y = 0 ↔ ∃ x, (model C).act f x = y) ↔
    ∀ a b, ExactA (f.seg a b) (g.seg a b) := by
  constructor
  · intro h a b y
    constructor
    · intro hy
      have : (model C).act g (single y) = 0 := by
        rw [act_single, hy]
        funext c d
        unfold single
        split
        · rename_i h'
          rcases h' with ⟨rfl,rfl⟩
          rfl
        · rfl
      rw [← single_self y]
      exact (ran _ _).mp ((h _).mp this) a b
    · rintro ⟨x,rfl⟩
      have he := (h _).mpr ⟨single x, act_single f x⟩
      rw [act_single] at he
      rw [← single_self (g.seg a b _), he]
      rfl
  · intro h y
    rw [ran, funext_iff]
    exact forall_congr' fun a => funext_iff.trans (forall_congr' fun b => h a b _)

instance : Abel (Win C) where
  model := model C
  good := {
    faithful := fun f g h => Mor.seg_ext fun a b => Mor.ext fun x => by
      rw [← single_self x]
      exact congrFun (congrFun (h (single x)) a) b
    hasKer := fun f => by
      refine ⟨_, (isSub_ker f).incl, (inj _).mpr fun _ _ => Sb.incl_monic _,
        (exactness _ _).mpr fun _ _ => ExactA.iff_range.mpr (Sb.range_incl _)⟩
    hasCoker := fun f => by
      refine ⟨_, (isSub_range f).proj, (surj _).mpr fun _ _ => Sb.proj_epic _,
        (exactness _ _).mpr fun _ _ => ExactA.iff_range.mpr (Sb.ker_proj _).symm⟩
    reflects := fun f h => by
      let e := mkIso (fun a b =>
        (((inj _).mp h.1 a b).isIso ((surj _).mp h.2 a b)).iso)
        f.seg_nat
      have : e.hom = f := Mor.seg_ext fun _ _ => rfl
      rw [← this]
      exact ⟨_, e.hom_inv, e.inv_hom⟩
  }

theorem monic_iff (f : Mor X Y) : f.Monic ↔ ∀ a b, (f.seg a b).Monic := inj _
theorem epic_iff (f : Mor X Y) : f.Epic ↔ ∀ a b, (f.seg a b).Epic := surj _
theorem exact_iff (f : Mor X Y) (g : Mor Y Z) :
    ExactA f g ↔ ∀ a b, ExactA (f.seg a b) (g.seg a b) := exactness _ _

theorem short_iff (f : Mor X Y) (g : Mor Y Z) :
    ShortExactA f g ↔ ∀ a b, ShortExactA (f.seg a b) (g.seg a b) :=
  ⟨fun h a b => ⟨(monic_iff _).mp h.monic a b, (exact_iff _ _).mp h.exact a b,
      (epic_iff _).mp h.epic a b⟩,
    fun h => ⟨(monic_iff _).mpr fun a b => (h a b).monic, (exact_iff _ _).mpr fun a b =>
        (h a b).exact, (epic_iff _).mpr fun a b => (h a b).epic⟩⟩

theorem IsSub.short {S : ∀ a b, Sb (X a b)} (H : IsSub X S) :
    ShortExactA H.incl H.proj := (short_iff _ _).mpr fun _ _ => Sb.short _

variable {D : Ac} [Abel D]

variable (C) in
theorem exact_eval (a b) : (eval C a b).Exact :=
  fun _ _ _ _ _ h => (short_iff _ _).mp h a b

theorem exact_map {F : AF C D} (h : F.Exact) : (map F).Exact :=
  fun _ _ _ _ _ h' => (short_iff _ _).mpr fun a b => h ((short_iff _ _).mp h' a b)

variable (C) in
theorem exact_reindex (t : ℝ → ℝ) (ht : Monotone t) : (reindex C t ht).Exact :=
  fun _ _ _ _ _ h => (short_iff _ _).mpr fun _ _ => (short_iff _ _).mp h _ _

variable (C) in
theorem exact_shift (s) : (shift C s).Exact := exact_reindex ..

end OAI.NumberTheory.Langlands.Win
