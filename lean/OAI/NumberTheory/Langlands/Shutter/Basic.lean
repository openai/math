module

public import OAI.NumberTheory.Langlands.Sb.Project

/-!
# Shutters

Binary decompositions (projections). Compatible combinations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]

structure Shutter (X : C) where
  lit : Sb X
  dim : Sb X
  split : IsCompl lit dim

namespace Shutter

variable {X : C} (a b c : Shutter X) {U V : Sb X} {x : El X}

@[ext] lemma ext {a b : Shutter X} (h : a.lit = b.lit) (k : a.dim = b.dim) : a = b := by
  cases a; cases b
  congr
instance : PartialOrder (Shutter X) where
  le a b := a.lit ≤ b.lit ∧ b.dim ≤ a.dim
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, k.2.trans h.2⟩
  le_antisymm _ _ h k := ext (h.1.antisymm k.1) (k.2.antisymm h.2)

instance : BoundedOrder (Shutter X) where
  top := ⟨⊤, ⊥, isCompl_top_bot⟩
  bot := ⟨⊥, ⊤, isCompl_bot_top⟩
  le_top _ := ⟨le_top, bot_le⟩
  bot_le _ := ⟨bot_le, le_top⟩

instance : Compl (Shutter X) := ⟨fun a => ⟨_, _, a.split.symm⟩⟩

@[simp] lemma lit_compl : aᶜ.lit = a.dim := rfl
@[simp] lemma dim_compl : aᶜ.dim = a.lit := rfl
@[simp] lemma lit_top : (⊤ : Shutter X).lit = ⊤ := rfl
@[simp] lemma lit_bot : (⊥ : Shutter X).lit = ⊥ := rfl
@[simp] lemma dim_top : (⊤ : Shutter X).dim = ⊥ := rfl

@[simp] lemma dim_bot : (⊥ : Shutter X).dim = ⊤ := rfl

@[simp] lemma compl_compl : aᶜᶜ = a := rfl

@[simp] lemma lit_inf_dim : a.lit ⊓ a.dim = ⊥ := a.split.inf_eq_bot
@[simp] lemma lit_sup_dim : a.lit ⊔ a.dim = ⊤ := a.split.sup_eq_top

def iris : Mor X X := a.lit.project a.dim a.split

lemma iris_mem (x) : a.iris x ∈ a.lit := Sb.project_mem ..

@[simp] lemma iris_self : a.iris x = x ↔ x ∈ a.lit := Sb.project_eq_self _
@[simp] lemma iris_zero : a.iris x = 0 ↔ x ∈ a.dim := Sb.project_eq_zero _
lemma iris_compl (x) : aᶜ.iris x = x - a.iris x := Sb.project_symm_apply ..
@[simp] lemma range_iris : a.iris.range = a.lit := Sb.range_project _
@[simp] lemma ker_iris : a.iris.ker = a.dim := Sb.ker_project _

def castOn (U) := a.iris.push U
lemma cast_mono : Monotone a.castOn := a.iris.push_mono

@[simp] lemma cast_bot : a.castOn ⊥ = ⊥ := a.iris.push_bot
@[simp] lemma cast_top : a.castOn ⊤ = a.lit := a.iris.push_top.trans a.range_iris
lemma cast_sup (U V) : a.castOn (U ⊔ V) = a.castOn U ⊔ a.castOn V := a.iris.push_sup ..

lemma cast_lit (U) : a.castOn U ≤ a.lit := a.cast_top ▸ a.cast_mono le_top

lemma inf_cast (U) : a.lit ⊓ U ≤ a.castOn U :=
 fun _ hx => ⟨_, hx.2, a.iris_self.mpr hx.1⟩

lemma le_cast_sup (U) : U ≤ a.castOn U ⊔ aᶜ.castOn U := by
  intro x hx
  exact Sb.mem_sup_iff.mpr ⟨_, ⟨_,hx,rfl⟩, ⟨_,hx,a.iris_compl _⟩⟩

lemma le_cast_sup_dim (U) : U ≤ a.castOn U ⊔ a.dim :=
  (a.le_cast_sup U).trans (sup_le_sup_left (aᶜ.cast_lit _) _)

/-- Invariant subobject. -/
def Keeps (U : Sb X) := a.castOn U ≤ U

lemma keeps_iff : a.Keeps U ↔ a.iris.Sends U U := Mor.sends_iff_push.symm

variable {a b c}

lemma Keeps.compl (h : a.Keeps U) : aᶜ.Keeps U := by
  rw [keeps_iff] at *
  intro x hx
  rw [a.iris_compl]
  exact U.sub_mem hx (h hx)

@[simp] lemma keeps_compl : aᶜ.Keeps U ↔ a.Keeps U := ⟨fun h => h.compl, Keeps.compl⟩

lemma Keeps.cast_eq (h : a.Keeps U) : a.castOn U = a.lit ⊓ U :=
  le_antisymm (le_inf (a.cast_lit U) h) (a.inf_cast U)

lemma Keeps.split (h : a.Keeps U) : a.lit ⊓ U ⊔ a.dim ⊓ U = U := by
  refine le_antisymm (sup_le inf_le_right inf_le_right) ?_
  simpa [h.cast_eq, h.compl.cast_eq] using a.le_cast_sup U

lemma Keeps.sup (h : a.Keeps U) (k : a.Keeps V) : a.Keeps (U ⊔ V) := by
  rw [Keeps, cast_sup]
  exact sup_le_sup h k

lemma Keeps.inf (h : a.Keeps U) (k : a.Keeps V) : a.Keeps (U ⊓ V) :=
  le_inf ((a.cast_mono inf_le_left).trans h) ((a.cast_mono inf_le_right).trans k)

lemma keeps_lit_le (h : a.lit ≤ U) : a.Keeps U := (a.cast_lit _).trans h

lemma cast_eq_of_le (h : U ≤ a.lit) : a.castOn U = U := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rwa [a.iris_self.mpr (h hx)]
  · simpa [h] using a.inf_cast U

lemma keeps_le_lit (h : U ≤ a.lit) : a.Keeps U := (cast_eq_of_le h).le

lemma keeps_dim_le (h : a.dim ≤ U) : a.Keeps U := keeps_compl.mp (keeps_lit_le h)
lemma keeps_le_dim (h : U ≤ a.dim) : a.Keeps U := keeps_compl.mp (keeps_le_lit h)

lemma keeps_of_split (h : U ≤ a.lit ⊓ U ⊔ a.dim ⊓ U) : a.Keeps U := by
  rw [h.antisymm (sup_le inf_le_right inf_le_right)]
  exact (keeps_le_lit inf_le_left).sup (keeps_le_dim inf_le_left)

@[simp] lemma keeps_top (a : Shutter X) : a.Keeps ⊤ := le_top
@[simp] lemma keeps_bot (a : Shutter X) : a.Keeps ⊥ := keeps_le_lit bot_le

lemma cast_eq (a : Shutter X) (U) : a.castOn U = a.lit ⊓ (U ⊔ a.dim) := by
  rw [← (keeps_dim_le (a:=a) (U:=U⊔_) le_sup_right).cast_eq, cast_sup,
    (keeps_dim_le le_rfl).cast_eq]
  simp

@[simp] lemma cast_eq_bot : a.castOn U = ⊥ ↔ U ≤ a.dim := by
  rw [castOn, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, ker_iris]

@[simp] lemma top_cast (U : Sb X) : (⊤ : Shutter X).castOn U = U := cast_eq_of_le le_top

@[simp] lemma bot_cast (U : Sb X) : (⊥ : Shutter X).castOn U = ⊥ := cast_eq_bot.mpr le_top

abbrev Compat (a b : Shutter X) := a.Keeps b.lit ∧ a.Keeps b.dim

lemma Compat.comm (h : a.Compat b) : b.iris ≫ₐ a.iris = a.iris ≫ₐ b.iris :=
  Sb.project_natural _ _ (a.keeps_iff.mp h.1) (a.keeps_iff.mp h.2)

lemma Compat.cast_comm (h : a.Compat b) (U) :
    a.castOn (b.castOn U) = b.castOn (a.castOn U) := by
  unfold castOn
  rw [← Mor.seq_push, ← Mor.seq_push, h.comm]

lemma Compat.compl_left (h : a.Compat b) : aᶜ.Compat b := ⟨h.1.compl,h.2.compl⟩
lemma Compat.compl_right (h : a.Compat b) : a.Compat bᶜ := ⟨h.2,h.1⟩

private lemma Compat.right (h : a.Compat b) : b.Keeps a.lit := by
  rw [Keeps, ← a.cast_top, ← h.cast_comm, a.cast_top]
  exact a.cast_lit _

lemma Compat.symm (h : a.Compat b) : b.Compat a := ⟨h.right, h.compl_left.right⟩

lemma compat_of_le (h : a ≤ b) : a.Compat b := ⟨keeps_lit_le h.1,keeps_le_dim h.2⟩

@[simp] lemma compat_self (a : Shutter X) : a.Compat a := compat_of_le le_rfl

lemma Compat.le_iff (h : a.Compat b) : a ≤ b ↔ a.lit ≤ b.lit := by
  refine ⟨fun k => k.1, fun k => ⟨k, cast_eq_bot.mp ?_⟩⟩
  rw [h.2.cast_eq]
  exact le_bot_iff.mp ((inf_le_inf_right _ k).trans b.lit_inf_dim.le)

lemma Compat.cast_lit (h : a.Compat b) (U) : a.castOn (b.castOn U) ≤ a.lit ⊓ b.lit :=
  le_inf (a.cast_lit _) (by rw [h.cast_comm]; apply b.cast_lit)

lemma Compat.split (h : a.Compat b) :
    IsCompl (a.lit ⊓ b.lit) (a.dim ⊔ b.dim) := by
  constructor
  · rw [disjoint_iff]
    set w := _ ⊓ (a.dim ⊔ b.dim)
    rw [← cast_eq_of_le (a:=a) (U:=w) (inf_le_left.trans inf_le_left)]
    refine cast_eq_bot.mpr ?_
    rw [← cast_eq_of_le (a:=b) (U:=w) (inf_le_left.trans inf_le_right)]
    refine (b.cast_mono (show w ≤ _ from inf_le_right)).trans ?_
    rw [cast_sup, cast_eq_bot.mpr le_rfl, sup_bot_eq]
    exact h.symm.2
  · rw [codisjoint_iff, ←top_le_iff, ← b.lit_sup_dim]
    apply sup_le _ (le_sup_right.trans le_sup_right)
    nth_rw 1 [← h.1.split]
    exact sup_le le_sup_left (inf_le_left.trans (le_sup_left.trans le_sup_right))

def Compat.both (h : a.Compat b) : Shutter X := ⟨_,_,h.split⟩

namespace Compat
variable (h : a.Compat b)
@[simp] lemma both_lit : h.both.lit = a.lit ⊓ b.lit := rfl
@[simp] lemma both_dim : h.both.dim = a.dim ⊔ b.dim := rfl
lemma both_left : h.both ≤ a := ⟨inf_le_left,le_sup_left⟩
lemma both_right : h.both ≤ b := ⟨inf_le_right,le_sup_right⟩

lemma both_iris : h.both.iris = b.iris ≫ₐ a.iris := by
  apply Mor.ext; intro x; rw [Mor.seq_apply]
  refine (Sb.project_eq_iff h.both.split).mpr ⟨⟨a.iris_mem _,?_⟩,?_⟩
  · exact a.keeps_iff.mp h.1 (b.iris_mem _)
  · simp only [both_dim]
    exact Sb.mem_sup_iff.mpr ⟨_, Sb.sub_project_mem a.split (b.iris x), by
      simp only [iris,sub_sub_sub_cancel_right]
      exact Sb.sub_project_mem _ _⟩

lemma both_cast (U) : h.both.castOn U = a.castOn (b.castOn U) := by
  simp [castOn,both_iris,Mor.seq_push]

lemma both_keeps (ha : a.Keeps U) (hb : b.Keeps U) : h.both.Keeps U := by
  rw [Keeps,h.both_cast]
  exact (a.cast_mono hb).trans ha

lemma both_compat (ha : a.Compat c) (hb : b.Compat c) : h.both.Compat c :=
  ⟨h.both_keeps ha.1 hb.1, h.both_keeps ha.2 hb.2⟩

def either : Shutter X := (h.compl_left.compl_right.both)ᶜ
@[simp] lemma either_lit : h.either.lit = a.lit ⊔ b.lit := rfl

@[simp] lemma either_dim : h.either.dim = a.dim ⊓ b.dim := rfl
lemma either_keeps (ha : a.Keeps U) (hb : b.Keeps U) : h.either.Keeps U :=
  (h.compl_left.compl_right.both_keeps ha.compl hb.compl).compl

end Compat

end OAI.NumberTheory.Langlands.Shutter
