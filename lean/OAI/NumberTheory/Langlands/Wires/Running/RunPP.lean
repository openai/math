module

public import OAI.NumberTheory.Langlands.Wires.Running.RunMap
public import OAI.NumberTheory.Langlands.Wires.Extension
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Running cut operations at a width

Whiskering and renaming cuts via extension. These respect the action of
all arrows; thus are computed on ranges of coefficients. Running gives
a tensor structure at each width.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires.Running

open scoped Ac

universe u

variable {N C : Ac.{u}} [Tensor N] [Abel C] [Depths C] [Measured C]
variable [ExtensionKit.{u,u}] {W : Wires N C} [W.Rich]
variable {S : Store} (R : W.Running S) {X Y : N} {c d : ℝ}

section
variable (Z : N)

theorem whiskEx_arr (a : Mor (W.eval d X) (W.eval d Y)) :
    (R.whiskEx Z).arr a = (R.activeAt d).wr a Z := by
  obtain ⟨f, rfl⟩ := W.X_coeff_surj a
  exact ((R.whiskEx Z).arr_coeff d f).trans (R.coeff_wr f Z d)

@[simp] theorem cyl_top (d) (X : N) :
    R.cyl Z (⊤ : Sb (W.eval d X)) = ⊤ :=
  (R.whiskEx Z).sub_top d X

@[simp] theorem cyl_bot (d) (X : N) :
    R.cyl Z (⊥ : Sb (W.eval d X)) = ⊥ :=
  (R.whiskEx Z).sub_bot d X

@[simp] theorem cyl_sup (p q : Sb (W.eval d X)) :
    R.cyl Z (p ⊔ q) = R.cyl Z p ⊔ R.cyl Z q :=
  (R.whiskEx Z).sub_sup p q

@[simp] theorem cyl_inf (p q : Sb (W.eval d X)) :
    R.cyl Z (p ⊓ q) = R.cyl Z p ⊓ R.cyl Z q :=
  (R.whiskEx Z).sub_inf p q

theorem cyl_mono : Monotone (R.cyl Z (X := X) (d := d)) :=
  (R.whiskEx Z).sub_mono

theorem cyl_push (a : Mor (W.eval d X) (W.eval d Y)) (p : Sb (W.eval d X)) :
    R.cyl Z (a.push p) = ((R.activeAt d).wr a Z).push (R.cyl Z p) :=
  ((R.whiskEx Z).sub_push a p).trans (by rw [whiskEx_arr]; rfl)

theorem cyl_pull (a : Mor (W.eval d X) (W.eval d Y)) (p : Sb (W.eval d Y)) :
    R.cyl Z (a.pull p) = ((R.activeAt d).wr a Z).pull (R.cyl Z p) :=
  ((R.whiskEx Z).sub_pull a p).trans (by rw [whiskEx_arr]; rfl)

theorem cyl_range (a : Mor (W.eval d X) (W.eval d Y)) :
    R.cyl Z a.range = ((R.activeAt d).wr a Z).range := by
  rw [← Mor.push_top, cyl_push, cyl_top, Mor.push_top]

theorem cyl_ker (a : Mor (W.eval d X) (W.eval d Y)) :
    R.cyl Z a.ker = ((R.activeAt d).wr a Z).ker := by
  rw [← Mor.pull_bot, cyl_pull, cyl_bot, Mor.pull_bot]

@[simp] theorem cyl_push_down (h : c ≤ d) (p : Sb (W.eval d X)) :
    R.cyl Z ((W.down h X).push p) = (W.down h (X ⊗ₒ Z)).push (R.cyl Z p) :=
  ((R.whiskEx Z).sub_push _ p).trans (by rw [MatMap.Extension.arr_down]; rfl)

@[simp] theorem cyl_pull_down (h : c ≤ d) (p : Sb (W.eval c X)) :
    R.cyl Z ((W.down h X).pull p) = (W.down h (X ⊗ₒ Z)).pull (R.cyl Z p) :=
  ((R.whiskEx Z).sub_pull _ p).trans (by rw [MatMap.Extension.arr_down]; rfl)

end

section
variable (m : S.Move)

theorem moveEx_arr (a : Mor (W.eval d X) (W.eval d Y)) :
    (R.moveEx m).arr a = (R.storedAt d).move m a := by
  obtain ⟨f, rfl⟩ := W.X_coeff_surj a
  exact ((R.moveEx m).arr_coeff d f).trans (R.coeff_move m f d)

@[simp] theorem moveSb_top (d) (X : N) :
    R.moveSb m (⊤ : Sb (W.eval d X)) = ⊤ :=
  (R.moveEx m).sub_top d X

@[simp] theorem moveSb_bot (d) (X : N) :
    R.moveSb m (⊥ : Sb (W.eval d X)) = ⊥ :=
  (R.moveEx m).sub_bot d X

@[simp] theorem moveSb_sup (p q : Sb (W.eval d X)) :
    R.moveSb m (p ⊔ q) = R.moveSb m p ⊔ R.moveSb m q :=
  (R.moveEx m).sub_sup p q

@[simp] theorem moveSb_inf (p q : Sb (W.eval d X)) :
    R.moveSb m (p ⊓ q) = R.moveSb m p ⊓ R.moveSb m q :=
  (R.moveEx m).sub_inf p q

theorem moveSb_mono : Monotone (R.moveSb m (X := X) (d := d)) :=
  (R.moveEx m).sub_mono

theorem moveSb_push (a : Mor (W.eval d X) (W.eval d Y)) (p : Sb (W.eval d X)) :
    R.moveSb m (a.push p) = ((R.storedAt d).move m a).push (R.moveSb m p) :=
  ((R.moveEx m).sub_push a p).trans (by rw [moveEx_arr]; rfl)

theorem moveSb_pull (a : Mor (W.eval d X) (W.eval d Y)) (p : Sb (W.eval d Y)) :
    R.moveSb m (a.pull p) = ((R.storedAt d).move m a).pull (R.moveSb m p) :=
  ((R.moveEx m).sub_pull a p).trans (by rw [moveEx_arr]; rfl)

theorem moveSb_range (a : Mor (W.eval d X) (W.eval d Y)) :
    R.moveSb m a.range = ((R.storedAt d).move m a).range := by
  rw [← Mor.push_top, moveSb_push, moveSb_top, Mor.push_top]

theorem moveSb_ker (a : Mor (W.eval d X) (W.eval d Y)) :
    R.moveSb m a.ker = ((R.storedAt d).move m a).ker := by
  rw [← Mor.pull_bot, moveSb_pull, moveSb_bot, Mor.pull_bot]

@[simp] theorem moveSb_push_down (h : c ≤ d) (p : Sb (W.eval d X)) :
    R.moveSb m ((W.down h X).push p) = (W.down h X).push (R.moveSb m p) :=
  ((R.moveEx m).sub_push _ p).trans (by rw [MatMap.Extension.arr_down]; rfl)

@[simp] theorem moveSb_pull_down (h : c ≤ d) (p : Sb (W.eval c X)) :
    R.moveSb m ((W.down h X).pull p) = (W.down h X).pull (R.moveSb m p) :=
  ((R.moveEx m).sub_pull _ p).trans (by rw [MatMap.Extension.arr_down]; rfl)

end

@[simp] theorem sb_cyl (Z : N) (p : Sb (W.eval d X)) :
    (len C).sb (R.cyl Z p) = (len C).sb p * W.rank Z :=
  (R.whiskEx Z).sb_sub (R.whisk_scales Z) p

@[simp] theorem sb_moveSb (m) (p : Sb (W.eval d X)) :
    (len C).sb (R.moveSb m p) = (len C).sb p :=
  ((R.moveEx m).sb_sub (R.move_scales m) p).trans (mul_one _)

theorem cyl_natural {Z} (g : Mor Y Z) (p : Sb (W.eval d X)) :
    ((W.eval d).map (X ◁ₐ g)).push (R.cyl Y p) ≤ R.cyl Z p := by
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  rw [cyl_range, cyl_range, ← Mor.range_seq, Active.wr_natural]
  exact Mor.range_seq_le ..

theorem cyl_assoc (p : Sb (W.eval d X)) (Y Z : N) :
    ((W.eval d).map (tAssoc X Y Z).hom).push (R.cyl Z (R.cyl Y p)) = R.cyl (Y ⊗ₒ Z) p := by
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  rw [cyl_range, cyl_range, cyl_range, ← Mor.range_seq, Active.wr_assoc]
  exact ((W.eval d).iso (tAssoc U Y Z)).hom_epic.range_seq _

theorem cyl_unit (p : Sb (W.eval d X)) :
    ((W.eval d).map (tRUnit X).hom).push (R.cyl (tUnit N) p) = p := by
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  rw [cyl_range, ← Mor.range_seq, Active.wr_unit]
  exact ((W.eval d).iso (tRUnit U)).hom_epic.range_seq _

/-- Tensor on cuts at a width. -/
def tpp (d) : TensorPP (W.eval d).pp.toRawPP where
  cyl Y {_} := R.cyl Y
  cyl_top Y {_} := R.cyl_top Y d _
  cyl_bot Y {_} := R.cyl_bot Y d _
  cyl_sup Y {_} := R.cyl_sup Y
  cyl_inf Y {_} := R.cyl_inf Y
  cyl_map Y := ((R.whiskEx Y).pp d).app_map
  cyl_pre Y := ((R.whiskEx Y).pp d).app_pre
  cyl_nat := R.cyl_natural
  cyl_assoc := R.cyl_assoc
  cyl_unit := R.cyl_unit

theorem tpp_cyl (Z : N) (p : (W.eval d).pp.pred X) :
    (R.tpp d).cyl Z p = R.cyl Z p := rfl

def movePP (d) (m : S.Move) : (W.eval d).pp.Hom (W.eval d).pp.toRawPP :=
  ((R.moveEx m).pp d).toHom

theorem movePP_app (m) (p : (W.eval d).pp.pred X) :
    R.movePP d m p = R.moveSb m p := rfl

@[simp] theorem moveSb_cyl (m) (Z : N) (p : Sb (W.eval d X)) :
    R.moveSb m (R.cyl Z p) = R.cyl Z (R.moveSb m p) := by
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  rw [cyl_range, moveSb_range, moveSb_range, cyl_range, Stored.move_wr]

theorem movePP_compat (d) (m) :
    (R.tpp d).Compat (R.tpp d) (R.movePP d m) :=
  fun Z _ p => R.moveSb_cyl m Z p

@[simp] theorem moveSb_one (p : Sb (W.eval d X)) :
    R.moveSb 1 p = p := by
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  rw [moveSb_range, Stored.move_one]

@[simp] theorem moveSb_mul (m n) (p : Sb (W.eval d X)) :
    R.moveSb (m * n) p = R.moveSb m (R.moveSb n p) := by
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  rw [moveSb_range, moveSb_range, moveSb_range, Stored.move_mul]

def storageSb (d) (X : N) : Storage S (Sb (W.eval d X)) where
  move m := R.moveSb m
  move_one := R.moveSb_one
  move_mul := R.moveSb_mul
  exists_tiny' p := by
    obtain ⟨U, a, rfl⟩ := W.X_range_surj p
    obtain ⟨r, hr, ha⟩ := (R.storedAt d).exists_tiny (W.coeff a d)
    exact ⟨r, hr, fun h => by rw [moveSb_range, moveSb_range, ha h]⟩

@[simp] theorem storageSb_move (m) (p : Sb (W.eval d X)) :
    (R.storageSb d X).move m p = R.moveSb m p := rfl

def SupportsSb (r : S.Region) (p : Sb (W.eval d X)) : Prop :=
  ∀ ⦃m n⦄, S.Agree r m n → R.moveSb m p = R.moveSb n p

theorem supportsSb_iff {r} {p : Sb (W.eval d X)} :
    R.SupportsSb r p ↔ (R.storageSb d X).Supports r p := .rfl

theorem cyl_disjoint {r s} {p : Sb (W.eval d X)} {Z} {g : Mor (W.eval d Y) (W.eval d Z)}
    (hp : R.SupportsSb r p) (hg : (R.storedAt d).Supports s g) (hd : Disjoint r s) :
    ((R.activeAt d).wl X g).push (R.cyl Y p) ≤ R.cyl Z p := by
  obtain ⟨m, n, hmn, hmp, hng⟩ := Storage.exists_apart
    (show (R.storageSb d X).Supports r p from hp)
    (show ((R.storedAt d).storage Y Z).Supports s g from hg) hd
  change R.moveSb m p = p at hmp
  change (R.storedAt d).move n g = g at hng
  obtain ⟨U, a, rfl⟩ := W.X_range_surj p
  have cm := (R.storedAt d).commute_move hmn (W.coeff a d) g
  unfold Active.Commute at cm
  rw [← hmp, ← hng, moveSb_range, cyl_range, cyl_range, ← Mor.range_seq, cm]
  exact Mor.range_seq_le ..

end OAI.NumberTheory.Langlands.Wires.Running
