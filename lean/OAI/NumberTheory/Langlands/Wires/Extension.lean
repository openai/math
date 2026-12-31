module

public import OAI.NumberTheory.Langlands.Wires.MatMap
public import OAI.NumberTheory.Langlands.OfCategory
public import OAI.NumberTheory.Langlands.RawPP.Over
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Extension on subobjects and arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Wires.MatMap.Extension

open scoped Ac

universe u v

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
variable {W : Wires N C} {V : Wires M D}
variable {F : AF N M} {f : W.MatMap V F} (K : f.Extension)
variable {X Y Z : N} {c d b : ℝ}

@[simp]
theorem arr_aid (d) (X : N) :
    K.arr (aid (W.eval d X)) = aid (V.eval d (F X)) := by
  rw [← W.coeff_aid, arr_coeff, app_aid, coeff_aid]

@[simp]
theorem arr_eval (d) (a : Mor X Y) :
    K.arr ((W.eval d).map a) = (V.eval d).map (F.map a) := by
  rw [← W.coeff_wire, arr_coeff, app_wire, coeff_wire]

@[simp]
theorem arr_seq (a : Mor (W.eval d X) (W.eval c Y)) (b' : Mor (W.eval c Y) (W.eval b Z)) :
    K.arr (a ≫ₐ b') = K.arr a ≫ₐ K.arr b' := by
  simp [arr]

@[simp]
theorem arr_zero (d c) (X Y : N) :
    K.arr (0 : Mor (W.eval d X) (W.eval c Y)) = 0 := by
  simp [arr]

@[simp]
theorem arr_add (a a' : Mor (W.eval d X) (W.eval c Y)) :
    K.arr (a + a') = K.arr a + K.arr a' := by
  simp [arr, Mor.add_seq, Mor.seq_add]

@[simp]
theorem sub_top (d) (X : N) :
    K.sub (⊤ : Sb (W.eval d X)) = ⊤ := by
  rw [sub, AF.sub_top, Mor.push_top, (K.e d X).hom_epic.range]

@[simp]
theorem sub_bot (d) (X : N) :
    K.sub (⊥ : Sb (W.eval d X)) = ⊥ := by
  rw [sub, AF.sub_bot, Mor.push_bot]

@[simp]
theorem sub_sup (p q : Sb (W.eval d X)) :
    K.sub (p ⊔ q) = K.sub p ⊔ K.sub q := by
  rw [sub, sub, sub, K.exact.sub_sup, Mor.push_sup]

@[simp]
theorem sub_inf (p q : Sb (W.eval d X)) :
    K.sub (p ⊓ q) = K.sub p ⊓ K.sub q := by
  rw [sub, sub, sub, K.exact.sub_inf, (K.e d X).hom_monic.push_inf]

theorem sub_mono : Monotone (K.sub (X := X) (d := d)) :=
  fun _ _ h => inf_eq_left.mp (by rw [← sub_inf, inf_eq_left.mpr h])

@[simp]
theorem sub_push (a : Mor (W.eval d X) (W.eval c Y)) (p : Sb (W.eval d X)) :
    K.sub (a.push p) = (K.arr a).push (K.sub p) := by
  rw [sub, sub, K.exact.sub_push, ← Mor.seq_push, ← Mor.seq_push, arr, IsoA.hom_inv_seq]

@[simp]
theorem sub_pull (a : Mor (W.eval d X) (W.eval c Y)) (p : Sb (W.eval c Y)) :
    K.sub (a.pull p) = (K.arr a).pull (K.sub p) := by
  rw [sub, sub, K.exact.sub_pull, arr, Mor.seq_pull, Mor.seq_pull,
    (K.e c Y).hom_monic.pull_push, IsoA.push_eq_pull]

@[simp]
theorem sub_range (a : Mor (W.eval d X) (W.eval c Y)) :
    K.sub a.range = (K.arr a).range := by
  rw [← Mor.push_top, sub_push, sub_top, Mor.push_top]

@[simp]
theorem sub_ker (a : Mor (W.eval d X) (W.eval c Y)) :
    K.sub a.ker = (K.arr a).ker := by
  rw [← Mor.pull_bot, sub_pull, sub_bot, Mor.pull_bot]

/-- Cut hom at each width. -/
def pp (d : ℝ) : (W.eval d).pp.Over F (V.eval d).pp.toRawPP where
  app := K.sub
  app_top := K.sub_top d _
  app_bot := K.sub_bot d _
  app_sup := K.sub_sup
  app_inf := K.sub_inf
  app_map a p := (K.sub_push ((W.eval d).map a) p).trans (by rw [arr_eval]; rfl)
  app_pre a p := (K.sub_pull ((W.eval d).map a) p).trans (by rw [arr_eval]; rfl)

theorem pp_app (p : (W.eval d).pp.pred X) : K.pp d p = K.sub p := rfl

variable [W.Rich] [ExtensionKit.{u,v}]

theorem sb_sub {r} (h : f.Scales r) (p : Sb (W.eval d X)) :
    (len D).sb (K.sub p) = (len C).sb p * r := by
  rw [sub, Length.sb_push_monic _ (IsoA.hom_monic _), AF.sub, ← Length.rk,
    Length.rk_monic _ (K.exact.map_monic p.incl_monic), K.len_fn h]
  rfl

theorem rk_arr {r} (h : f.Scales r) (a : Mor (W.eval d X) (W.eval c Y)) :
    (len D).rk (K.arr a) = (len C).rk a * r := by
  rw [Length.rk, ← sub_range, K.sb_sub h, ← Length.rk]

theorem sub_le_sub {r} (h : f.Scales r) (hr : r ≠ 0) {p q : Sb (W.eval d X)} :
    K.sub p ≤ K.sub q ↔ p ≤ q := by
  refine ⟨fun hpq => ?_, fun hpq => K.sub_mono hpq⟩
  apply inf_eq_left.mp
  apply (len_faithful C).sb_eq inf_le_left
  apply mul_right_cancel₀ hr
  rw [← K.sb_sub h, ← K.sb_sub h, sub_inf, inf_eq_left.mpr hpq]

theorem sub_injective {r} (h : f.Scales r) (hr : r ≠ 0) :
    Function.Injective (K.sub (X := X) (d := d)) :=
  fun _ _ e => le_antisymm ((K.sub_le_sub h hr).mp e.le) ((K.sub_le_sub h hr).mp e.ge)

theorem arr_injective {r} (h : f.Scales r) (hr : r ≠ 0) :
    Function.Injective (K.arr (X := X) (Y := Y) (d := d) (c := c)) := by
  intro a a' e
  have e' : K.arr (a - a') = 0 := add_right_cancel (by
    rw [← K.arr_add (a - a') a', sub_add_cancel, zero_add, e])
  apply sub_eq_zero.mp
  rw [← (len_faithful C).rk_eq_zero]
  apply mul_right_cancel₀ hr
  rw [← K.rk_arr h, e', Length.rk_zero, zero_mul]

end OAI.NumberTheory.Langlands.Wires.MatMap.Extension

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac

universe u v

variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C]
variable {M D : Ac.{v}} [Abel D] [Depths D] [Measured D]
variable {W : Wires N C} {V : Wires M D} [ExtensionKit.{u,u}] [W.Rich]
variable {X Y : N} {c d b : ℝ}

/-- Present a mixed-width arrow as a coefficient after enlarging the source. -/
theorem X_arrow (W : Wires N C) [W.Rich] (a : Mor (W.eval d X) (W.eval c Y))
    (h : d ≤ b) (h' : c ≤ b) :
    ∃ f : W.Mat X Y, W.down h X ≫ₐ a = W.down h' X ≫ₐ W.coeff f c := by
  have hp := Depths.push_D_le c (W.down h X ≫ₐ a)
  rw [← W.down_ker h', ← W.down_ker (le_refl c), down_refl, Mor.ker_aid,
    Mor.push_le_iff, Mor.pull_bot] at hp
  obtain ⟨g, hg⟩ := (W.down_epic h' X).exists_desc _ hp
  obtain ⟨f, rfl⟩ := W.X_coeff_surj g
  exact ⟨f, hg.symm⟩

omit [ExtensionKit] [W.Rich] in
theorem MatMap.Extension.arr_of_down {F : AF N M} {f : W.MatMap V F}
    (K : f.Extension) {a : Mor (W.eval d X) (W.eval c Y)}
    {h : d ≤ b} {h' : c ≤ b} {g : W.Mat X Y}
    (hg : W.down h X ≫ₐ a = W.down h' X ≫ₐ W.coeff g c) :
    V.down h (F X) ≫ₐ K.arr a = V.down h' (F X) ≫ₐ V.coeff (f.app g) c := by
  simpa using congrArg K.arr hg

theorem MatMap.Extension.arr_unique {F : AF N M} {f : W.MatMap V F}
    (K J : f.Extension) (a : Mor (W.eval d X) (W.eval c Y)) : K.arr a = J.arr a := by
  obtain ⟨g, hg⟩ := W.X_arrow a (le_max_left d c) (le_max_right d c)
  apply (V.down_epic (le_max_left d c) (F X)).cancel.mp
  rw [K.arr_of_down hg, J.arr_of_down hg]

end OAI.NumberTheory.Langlands.Wires
