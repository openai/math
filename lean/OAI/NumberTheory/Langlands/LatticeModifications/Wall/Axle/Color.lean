module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Iris
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle.Chit
public import OAI.NumberTheory.Langlands.AG.Anchor

/-!
# Green operations and anchored test
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle

set_option autoImplicit false

open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}


variable {X Y : Space R.k} {G : GD X} {H : GD Y}
  {τ : Parameter G} {υ : Parameter H}

class GreenLaw (k : Type) [Field k] : Prop where
  zero {X : Space k} {G : GD X} (τ : Parameter G) :
    VHeight.Verdant (0 : VHeight τ)
  pull {X Y : Space k} {G : GD X} {H : GD Y} {τ : Parameter G} {υ : Parameter H}
    {h : VHeight τ} : h.Verdant → Charted Y →
    ∀ {f : Y ⟶ X} (a : υ.Away τ f), (VHeight.pull a h).Verdant

variable {F : FieldOver R.toGround} {t : unitBall F.K}

lemma positive (ne : t ≠ 0) (small : ‖t‖ < 1) :
    0 < F.naturalEnv.val (F.naturalEnv.ι t) := by
  change 0 < -Real.log ‖t‖ / _
  exact div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr ne) small)) zero_lt_one

open VHeight

lemma scope_eq [AnchorAPI R.k] (cx : Charted X)
    {h g : VHeight τ} (hh : h.Verdant) (hg : g.Verdant)
    (ne : t ≠ 0) (small : ‖t‖ < 1) {C : Set X.Pt} (scope : IsLocallyClosed C)
    (test : ∀ y hy, τ.val y = (t : F.ring) → F.naturalEnv.center y ∈ C →
      h F.naturalEnv ⟨y, hy⟩ = g F.naturalEnv ⟨y, hy⟩)
    (A : ValEnv R.k) (x : X A.R) (hx) (mem : A.center x ∈ C) :
    h A ⟨x, hx⟩ = g A ⟨x, hx⟩ := by
  by_cases u : IsUnit (τ.val x)
  · rw [hh.regular.unit x hx u, hg.regular.unit x hx u]
  have hp : 0 < scalar τ A ⟨x, hx⟩ := by
    have hn : A.ι (τ.val x) ≠ 0 := by simpa
    exact lt_of_le_of_ne (A.val_nonneg hn) (fun e => u ((A.val_eq_zero_iff hn).mp e.symm))
  have := ac F
  apply (div_left_inj' hp.ne').mp
  exact AnchorAPI.test (t := τ) cx F.naturalEnv t ne (positive ne small) scope
    (isClosed_eq (continuous_apply ⟨h,.inl hh⟩) (continuous_apply ⟨g,.inl hg⟩))
    (fun y hy e center => congrArg (· / _) (test y hy e center))
    A x hx hp mem

variable [GreenLaw R.k]

lemma green_over (cy : Charted Y) {h : VHeight τ} (hh : h.Verdant) (f : Y ⟶ X) :
    (h.over f).Verdant :=
  GreenLaw.pull hh cy _

lemma green_sip {D : Setting R} {a : Axle D S} {Z : Screen D S}
    (cy : Charted Y) (good : a.Good) (T : Trait S) (f : Y ⟶ Z.space) (c : Y ⟶ land S) :
    (sip a T f c).Verdant :=
  green_over cy good.verdant (sipMap f c)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Axle
