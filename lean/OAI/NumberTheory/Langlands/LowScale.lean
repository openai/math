module

public import OAI.NumberTheory.Langlands.ScaleCloud
public import OAI.NumberTheory.Langlands.Low.Dock

/-!
# Scaling passive windows
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

section
variable {C : Ac} [Abel C] [Measured C] {a : ℝ} (ha : 0 < a) {X : C}

set_option backward.isDefEq.respectTransparency.types false in
theorem dist_bump (p q : Sb X) :
    @dist (Sb (C := C.bump ha) X) _ p q = dist p q / a := by
  change ((len C).sb p / a - (len C).sb (p ⊓ q) / a) +
    ((len C).sb q / a - (len C).sb (q ⊓ p) / a) = _
  rw [← sub_div, ← sub_div, ← add_div]
  rfl
end

variable [Wires.ExtensionKit.{0,0}]

namespace Cloud

variable (B : Cloud) {a : ℝ} (ha : 0 < a) {X : B.N} {d : ℝ}

theorem scale_cyl (p : Sb (B.W.eval (a*d) X)) (Y : B.N) :
    (B.scale a ha).R.cyl (d := d) Y p = B.R.cyl Y p := by
  obtain ⟨Z, f, rfl⟩ := B.W.X_range_surj p
  exact ((B.scale a ha).R.cyl_range ..).trans (B.R.cyl_range _ (B.W.coeff f (a*d))).symm

theorem scale_moveSb (m) (p : Sb (B.W.eval (a*d) X)) :
    (B.scale a ha).R.moveSb (d := d) m p = B.R.moveSb m p := by
  obtain ⟨Z, f, rfl⟩ := B.W.X_range_surj p
  exact ((B.scale a ha).R.moveSb_range ..).trans (B.R.moveSb_range _ (B.W.coeff f (a*d))).symm

end Cloud

namespace Low.Flame

open CategoryTheory.Langlands

variable {B : Cloud} [B.Central] {C : Ac.{0}} [Abel C] [Measured C]
  [TauDepth C] [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {F : TFun B.N (FB C)} (L : Candle B F)

variable (a : ℝ) (ha : 0 < a)

/-- The passive layer after a scale change. -/
def scale : Flame (B.scale a ha) F (.scaled a ha) where
  link {d} hd :=
    let old := L.link (mul_pos ha hd)
    { e := {
        toHom := old.e.toHom
        app_cyl Y X p := by
          exact (L.cut_wr (mul_pos ha hd) p Y).trans (B.scale_cyl ha _ Y).symm
        rk_app p := by
          change (len B.C).sb (old.e.sb p) / a / d = _
          rw [div_div]
          exact L.len_cut_div (mul_pos ha hd) p
      }
      free {_} U {_ _} h := by
        exact (B.scale_moveSb ha ..).trans ((old.free U h).trans (B.scale_moveSb ha ..).symm)
      replica {_} p {m n} h := by
        obtain ⟨U, hU⟩ := old.replica p h
        refine ⟨U, ?_⟩
        change @dist (Sb (C := B.C.bump ha) _) _ p (old.e.sb U) ≤
          @dist (Sb (C := B.C.bump ha) _) _
            ((B.scale a ha).R.moveSb (d := d) m p) ((B.scale a ha).R.moveSb (d := d) n p)
        erw [dist_bump (C := B.C), dist_bump (C := B.C), B.scale_moveSb, B.scale_moveSb]
        exact div_le_div_of_nonneg_right hU ha.le }
  down_push hd le := L.down_push (mul_pos ha hd) ((Units.scaled a ha).mono le)
  down_pull hd le := L.down_pull (mul_pos ha hd) ((Units.scaled a ha).mono le)
  map_tau hd s := L.map_tau (mul_pos ha hd) (a*s)
  product hd := L.product (mul_pos ha hd)

theorem scale_cut {d} (hd : 0 < d) {X} (U : Sb (win (a*d) (F X))) :
    (L.scale a ha).cut hd U = L.cut (mul_pos ha hd) U := rfl

end Low.Flame
end OAI.NumberTheory.Langlands
