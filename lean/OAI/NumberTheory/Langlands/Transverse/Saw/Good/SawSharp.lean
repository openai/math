module

public import OAI.NumberTheory.Langlands.Transverse.Saw
public import OAI.NumberTheory.Langlands.WireSys.FromFlatOp

/-!
# Rulers chart cuts, in either orientation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

namespace Saw.Good

variable {X Y : C} {T : WireSys C} {s : Saw X Y} {p : T.pred X}

theorem row (h : s.Good T.mass) (hp : T.FromFlat p) :
    T.map (s.row (rk p)) (T.ten.cyl Y p) = ⊤ ∧
    T.mass (s.target (rk p)) = rk (T.ten.cyl Y p) := by
  obtain ⟨S,e,q,rfl,hq⟩ := hp
  obtain ⟨a,b⟩ := h S (funext e.mass_eq) q hq
  rw [e.rk_app, ← e.app_cyl, ← e.app_map]
  exact ⟨a ▸ e.app_top, by rw [← e.mass_eq, b, e.rk_app]⟩


theorem col {s : Saw X.op Y.op} (h : s.Good T.op.mass) (hp : T.FromFlat p) :
    T.pre (s.row (T.mass X - rk p)).unop (T.ten.cyl Y p) = ⊥ ∧
    T.mass (s.target (T.mass X - rk p)).unop = T.mass (X ⊗ₒ Y) - rk (T.ten.cyl Y p) := by
  obtain ⟨a,b⟩ := h.row hp.to_op
  rw [T.rk_toOp] at a b
  exact ⟨a, (T.mass_op (s.target _).unop).symm.trans (b.trans (T.rk_toOp (T.ten.cyl Y p)))⟩

end Saw.Good
end OAI.NumberTheory.Langlands.Transverse
