module

public import OAI.NumberTheory.Langlands.WireSys.OpBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pinboard
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.RawPP.Length.LengthExchange

/-!
# Raw arithmetic cash

Move even a dressed vacancy back along an ordinary increment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Foundry

open scoped Ac
open Supply

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  (g : Foundry B S) {W : WireSys B.N}

/-- Rank-one spectator at the increment. -/
abbrev tap (d : Sigils) := (g.src (g.coin d)).carrier

abbrev chute (a d b : Sigils) : Mor (g.coin a ⊗ₒ g.tap d) (g.coin b ⊗ₒ g.tap d) :=
  Palet.plug (g.src _).val (g.lib.mul a d b)

/-- Paid in currency plus spectator. -/
abbrev pad (d : Sigils) {a} (v : B.Cuts S W a) :
    W.op.pred (g.coin a ⊗ₒ g.tap d) :=
  W.op.ten.cyl _ (g.dye a v)

/-- Substitute payment from a larger word. -/
abbrev cash (a d : Sigils) {b} (v : B.Cuts S W b) :
    W.op.pred (g.coin a ⊗ₒ g.tap d) :=
  W.op.pre (g.chute a d b) (g.pad d v)

def hole (a d : Sigils) {b} (v : B.Cuts S W b) : ℝ :=
  gap ⊤ (W.op.map (g.chute a d b) ⊤ ⊔ g.pad d v)

def Stable (W : WireSys B.N) : Prop :=
  g.Ready ∧ W.op.mass = g.rank

variable (a d : Sigils) {b : Sigils} {V : WireSys B.N}

theorem app_pad (e : W.Emb V) (v : B.Cuts S W b) :
    e.op.app (g.pad d v) = g.pad d (e.app v) := by
  unfold pad dye
  erw [e.op.app_cyl, e.op.app_cyl]
  rfl

theorem app_cash (e : W.Emb V) (v : B.Cuts S W b) :
    e.op.app (g.cash a d v) = g.cash a d (e.app v) := by
  unfold cash
  rw [e.op.app_pre, app_pad]

theorem hole_app (e : W.Emb V) (v : B.Cuts S W b) :
    g.hole a d (e.app v) = g.hole a d v := by
  unfold hole
  rw [← e.op.gap_app, e.op.app_sup, e.op.app_map, app_pad, e.op.app_top, e.op.app_top]

theorem pad_bot : g.pad d (⊥ : B.Cuts S W b) = ⊤ := by
  unfold pad dye
  erw [W.toOp_bot, W.op.ten.cyl_top, W.op.ten.cyl_top]

theorem pad_sup (x y : B.Cuts S W b) :
    g.pad d (x ⊔ y) = g.pad d x ⊓ g.pad d y := by
  unfold pad dye
  erw [W.toOp_sup, W.op.ten.cyl_inf, W.op.ten.cyl_inf]

theorem cash_bot : g.cash a d (⊥ : B.Cuts S W b) = ⊤ := by
  simp [cash, pad_bot]

theorem cash_sup (x y : B.Cuts S W b) :
    g.cash a d (x ⊔ y) = g.cash a d x ⊓ g.cash a d y := by
  unfold cash
  rw [pad_sup, W.op.pre_inf]

variable {g a d}

section
variable {C : Ac} [Tensor C] (S' : WireSys C) {X Y Z E : C}

private lemma shuffle (x : S'.pred X) {Y' : C} (f : Mor Y (Z ⊗ₒ Y')) :
    S'.map (aid X ⊗ₐ f ≫ₐ (tAssoc X Z Y').inv) (S'.ten.cyl Y x) ≤
      S'.ten.cyl Y' (S'.ten.cyl Z x) := by
  rw [S'.map_seq, S'.map_le_iff, ← S'.map_hom, S'.ten.cyl_assoc]
  exact S'.ten.cyl_nat f x

private lemma inter (x : S'.pred X) (Y Z E : C) :
    S'.map (tInterchange X Y Z E).hom (S'.ten.cyl _ (S'.ten.cyl Y x)) ≤
      S'.ten.cyl _ (S'.ten.cyl Z x) := by
  unfold tInterchange
  rw [IsoA.trans_hom, IsoA.trans_hom, S'.map_seq, S'.ten.cyl_assoc]
  exact shuffle S' x _

private lemma plug (x : S'.pred X) (m : Mor (X ⊗ₒ Y) Z) (u : Mor E (Y ⊗ₒ E)) :
    S'.map (Palet.plug u m) (S'.ten.cyl E x) ≤ S'.ten.cyl E (S'.map m (S'.ten.cyl Y x)) := by
  rw [S'.ten.cyl_map, Palet.plug, S'.map_seq, S'.map_seq, ← S'.map_seq (aid X ⊗ₐ u)]
  exact S'.map_mono _ (shuffle ..)

end

namespace Stable

variable (h : g.Stable W)
include h

theorem mass_tap (d) : W.op.mass (g.tap d) = 1 := by
  rw [h.2]
  exact (h.1.on.rotor _).rank

theorem gap_pad (d) (x y : B.Cuts S W b) :
    gap (g.pad d x) (g.pad d y) = gap y x * (B.fuel S).ribbon b := by
  unfold pad dye
  erw [W.op.gap_cyl, h.mass_tap, mul_one, W.op.gap_cyl, h.2, h.1.calibration, W.gap_toOp]
  rfl

theorem col_pad (d) (v : B.Cuts S W b) :
    gap ⊤ (g.pad d v) = rk v * (B.fuel S).ribbon b := by
  simpa [pad_bot, gap] using h.gap_pad d ⊥ v

theorem gap_cash_le (a d) (x y : B.Cuts S W b) :
    gap (g.cash a d x) (g.cash a d y) ≤ gap y x * (B.fuel S).ribbon b := by
  rw [← h.gap_pad d]
  exact W.op.gap_pre _ _ _

theorem col_cash_le (a d) (x : B.Cuts S W b) :
    gap ⊤ (g.cash a d x) ≤ rk x * (B.fuel S).ribbon b := by
  simpa [cash_bot, gap] using h.gap_cash_le a d ⊥ x

theorem hole_eq (a d) (x : B.Cuts S W b) :
    rk x * (B.fuel S).ribbon b =
      gap ⊤ (g.cash a d x) + g.hole a d x := by
  rw [← h.col_pad d x]
  unfold cash hole gap
  have q := W.op.len.exchange (g.chute a d b) ⊤ (g.pad d x)
  simp only [top_inf_eq, W.op.rk_eq] at q ⊢
  linarith

theorem col_cash_ge (a d) (x plan : B.Cuts S W b) :
    rk x * (B.fuel S).ribbon b ≤
      gap ⊤ (g.cash a d x) + g.hole a d plan + gap x plan * (B.fuel S).ribbon b := by
  rw [h.hole_eq a d x, ← h.gap_pad d plan x, add_assoc]
  apply add_le_add le_rfl
  unfold hole
  let s := W.op.map (g.chute a d b) ⊤
  apply (gap_triangle _ (s ⊔ g.pad d plan) _).trans
  apply add_le_add le_rfl
  convert le_trans (le_add_of_nonneg_right (gap_nonneg _ _))
    (gap_sup_add_gap_inf s (g.pad d plan) s (g.pad d x)) using 1
  simp

theorem widen (cat : CatWords a d b) (x : B.Cuts S W a) :
    W.op.map (g.lib.mul a d b) (W.op.ten.cyl _ (g.dye _ x)) ≤
      g.dye b (W.map ((B.lib S).mul a d b) (W.ten.cyl _ x)) := by
  unfold lib Book.tensor dye
  dsimp only
  rw [W.op.map_seq]
  apply le_trans (W.op.map_mono _ (inter ..))
  apply le_trans (W.op.ten.map_cyl_le ..)
  erw [(h.1.library b).op_mul cat (by exact le_rfl)]
  apply W.op.ten.cyl_mono
  exact le_of_eq (congrArg (W.toOp _) (W.map_hom
    ((h.1.library b).mul_iso cat (by exact le_rfl)).iso (W.ten.cyl _ x)).symm)

theorem gap_pad_cash_le (cat : CatWords a d b) (x : B.Cuts S W a) (y : B.Cuts S W b) :
    gap (g.pad d x) (g.cash a d y) ≤
      gap y (W.map ((B.lib S).mul a d b) (W.ten.cyl _ x)) * (B.fuel S).ribbon b := by
  apply le_trans _ (h.gap_cash_le a d _ _)
  apply gap_mono_left
  rw [cash, ← W.op.map_le_iff]
  exact (plug ..).trans (W.op.ten.cyl_mono _ (h.widen cat x))

end Stable
end OAI.NumberTheory.Langlands.LatticeModifications.Foundry
