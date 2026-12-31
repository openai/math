module

public import OAI.NumberTheory.Langlands.WireSys.Discrepancy
public import OAI.NumberTheory.Langlands.WireSys.Sub
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.RankPP.RankExchange
import OAI.NumberTheory.Langlands.RankedLimit
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import Mathlib.Tactic.Linarith

/-!
# Orthogonality: zero discrepancy

Orthogonality to a fixed cut defines a subsystem wherever the
discrepancy is known nonpositive. This is a consequence of
the exchange inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] (W : WireSys C) {A B B' : C}

theorem discrepancy_comm (p : W.pred A) (q : W.pred B) :
    W.discrepancy p q = W.discrepancy q p := by
  rw [discrepancy, discrepancy, ← W.ten.braid_rect p q, W.rk_map_hom, mul_comm]

@[simp] theorem discrepancy_top (p : W.pred A) :
    W.discrepancy p (⊤ : W.pred B) = 0 := by
  rw [discrepancy, W.ten.rect_top, W.rk_cyl, W.rk_top, sub_self]

@[simp] theorem discrepancy_bot (p : W.pred A) :
    W.discrepancy p (⊥ : W.pred B) = 0 := by
  rw [discrepancy, W.ten.rect_bot, W.rk_bot, W.rk_bot, mul_zero, sub_self]

theorem discrepancy_iso (p : W.pred A) (e : IsoA B B') (q : W.pred B) :
    W.discrepancy p (W.map e.hom q) = W.discrepancy p q := by
  have h := W.ten.iso_rect (IsoA.refl A) e p q
  rw [← IsoA.tensor_hom, (show (IsoA.refl A).hom = aid A from rfl), W.map_aid] at h
  rw [discrepancy, discrepancy, ← h, W.rk_map_hom, W.rk_map_hom]

theorem discrepancy_cyl (p : W.pred A) (B' : C) (q : W.pred B) :
    W.discrepancy p (W.ten.cyl B' q) = W.discrepancy p q * W.mass B' := by
  have rect : W.ten.rect p (W.ten.cyl B' q) = W.ten.cyl12 B' (W.ten.rect p q) := by
    rw [TensorPP.rect, W.ten.lcyl_cyl_eq]
    unfold TensorPP.cyl12 TensorPP.rect
    rw [W.ten.cyl_inf, W.map_hom_inf, W.ten.cyl_assoc]
  rw [discrepancy, discrepancy, rect, W.rk_cyl12, W.rk_cyl, sub_mul, mul_assoc]

theorem discrepancy_lcyl (p : W.pred A) (B' : C) (q : W.pred B) :
    W.discrepancy p (W.ten.lcyl B' q) = W.discrepancy p q * W.mass B' := by
  rw [TensorPP.lcyl, W.discrepancy_iso, W.discrepancy_cyl]

/-- Exchange inequality for discrepancies. -/
theorem discrepancy_exchange (p : W.pred A) (f : Mor B B') (q : W.pred B) (r : W.pred B') :
    W.discrepancy p q + W.discrepancy p r ≤
      W.discrepancy p (q ⊓ W.pre f r) + W.discrepancy p (W.map f q ⊔ r) := by
  unfold discrepancy
  rw [sub_add_sub_comm, sub_add_sub_comm (rk (W.ten.rect p (q ⊓ W.pre f r))),
    ← mul_add, ← mul_add, W.rk_exchange, sub_le_sub_iff_right,
    ← W.rk_exchange (A ◁ₐ f)]
  apply add_le_add
  · rw [W.ten.rect_inf, W.ten.rect_pre_right, ← inf_assoc,
      inf_eq_left.mpr (W.ten.rect_le_cyl p q)]
  · exact rk_mono (sup_le
      ((W.ten.map_wl_rect_le f p q).trans (W.ten.rect_mono le_rfl le_sup_left))
      (W.ten.rect_mono le_rfl le_sup_right))

theorem discrepancy_inf_sup (p : W.pred A) (q r : W.pred B) :
    W.discrepancy p q + W.discrepancy p r ≤
      W.discrepancy p (q ⊓ r) + W.discrepancy p (q ⊔ r) := by
  simpa only [W.map_aid, W.pre_aid] using W.discrepancy_exchange p (aid B) q r

namespace Sub
variable {W} (U : W.Sub)

/-- Nonpositive discrepancy against a subsystem. -/
def Semi (p : W.pred A) : Prop :=
  ∀ {B} (q : W.pred B), U.mem q → W.discrepancy p q ≤ 0

namespace Semi
variable {U} {p : W.pred A}

theorem mono {V : W.Sub} (h : U.Semi p) (hvu : V ≤ U) : V.Semi p :=
  fun q hq => h q (hvu hq)

theorem exchange_zero (h : U.Semi p) (f : Mor B B') {q : W.pred B} {r : W.pred B'}
    (hq : U.mem q) (hr : U.mem r)
    (eq : W.discrepancy p q = 0) (er : W.discrepancy p r = 0) :
    W.discrepancy p (q ⊓ W.pre f r) = 0 ∧ W.discrepancy p (W.map f q ⊔ r) = 0 := by
  have le := W.discrepancy_exchange p f q r
  have h₁ := h _ (U.inf hq (U.pre f hr))
  have h₂ := h _ (U.sup (U.map f hq) hr)
  constructor
  · exact h₁.antisymm (by linarith only [le, eq, er, h₂])
  · exact h₂.antisymm (by linarith only [le, eq, er, h₁])

end Semi

/-- Refining a subsystem by orthogonality. -/
def orth (p : W.pred A) (h : U.Semi p) : W.Sub where
  mem q := U.mem q ∧ W.discrepancy p q = 0
  top := ⟨U.top, W.discrepancy_top p⟩
  bot := ⟨U.bot, W.discrepancy_bot p⟩
  inf {X} _ _ a b := ⟨U.inf a.1 b.1,
    by simpa only [W.pre_aid] using (h.exchange_zero (aid X) a.1 b.1 a.2 b.2).1⟩
  sup {X} _ _ a b := ⟨U.sup a.1 b.1,
    by simpa only [W.map_aid] using (h.exchange_zero (aid X) a.1 b.1 a.2 b.2).2⟩
  map f _ a := ⟨U.map f a.1, by
    simpa only [sup_bot_eq] using
      (h.exchange_zero f a.1 U.bot a.2 (W.discrepancy_bot _)).2⟩
  pre f _ a := ⟨U.pre f a.1, by
    simpa only [top_inf_eq] using
      (h.exchange_zero f U.top a.1 (W.discrepancy_top _) a.2).1⟩
  cyl Y _ _ a := ⟨U.cyl Y a.1, by rw [W.discrepancy_cyl, a.2, zero_mul]⟩

end Sub

theorem semiflat_iff_semi_top (p : W.pred A) :
    W.Semiflat p ↔ (⊤ : W.Sub).Semi p :=
  ⟨fun h _ q _ => W.discrepancy_comm q p ▸ h q,
   fun h _ q => W.discrepancy_comm p q ▸ h q trivial⟩

open scoped RankMetric

theorem continuous_discrepancy (p : W.pred A) :
    Continuous (fun q : W.pred B => W.discrepancy p q) := by
  have h : LipschitzWith ⟨W.mass A, W.mass_nonneg A⟩
      (fun q : W.pred B => W.ten.lcyl A q) :=
    LipschitzWith.of_dist_le_mul fun q r => (W.dist_lcyl A q r).le
  exact (continuous_rk.comp (continuous_const.inf h.continuous)).sub
    (continuous_const.mul continuous_rk)

theorem continuous_discrepancy_left (q : W.pred B) :
    Continuous (fun p : W.pred A => W.discrepancy p q) :=
  (W.continuous_discrepancy q).congr (W.discrepancy_comm q)

theorem discrepancy_le (p : W.pred A) (q : W.pred B) :
    W.discrepancy p q ≤ rk p * W.mass B := by
  refine (sub_le_self _ (mul_nonneg (W.rk_nonneg p) (W.rk_nonneg q))).trans ?_
  rw [← W.rk_cyl]
  exact rk_mono inf_le_left

@[simp]
theorem Emb.discrepancy_app {W V : WireSys C} (f : W.Emb V) (p : W.pred A) (q : W.pred B) :
    V.discrepancy (f p) (f q) = W.discrepancy p q := by
  unfold discrepancy
  rw [← f.app_rect, f.rk_app, f.rk_app, f.rk_app]

theorem independent_iff_discrepancy :
    W.Independent ↔ ∀ {A B} (p : W.pred A) (q : W.pred B), W.discrepancy p q = 0 :=
  ⟨fun _ _ _ p q => sub_eq_zero.mpr (W.rk_rect p q),
   fun h => ⟨fun p q => sub_eq_zero.mp (h p q)⟩⟩

end OAI.NumberTheory.Langlands.WireSys
