module

public import OAI.NumberTheory.Langlands.WireSys.Corner
public import OAI.NumberTheory.Langlands.WireEdge
public import OAI.NumberTheory.Langlands.WireSys.Emb.Emb
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.RankExchange
import Mathlib.Tactic.Linarith

/-!
# Behavior in corners of even cuts

Mixed edges commute with corners on the left. Thus casting to a corner keeps
even cuts even (and of the same rank). On subsystems consisting entirely
of even cuts, casting is a wire embedding.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

variable {C : Ac} [Tensor C] {W : WireSys C} {A X Y : C}

namespace Corner

variable (c : W.Corner A)

/-- Rectangles against cast cuts are mixed edges starting at the corner bottom. -/
theorem raw_rect_cast (p : c.sys.pred X) (q : W.pred Y) :
    c.raw (c.sys.ten.rect p (c.cast q)) =
      W.map (tAssoc A X Y).hom (W.ten.edge (W.ten.cyl X c.lo) (c.raw p) q) := by
  let K := c.raw (c.sys.ten.cyl Y p)
  have kl : W.ten.cyl (X ⊗ₒ Y) c.lo ≤ K := c.lower _
  have ku : K ≤ W.ten.cyl (X ⊗ₒ Y) c.hi := c.upper _
  rw [TensorPP.rect, ← cast_lcyl, raw_inf, raw_cast, TensorPP.edge,
    W.map_sup, W.ten.cyl_assoc, TensorPP.rect, TensorPP.rect,
    W.map_hom_inf, W.ten.assoc_lcyl]
  let Q := W.ten.lcyl A (W.ten.lcyl X q)
  change K ⊓ (W.ten.cyl _ c.hi ⊓ Q ⊔ _) = K ⊓ Q ⊔ _
  rw [← inf_sup_assoc_of_le _ kl, ← inf_assoc, inf_eq_left.mpr ku]

theorem raw_edge_cast (p p' : c.sys.pred X) (q : W.pred Y) :
    c.raw (c.sys.ten.edge p p' (c.cast q)) =
      W.map (tAssoc A X Y).hom (W.ten.edge (c.raw p) (c.raw p') q) := by
  rw [TensorPP.edge, raw_sup, raw_rect_cast, raw_cyl, TensorPP.cyl12,
    ← W.map_sup, TensorPP.edge, TensorPP.edge, sup_assoc,
    sup_eq_right.mpr (W.ten.cyl_mono _ (c.lower p))]

theorem rk_cast {q : W.pred Y} (hq : W.EvenCut q) :
    rk (c.cast q) = rk q := by
  apply mul_left_cancel₀ c.width_pos.ne'
  rw [width_mul_rk_cast, hq _, hq _, ← sub_mul]
  rfl

theorem even_cast {q : W.pred Y} (hq : W.EvenCut q) :
    c.sys.EvenCut (c.cast q) := by
  intro X p
  apply mul_left_cancel₀ c.width_pos.ne'
  rw [width_mul_rk, raw_rect_cast, W.rk_map_iso, hq.rk_edge (c.lower p),
    rk_cast c hq, ← mul_assoc, c.width_mul_rk, rk_cyl, rk_cyl, mass_tensor, ← mul_assoc,
    add_sub_cancel_left]

end Corner

/-- Embedding with even image. -/
def Emb.IsEven {V : WireSys C} (e : V.Emb W) : Prop :=
  ∀ {X} (p : V.pred X), W.EvenCut (e p)

section Exchange

variable (f : Mor X Y) (p : W.pred X) (q : W.pred Y)
  (hp : W.EvenCut p) (hq : W.EvenCut q)
  (hi : W.EvenCut (p ⊓ W.pre f q)) (hs : W.EvenCut (W.map f p ⊔ q))

include hp hq hi hs

/-- If all four cuts in a length exchange are even then image-and-join
commutes with taking rectangle with any cut. -/
theorem rect_map_sup_of_even (z : W.pred A) :
    W.ten.rect z (W.map f p ⊔ q) =
      W.map (A ◁ₐ f) (W.ten.rect z p) ⊔ W.ten.rect z q := by
  symm
  apply eq_of_le_of_rk_ge
  · refine sup_le ((W.ten.map_wl_rect_le f z p).trans ?_) ?_
    · exact W.ten.rect_mono le_rfl le_sup_left
    · exact W.ten.rect_mono le_rfl le_sup_right
  · have e : W.ten.rect z (p ⊓ W.pre f q) =
        W.ten.rect z p ⊓ W.pre (A ◁ₐ f) (W.ten.rect z q) := by
      rw [W.ten.rect_inf, W.ten.rect_pre_right,
        ← inf_assoc, inf_eq_left.mpr (W.ten.rect_le_cyl _ _)]
    have k := W.rk_exchange (A ◁ₐ f) (W.ten.rect z p) (W.ten.rect z q)
    rw [← e, hi z, hp z, hq z, ← mul_add, ← W.rk_exchange f p q, mul_add] at k
    rw [hs z]
    exact (add_left_cancel k).symm.le

theorem Corner.cast_map_sup_of_even (c : W.Corner A) :
    c.cast (W.map f p ⊔ q) = c.sys.map f (c.cast p) ⊔ c.cast q := by
  apply c.raw_injective
  rw [raw_cast, rect_map_sup_of_even f p q hp hq hi hs, raw_sup,
    raw_map, raw_cast, raw_cast, W.map_sup, sup_assoc _ _ (W.ten.cyl Y c.lo)]
  rw [sup_assoc _ _ (W.ten.cyl Y c.lo), sup_eq_right.mpr (W.ten.cyl_nat f c.lo),
    sup_assoc _ (W.ten.cyl Y c.lo), sup_eq_right.mpr le_sup_right]

theorem Corner.cast_inf_pre_of_even (c : W.Corner A) :
    c.cast (p ⊓ W.pre f q) = c.cast p ⊓ c.sys.pre f (c.cast q) := by
  apply eq_of_le_of_rk_ge
  · exact le_inf (c.cast_mono inf_le_left)
      ((c.cast_mono inf_le_right).trans (c.cast_pre_le f q))
  · have k := c.sys.rk_exchange f (c.cast p) (c.cast q)
    rw [← c.cast_map_sup_of_even f p q hp hq hi hs, c.rk_cast hs,
      c.rk_cast hp, c.rk_cast hq, ← W.rk_exchange f p q] at k
    rw [c.rk_cast hi]
    exact (add_right_cancel k).le

end Exchange

namespace Corner

variable (c : W.Corner A) {V : WireSys C} (e : V.Emb W) (he : e.IsEven)

include he in
theorem cast_map_sup (f : Mor X Y) (p : V.pred X) (q : V.pred Y) :
    c.cast (e (V.map f p ⊔ q)) = c.sys.map f (c.cast (e p)) ⊔ c.cast (e q) := by
  rw [e.app_sup, e.app_map]
  apply c.cast_map_sup_of_even _ _ _ (he p) (he q)
  · rw [← e.app_pre, ← e.app_inf]
    exact he _
  · rw [← e.app_map, ← e.app_sup]
    exact he _

include he in
theorem cast_inf_pre (f : Mor X Y) (p : V.pred X) (q : V.pred Y) :
    c.cast (e (p ⊓ V.pre f q)) = c.cast (e p) ⊓ c.sys.pre f (c.cast (e q)) := by
  rw [e.app_inf, e.app_pre]
  apply c.cast_inf_pre_of_even _ _ _ (he p) (he q)
  · rw [← e.app_pre, ← e.app_inf]
    exact he _
  · rw [← e.app_map, ← e.app_sup]
    exact he _

/-- Cast a subsystem consisting of even cuts to a corner. -/
def castEmb : V.Emb c.sys where
  app p := c.cast (e p)
  app_top := by intro; rw [e.app_top, cast_top]
  app_bot := by intro; rw [e.app_bot, cast_bot]
  app_sup p q := by simpa only [PP.map_aid] using c.cast_map_sup e he (aid _) p q
  app_inf p q := by simpa only [PP.pre_aid] using c.cast_inf_pre e he (aid _) p q
  app_map f p := by
    simpa only [sup_bot_eq, e.app_bot, cast_bot] using c.cast_map_sup e he f p ⊥
  app_pre f q := by
    simpa only [top_inf_eq, e.app_top, cast_top] using c.cast_inf_pre e he f ⊤ q
  app_cyl _ _ _ := by rw [e.app_cyl, cast_cyl]
  rk_app p := by rw [c.rk_cast (he p), e.rk_app]

@[simp] theorem castEmb_app (p : V.pred X) : c.castEmb e he p = c.cast (e p) := rfl

theorem isEven_castEmb : (c.castEmb e he).IsEven :=
  fun p => c.even_cast (he p)

end Corner
end OAI.NumberTheory.Langlands.WireSys
