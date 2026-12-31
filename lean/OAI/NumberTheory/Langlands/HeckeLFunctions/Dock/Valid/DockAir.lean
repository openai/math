module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
import OAI.NumberTheory.Langlands.HeckeLFunctions.Panorama.Tracks
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic

/-!
# Unary visibility and per-leg prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dock

open ArithmeticIntersections Arith FundamentalCurve Tower Scope TimeGroup WireSys
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {n : ℕ}

variable {k : Type} [Field k] {D : Dock T k} {M : Mosaic T n} {C : Fan.Chart T n}
  {X Y : B.R.N}

namespace Valid
variable (h : D.Valid) {g : B.R.view.A X Y}
include h

abbrev ugraph (hg : D.U.W.rat g) : T.unary.pred (bip X Y) :=
  ⟨B.R.view.graph g, h.horizontal hg⟩

theorem sees_axis (j) (hg : D.U.W.rat g) :
    (D.pano M C).Sees (M.incl (T.axis j (h.ugraph hg)))
      (fun p => B.R.view.graph (D.U.W.tr (p j) g)) := by
  intro i
  show C.incl i (M.out _) = C.Q.cls _
  rw [M.round, C.axis]
  refine congrArg C.Q.cls (funext fun m => ?_)
  exact (T.D.eval_incl (Fan.pose _ i m j) (h.ugraph hg)).symm.trans
    (h.tr _ hg)

theorem air : (D.pano M C).Air D.U.d where
  escape _ hs i := UFrame.omega_le_atTop (Fan.escape _ i hs)
  unary j _ hg := Panorama.Visible.of_graph (h.sees_axis j hg)

theorem single_axis {j} {f : M.S.A X Y}
    (s : (D.venue M C).Single j f g) (hg : D.U.W.rat g) :
    M.graph f = T.axis j (h.ugraph hg) :=
  (congrArg (fun p => M.out p) (s.sees.eq (h.sees_axis j hg))).trans (M.round _)

theorem per [T.ProductLaws] {j} {f : M.S.A X Y}
    (s : (D.venue M C).Single j f g) (hg : D.U.W.rat g) (i) :
    M.colors.cost i f = if i = j then ENNReal.ofReal (D.U.W.height g) else 0 := by
  split
  · subst i
    rw [M.cost, h.single_axis s hg, ProductLaws.d_axis]
    erw [h.height hg, neg_neg]
    rfl
  · rename_i hn
    rw [M.zero, h.single_axis s hg]
    exact T.axis_const hn _

theorem venue_valid [T.ProductLaws] (hf : (D.venue M C).D.Family M.colors)
    (hb : ∀ {X Y} {f : M.S.A X Y} {g}, (D.pano M C).Tracks f g → D.U.Back g →
      ∀ i, M.colors.cost i f ≠ ⊤) :
    (D.venue M C).Valid where
  family := hf
  attained := M.attained
  scalar a X := by
    rw [h.scalar]
    exact (D.pano M C).image _
  air := h.air
  here i := Filter.Eventually.of_forall fun m => Fan.here _ i m
  bound i := ⟨_, Filter.Eventually.of_forall fun m => D.U.weight i m⟩
  per := h.per
  finite := hb

end Valid

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dock
