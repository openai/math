/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Project

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory
open Params
@[legal] lemma legal_Sends [PrismAPI] (z : Params) : Legal (@Rod.Sends _ z) := by
  have e : @Rod.Sends _ z = fun {_ _ _} r X Y => X ≤ r.pull Y := by
    funext _ _ _ r _ _; exact propext r.pull_iff.symm
  rw [e]
  legal

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

variable {r : z.Pen p}

/-- Land of pairs relating via pen modulo `P`. -/
@[internal] def scrHot (P : z.soil p) (r : z.Pen p) : z.ground p :=
  (r.comp z.left - z.right).pull P

lemma sea_scrHot (low : r.Sends z.sea P) (l : z.sea ≤ P) :
    z.sea ≤ scrHot P r := by
  rw [scrHot,Rod.pull_iff]
  intro _ _ m
  rw [Rod.sub_hit,Rod.comp_hit]
  exact (low (z.left_sea m)).sub ((z.right_sea m).mono l)

lemma scrHot_truth (hp : z.Has p) (low : r.Sends z.sea P) (l : z.sea ≤ P)
    (m : x ∈ₕ z.master p) (n : y ∈ₕ z.master p) :
    x.pair y ∈ₕ z.hotPair (scrHot P r) ↔ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  rw [z.pair_color_iff hp (sea_scrHot low l) m n]
  simp [scrHot]; rfl

/-- Data ensuring paintability of r:X→Y. -/
structure CanDraw (X Y : z.Stage) (K L P Q : z.soil p) (r : z.Pen p) : Prop where
  source : Fits X K L
  target : Model Y P Q
  low : r.Sends K P
  high : r.Sends L Q

namespace CanDraw
variable (h : CanDraw X Y K L P Q r)
include h

lemma sea : r.Sends z.sea P := h.low.on h.source.low

lemma zipped :
    z.left.send ((scrHot P r ⊓ z.left.pull L) ⊓ z.earth) = L ⊓ z.earth := by
  refine le_antisymm (le_inf
    (z.left.adjoint _ _ |>.mpr (inf_le_left.trans inf_le_right))
    ((z.left_earth.on inf_le_right).send)) ?_
  rw [Land.le_iff]
  intro _ v m
  obtain ⟨l,e⟩ := Land.holds_inf.mp m
  obtain ⟨a,b,p,k,t⟩ := Land.holds_sup.mp ((h.high l).mono h.target.cover)
  refine z.left.holds_send.mpr ⟨z.zip v b, ?_, z.left_zip ..⟩
  simp [scrHot,l,z.zip_earth e k,← t,p]

open Filter

lemma total (hx : x ∈ₕ X.num) :
    ∃ y ∈ₕ Y.num, Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  have low := le_inf (sea_scrHot h.sea h.target.low)
    ((z.left_sea.to h.source.high).pull)
  have a := h.source.num hx
  rw [← z.project h.source.hp low h.source.high h.zipped] at a
  obtain ⟨u,m,rfl⟩ := Zone.mem_image.mp a
  obtain ⟨l,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ m)
  have t : Tint P (r.paint (z.dyeHot p u.fst)) (z.dyeHot p u.snd) := by
    rw [← Pin.eta (z := u), z.pair_color_iff h.source.hp low l n] at m
    simp only [Land.holds_inf,scrHot,Rod.holds_pull,Rod.sub_hit,Rod.comp_hit,
      left_zip,right_zip,eventually_and] at m
    exact m.1
  obtain ⟨y,hy,e⟩ := h.target.lift ((z.dyeHot_truth h.source.hp h.target.high n).mpr
    ((t.mono h.target.le).iff.mp (h.high.hue (h.source.hue hx))))
  exact ⟨y,hy,t.trans e⟩

lemma den :
    (X.obj ×ₕ Y.obj).den ≤ z.hotPair (scrHot P r) := by
  intro _ u hu
  obtain ⟨l,n⟩ := (Zone.mem_prod (U := X.den) (V := Y.den)).mp hu
  rw [← h.source.den, Zone.mem_inf] at l
  rw [← h.target.den, Zone.mem_inf] at n
  rw [← Pin.eta (z := u), scrHot_truth h.source.hp h.sea h.target.low
    (h.source.master l.1) (h.target.master n.1)]
  exact (h.low.hue (z.dyeHot_member h.source.hp h.source.low l.2)).sub
    (z.dyeHot_member h.source.hp h.target.low n.2)

def graph : (X.obj ×ₕ Y.obj).Sub :=
  ⟨_,le_inf (X.obj ×ₕ Y.obj).le h.den,inf_le_left⟩

lemma mem_graph (l : x ∈ₕ X.num) (n : y ∈ₕ Y.num) :
    (X.view x l).pair (Y.view y n) ∈ₕ h.graph ↔ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  have a : x.pair y ∈ₕ (X.obj ×ₕ Y.obj).num := Zone.mem_prod.mpr (by simpa using And.intro l n)
  rw [El.pair_view,Sub.view_mem,graph,Zone.mem_inf,and_iff_right a]
  exact scrHot_truth h.source.hp h.sea h.target.low (h.source.master l) (h.target.master n)

/-- Actual HX arrow from pen. -/
def draw : X.obj ⟶ₕ Y.obj where
  graph := h.graph
  isGraph := {
    total := by
      intro u
      obtain ⟨x,l,rfl⟩ := X.rep u
      obtain ⟨y,n,t⟩ := h.total l
      exact ⟨_,(h.mem_graph l n).mpr t⟩
    single := by
      intro a b c
      obtain ⟨x,l,rfl⟩ := X.rep a
      obtain ⟨y,m,rfl⟩ := Y.rep b
      obtain ⟨v,n,rfl⟩ := Y.rep c
      rw [h.mem_graph,h.mem_graph, ← h.target.tint]
      exact fun f g => f.symm.trans g
  }

lemma paints : Paints X Y h.draw P r :=
  fun _ _ _ l n t => (h.mem_graph l n).mp (Hom.pair_mem_graph.mpr t)

end CanDraw

@[legal] lemma legal_draw : Legal (@CanDraw.draw _ z _) := by
  unfold CanDraw.draw CanDraw.graph; legal

open Classical in
/-- Automatic guarded renderer, zero off. -/
def render (flag : Prop) (X Y : z.Stage) (K L P Q : z.soil p) (r : z.Pen p)
    (ok : flag → z.Has p → Fits X K L ∧ Model Y P Q) :
    X.obj ⟶ₕ Y.obj :=
  if h : flag ∧ z.Has p ∧ r.Sends K P ∧ r.Sends L Q then
    CanDraw.draw ⟨(ok h.1 h.2.1).1,(ok h.1 h.2.1).2,h.2.2.1,h.2.2.2⟩
  else 0

@[legal] lemma legal_render : Legal (@render _ z _) := by unfold render; legal

lemma paints_render {flag : Prop} {ok}
    (on : flag) (hp : z.Has p) (low : r.Sends K P) (high : r.Sends L Q) :
    Paints X Y (render flag X Y K L P Q r ok) P r := by
  classical
  rw [render,dite_eq_left ⟨on,hp,low,high⟩]; exact CanDraw.paints _

end Boat
end OAI.NumberTheory.RankCircuits.Square
