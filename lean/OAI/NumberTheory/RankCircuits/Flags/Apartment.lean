/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Code
public import OAI.NumberTheory.RankCircuits.NSA.Chain

/-!
# A joint apartment by rectangles
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {X Y : V.Flag} {s r : Grain G} {t : ℝˢ}

/-! ## Strict cuts -/

@[internal] def above (s : Grain G) (t : ℝˢ) : ℝˢ :=
  ★[p := s.points](
    let z := p.filter (t < ·)
    if h : z.Nonempty then z.min' h else t+1)

theorem above_spec (s : Grain G) (t) :
    t < above s t ∧ ∀ a ∈ s, t < a → above s t ≤ a := by
  standardize; dsimp only
  split
  · exact ⟨(Finset.mem_filter.mp (Finset.min'_mem ..)).2, fun a m l =>
      Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨m,l⟩)⟩
  · next h =>
      exact ⟨lt_add_one _, fun a m l => (h ⟨a,Finset.mem_filter.mpr ⟨m,l⟩⟩).elim⟩

def after (X : V.Flag) (t : ℝˢ) := X.cut (above X.grain.choose t)

theorem after_is_cut (X : V.Flag) (t) : ∃ a, t < a ∧ X.after t = X.cut a :=
  ⟨_,(above_spec ..).1,rfl⟩

theorem On.le_cut_above (hx : X.On s) {a} (h : t < a) : X.cut a ≤ X.cut (above s t) :=
  hx.le fun b m l => (above_spec s t).2 b m (h.trans_le l)

theorem le_after {a} (h : t < a) : X.cut a ≤ X.after t :=
  X.grain.choose_spec.le_cut_above h

theorem after_le {u} : X.after t ≤ u ↔ ∀ a, t < a → X.cut a ≤ u :=
  ⟨fun k _ h => (le_after h).trans k, fun k => k _ (above_spec ..).1⟩

theorem after_le_cut : X.after t ≤ X.cut t := after_le.mpr fun _ h => X.antitone h.le

theorem On.after (hx : X.On s) (t) : X.after t = X.cut (above s t) :=
  le_antisymm (after_le.mpr fun _ => hx.le_cut_above) (le_after (above_spec ..).1)

@[legal] theorem legal_after : Legal (@after G κ C) := by
  legal_intro I v hv x hx t ht
  obtain ⟨_,_,k⟩ := grains hx.asLegal
  rw [funext fun i => (k i).after (t i)]
  legal

/-! ## Staircase -/
namespace Rect
open IPred

def high (X Y : V.Flag) (p : grid s r) := X.after (x p) ⊔ Y.after (y p)

@[internal] def total (p : grid s r) := x p + y p

@[internal] def before (p : grid s r) : IPred (grid s r) :=
  opack (fun q => truthData (total p < total q ∨ (total p = total q ∧ x p < x q)))

variable {p q : grid s r}

theorem before_iff : p ∈ before q ↔
    x q + y q < x p + y p ∨ (x q + y q = x p + y p ∧ x q < x p) := by
  standardize; rfl

theorem ext (a : x p = x q) (b : y p = y q) : p = q := by
  standardize with a b; exact Prod.ext (Subtype.ext a) (Subtype.ext b)

open Classical in
def span (X Y : V.Flag) (u : IPred (grid s r)) :=
  ⋁ₕ i, if i ∈ u then lo X Y i else ⊥

def pre (X Y : V.Flag) (p : grid s r) := span X Y (before p)
def post (X Y : V.Flag) (p : grid s r) := span X Y (plus p (before p))

@[legal] theorem legal_high : Legal (@high G κ C) := by unfold high; legal
@[legal] theorem legal_span : Legal (@span G κ C) := by unfold span; legal
@[legal] theorem legal_pre : Legal (@pre G κ C) := by unfold pre; legal
@[legal] theorem legal_post : Legal (@post G κ C) := by unfold post; legal

theorem span_le {u : IPred (grid s r)} {a} :
    span X Y u ≤ a ↔ ∀ i, i ∈ u → lo X Y i ≤ a := by
  rw [span,Sub.join_le_iff]
  refine forall_congr' fun i => ?_
  split <;> simp_all

theorem span_full (hx : X.On s) (hy : Y.On r) :
    span X Y (fullP : IPred (grid s r)) = ⊤ := by
  simp only [span,mem_fullP,↓reduceIte,join_lo hx hy]

@[simp] theorem span_empty : span X Y (emptyP : IPred (grid s r)) = ⊥ := by
  rw [eq_bot_iff,span_le]; simp

theorem step (X Y : V.Flag) (p : grid s r) :
    pre X Y p ⊔ lo X Y p = post X Y p := by
  apply eq_of_forall_ge_iff
  intro a
  simp only [pre, post, sup_le_iff, span_le, mem_plus]
  exact ⟨fun ⟨h,k⟩ i => Or.rec (fun e => e ▸ k) (h i),
    fun h => ⟨fun i e => h i (.inr e), h p (.inl rfl)⟩⟩

theorem post_le_add : post X Y p ≤ (X+Y).cut (x p + y p) := by
  refine span_le.mpr fun i h => le_cut_add ?_
  rcases mem_plus.mp h with rfl | h
  · exact le_rfl
  · trop [before_iff.mp h]

theorem pre_le_high : pre X Y p ≤ high X Y p := by
  refine span_le.mpr fun i h => ?_
  have k : x p < x i ∨ y p < y i := by trop [before_iff.mp h]
  rcases k with k | k
  · exact inf_le_left.trans ((le_after k).trans le_sup_left)
  · exact inf_le_right.trans ((le_after k).trans le_sup_right)

theorem lt_le_pre (hx : X.On s) (hy : Y.On r) {a b} (h : x p + y p < a+b) :
    X.cut a ⊓ Y.cut b ≤ pre X Y p := by
  rcases le_or_gt a s.hi with e | e
  · rcases le_or_gt b r.hi with d | d
    · rw [← hx.ceil e,← hy.ceil d]
      obtain ⟨i,m,n⟩ := exists_xy (Grain.ceil_mem e) (Grain.ceil_mem d)
      rw [← m,← n]
      refine span_le.mp le_rfl i (before_iff.mpr (.inl ?_))
      rw [m,n]
      exact h.trans_le (add_le_add (Grain.le_ceil e) (Grain.le_ceil d))
    · simp [hy.high d]
  · simp [hx.high e]

theorem corner {a b u v : V.Sub} (l : u ≤ a) (k : v ≤ b) :
    (a ⊓ b) ⊓ (u ⊔ v) = (u ⊓ b) ⊔ (a ⊓ v) := by
  rw [inf_assoc, inf_comm b, sup_comm u v,
    sup_inf_assoc_of_le _ k, ← inf_sup_assoc_of_le _ (inf_le_left.trans l), sup_comm]

theorem meet (hx : X.On s) (hy : Y.On r) :
    post X Y p ⊓ high X Y p = pre X Y p := by
  rw [← step,sup_inf_assoc_of_le _ pre_le_high,sup_eq_left,lo,high,
    corner after_le_cut after_le_cut]
  obtain ⟨a,ha,e⟩ := X.after_is_cut (x p)
  obtain ⟨b,hb,d⟩ := Y.after_is_cut (y p)
  rw [e,d]
  exact sup_le (lt_le_pre hx hy (add_lt_add_of_lt_of_le ha le_rfl))
    (lt_le_pre hx hy (add_lt_add_of_le_of_lt le_rfl hb))

theorem telescope (hx : X.On s) (hy : Y.On r) (h : V.Sub → G.R) (l : Legal h := by legal) :
    Scale.sum (fun p : grid s r => h (post X Y p) - h (pre X Y p)) = h ⊤ - h ⊥ := by
  rw [← span_full hx hy,← span_empty (s := s) (r := r) (X := X) (Y := Y)]
  refine sum_chain before ?_ ?_ ?_ (fun u => h (span X Y u))
  · simp [before_iff]
  · intro i j k; simp only [before_iff]; intro a b; trop
  · intro i j; simp only [before_iff]; intro a b; exact ext (by trop) (by trop)

variable (hx : X.On s) (hy : Y.On r)

def frame : V.Frame where
  index := grid s r
  pre := pre X Y
  post := post X Y
  low := lo X Y
  high := high X Y
  legal_pre := by legal
  legal_post := by legal
  legal_low := by legal
  legal_high := by legal
  join := step X Y
  meet _ := meet hx hy
  telescope h l := telescope hx hy h l

def left : (frame hx hy).Code X where
  val := x
  mod := x_mod
  legal_val := by legal
  low _ := inf_le_left
  high k := (le_after k).trans le_sup_left

def right : (frame hx hy).Code Y where
  val := y
  mod := y_mod
  legal_val := by legal
  low _ := inf_le_right
  high k := (le_after k).trans le_sup_right

theorem ordered : ((left hx hy).add (right hx hy)).Ordered :=
  fun _ => post_le_add

end Rect

theorem On.frame (hx : X.On s) (hy : Y.On r) :
    ∃ (F : V.Frame) (x : F.Code X) (y : F.Code Y),
    (x.add y).Ordered ∧
    (∀ i, x.val i ∈ s) ∧ (∀ i, y.val i ∈ r) ∧
    hcard F.index = s.card * r.card :=
  ⟨_,_,_,Rect.ordered hx hy,Rect.x_mem,Rect.y_mem, by
    change hcard (Rect.grid s r) = _
    standardize; exact Nat.card_prod ..⟩

theorem frame (X Y : V.Flag) :
    ∃ (F : V.Frame) (x : F.Code X) (y : F.Code Y), (x.add y).Ordered := by
  obtain ⟨_,hx⟩ := X.grain
  obtain ⟨_,hy⟩ := Y.grain
  exact ⟨_,_,_,Rect.ordered hx hy⟩

@[simp] theorem plus_zero (X : V.Flag) : X + 0 = X := by
  obtain ⟨F,x,_,_⟩ := X.frame X
  simp [(x.add F.zero).eq_iff x]

theorem ordered_frame (X : V.Flag) : ∃ (F : V.Frame) (x : F.Code X), x.Ordered := by
  rw [← X.plus_zero]
  obtain ⟨F,x,y,o⟩ := X.frame 0
  exact ⟨F,x.add y,o⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
