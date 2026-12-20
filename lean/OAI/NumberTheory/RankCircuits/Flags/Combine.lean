/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Zip
public import OAI.NumberTheory.RankCircuits.HX.Join

/-!
# Combining scores
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

section
variable {I : NSA.Obj.{0}} [G.Small I] {w : I → ℝˢ} {u : I → V.Sub}

def spanCuts (w : I → ℝˢ) (u : I → V.Sub) (t : ℝˢ) : V.Sub :=
  ⋁ₕ i, if t ≤ w i then u i else ⊥

@[legal] theorem legal_spanCuts : Legal (@spanCuts G κ C) := by unfold spanCuts; legal

theorem spanCuts_le {t : ℝˢ} {p : V.Sub}
    (lw : Legal w := by legal) (lu : Legal u := by legal) :
    spanCuts w u t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p := by
  rw [spanCuts,Sub.join_le_iff]; refine forall_congr' fun i => ?_
  by_cases h : t ≤ w i <;> simp [h]

theorem spanCuts_grained (s : Grain G) (h : ∀ i, w i ∈ s) (g : Sub.join u = ⊤)
    (lw : Legal w := by legal) (lu : Legal u := by legal) :
    Grained (spanCuts w u) s where
  le k := (spanCuts_le ..).mpr fun i hi => (spanCuts_le ..).mp le_rfl i (k _ (h i) hi)
  full k := top_unique (g ▸ Sub.join_le fun i =>
    (spanCuts_le ..).mp le_rfl i (k _ (h i)))
  empty k := bot_unique ((spanCuts_le ..).mpr fun i hi =>
    (not_le.mpr (k _ (h i)) hi).elim)

variable [Nonempty I]

/-- Generate a flag by labels on subspaces spanning V. -/
def span (w : I → ℝˢ) (u : I → V.Sub)
    (m : ∀ i, G.Mod (w i)) (g : Sub.join u = ⊤)
    (lw : Legal w := by legal) (lu : Legal u := by legal) : V.Flag :=
  make (Grain.image w m) (spanCuts w u)
    (spanCuts_grained _ (fun i => Grain.mem_image.mpr ⟨i,rfl⟩) g)

@[legal] theorem legal_span : Legal (@span G κ C) := by unfold span; legal

theorem cut_span_le {m g lw lu t p} :
    (span w u m g lw lu).cut t ≤ p ↔ ∀ i, t ≤ w i → u i ≤ p :=
  spanCuts_le lw lu

theorem span_on {s : Grain G} (h : ∀ i, w i ∈ s) {m g lw lu} :
    (span w u m g lw lu).On s :=
  spanCuts_grained s h g lw lu

theorem span_le {X : V.Flag} {m g lw lu} :
    span w u m g lw lu ≤ X ↔ ∀ i, u i ≤ X.cut (w i) :=
  ⟨fun h i => cut_span_le.mp (h (w i)) i le_rfl,
   fun h _ => cut_span_le.mpr fun i hi => (h i).trans (X.antitone hi)⟩

end

/-! ## Combining -/

structure CanCombine (G : Scale) (f : ℝˢ → ℝˢ → ℝˢ) : Prop where
  mono {x y x' y'} : x ≤ x' → y ≤ y' → f x y ≤ f x' y'
  mod {x y} : G.Mod x → G.Mod y → G.Mod (f x y)
  legal : Legal f

namespace Rect

abbrev grid (s r : Grain G) := s.index ×ᵢ r.index

variable {s r : Grain G}

@[internal] def x (p : grid s r) := s.weight (ifst p)
@[internal] def y (p : grid s r) := r.weight (isnd p)

@[simp] theorem x_mem (p : grid s r) : x p ∈ s := Grain.weight_mem _
@[simp] theorem y_mem (p : grid s r) : y p ∈ r := Grain.weight_mem _
@[trop_trigger x] theorem x_mod (p : grid s r) : G.Mod (x p) := s.mod (x_mem _)
@[trop_trigger y] theorem y_mod (p : grid s r) : G.Mod (y p) := r.mod (y_mem _)

theorem exists_xy {a b} (ha : a ∈ s) (hb : b ∈ r) :
    ∃ p : grid s r, x p = a ∧ y p = b := by
  obtain ⟨i,rfl⟩ := Grain.exists_weight_eq ha
  obtain ⟨j,rfl⟩ := Grain.exists_weight_eq hb
  exact ⟨ipair i j, by simp [x,y]⟩

instance : Nonempty (grid s r) := (exists_xy s.lo_mem r.lo_mem).nonempty

def lo (X Y : V.Flag) (p : grid s r) := X.cut (x p) ⊓ Y.cut (y p)

@[legal] theorem legal_lo : Legal (@lo G κ C) := by unfold lo; legal

theorem join_lo {X Y : V.Flag} (hx : X.On s) (hy : Y.On r) :
    (⋁ₕ p : grid s r, lo X Y p) = ⊤ := by
  obtain ⟨p,a,b⟩ := exists_xy s.lo_mem r.lo_mem
  exact top_unique (le_trans (by simp [lo,a,b,hx.low le_rfl,hy.low le_rfl])
    (Sub.le_join _ p))

end Rect

open Rect
variable {X Y : V.Flag} {f : ℝˢ → ℝˢ → ℝˢ} {s r : Grain G}

def combineVia (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) : V.Flag :=
  have := h.legal
  span (fun p => f (x p) (y p)) _ (fun _ => h.mod (x_mod _) (y_mod _)) (join_lo hx hy)

@[legal] theorem legal_combineVia : Legal (@combineVia G κ C) := by unfold combineVia; legal

theorem combineVia_spec (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) {t u} :
    (combineVia h hx hy).cut t ≤ u ↔
      ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u := by
  rw [combineVia,cut_span_le]
  refine ⟨?_, fun k p e => k _ _ e⟩
  intro k a b ht
  rcases lt_or_ge s.hi a with h₁|h₁
  · simp [hx.high h₁]
  rcases lt_or_ge r.hi b with h₂|h₂
  · simp [hy.high h₂]
  rw [← hx.ceil h₁, ← hy.ceil h₂]
  obtain ⟨p,e,g⟩ := exists_xy (Grain.ceil_mem h₁) (Grain.ceil_mem h₂)
  rw [← e, ← g]
  apply k p
  rw [e,g]
  exact ht.trans (h.mono (Grain.le_ceil h₁) (Grain.le_ceil h₂))

/-- Apply a monotone binary function to two scores. -/
def combine (X Y : V.Flag) (f : ℝˢ → ℝˢ → ℝˢ) (h : CanCombine G f) : V.Flag :=
  combineVia h X.grain.choose_spec Y.grain.choose_spec

theorem cut_combine_le {h t u} :
    (X.combine Y f h).cut t ≤ u ↔ ∀ a b, t ≤ f a b → X.cut a ⊓ Y.cut b ≤ u :=
  combineVia_spec ..

theorem le_cut_combine {a b t} {h} (ht : t ≤ f a b) :
    X.cut a ⊓ Y.cut b ≤ (X.combine Y f h).cut t :=
  cut_combine_le.mp le_rfl a b ht

theorem combine_le {h} {Z : V.Flag} :
    X.combine Y f h ≤ Z ↔ ∀ a b, X.cut a ⊓ Y.cut b ≤ Z.cut (f a b) :=
  ⟨fun k a b => cut_combine_le.mp (k _) a b le_rfl,
   fun k _ => cut_combine_le.mpr fun a b ht => (k a b).trans (Z.antitone ht)⟩

theorem combine_eq (h : CanCombine G f) (hx : X.On s) (hy : Y.On r) :
    X.combine Y f h = combineVia h hx hy :=
  ext fun _ => eq_of_forall_ge_iff fun _ => by rw [cut_combine_le,combineVia_spec]

@[legal] theorem legal_combine : Legal (@combine G κ C) := by
  legal_intro I v hv p hp q hq op ho h hh
  obtain ⟨_,_,a⟩ := grains hp.asLegal
  obtain ⟨_,_,b⟩ := grains hq.asLegal
  rw [funext fun i => combine_eq (h i) (a i) (b i)]
  legal

theorem On.combine (hx : X.On s) (hy : Y.On r) {g : Grain G}
    (w : ∀ a ∈ s, ∀ b ∈ r, f a b ∈ g) {h} :
    (X.combine Y f h).On g := by
  rw [combine_eq h hx hy]; simp only [combineVia]
  exact span_on fun p => w _ (x_mem p) _ (y_mem p)

theorem Within.combine {a b c d} (hx : X.Within a b) (hy : Y.Within c d)
    {h : CanCombine G f} :
    (X.combine Y f h).Within (f a c) (f b d) where
  low k := top_unique (le_trans (by rw [hx.low le_rfl,hy.low le_rfl,inf_idem])
    (le_cut_combine k))
  high k := by
    rw [eq_bot_iff,cut_combine_le]
    intro i j e
    rcases lt_or_ge b i with x | x
    · simp [hx.high x]
    rcases lt_or_ge d j with y | y
    · simp [hy.high y]
    exact (not_le.mpr k (e.trans (h.mono x y))).elim

theorem combine_mono {X' Y' : V.Flag} (hx : X ≤ X') (hy : Y ≤ Y') {h} :
    X.combine Y f h ≤ X'.combine Y' f h :=
  combine_le.mpr fun a b => (inf_le_inf (hx a) (hy b)).trans (le_cut_combine le_rfl)

/-! ## Unary -/

def rescore (X : V.Flag) (f : ℝˢ → ℝˢ) (m : Monotone f)
    (b : ∀ ⦃x⦄, G.Mod x → G.Mod (f x)) (l : Legal f := by legal) : V.Flag :=
  X.combine X (fun x _ => f x) ⟨fun h _ => m h, fun h _ => b h, by legal⟩

@[legal] theorem legal_rescore : Legal (@rescore G κ C) := by unfold rescore; legal

variable {p : ℝˢ → ℝˢ} {m : Monotone p} {b : ∀ ⦃x⦄, G.Mod x → G.Mod (p x)} {l : Legal p}

theorem cut_rescore_le {t u} :
    (X.rescore p m b l).cut t ≤ u ↔ ∀ a, t ≤ p a → X.cut a ≤ u := by
  rw [rescore,cut_combine_le]
  exact ⟨fun h a e => (inf_idem _).symm.le.trans (h a a e),
    fun h a _ e => inf_le_left.trans (h a e)⟩

theorem le_cut_rescore {a t} (h : t ≤ p a) :
    X.cut a ≤ (X.rescore p m b l).cut t :=
  cut_rescore_le.mp le_rfl a h

theorem On.rescore (hx : X.On s) (w : ∀ a ∈ s, p a ∈ r) :
    (X.rescore p m b l).On r :=
  hx.combine hx (fun a e _ _ => w a e)

theorem Within.rescore {a c} (hx : X.Within a c) :
    (X.rescore p m b l).Within (p a) (p c) :=
  hx.combine hx

theorem rescore_mono (hx : X ≤ Y) :
    X.rescore p m b l ≤ Y.rescore p m b l := combine_mono hx hx


/- For a rescore, compute back a cut of X on the given grain. -/
open HMeasure in
def back (s : Grain G) (p : ℝˢ → ℝˢ) (t : ℝˢ) : ℝˢ :=
  ★[u := s.points, f := padPack (count s.points) p, c := s.hi](
    let v := u.filter (fun i => t ≤ f i)
    if h : v.Nonempty then v.min' h else c+1)

open HMeasure in
theorem back_le (m : Monotone p) {a t} (w : a ∈ s) (l : Legal p := by legal) :
    back s p t ≤ a ↔ t ≤ p a := by
  have hp : ∀ x ∈ s, padPack (count s.points) p x = p x := by
    intro x hx
    exact padPack_spec _ l x (by rwa [supp_count])
  unfold back
  let f := padPack (count s.points) p
  change ∀ x ∈ s, f x = p x at hp
  have k : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → f x ≤ f y := by
    intro x hx y hy e
    rw [hp x hx,hp y hy]; exact m e
  rw [← hp a w]
  have h := Grain.le_hi w
  standardize with w h k
  dsimp only
  split
  · next e =>
      exact ⟨fun b' => (Finset.mem_filter.mp (Finset.min'_mem _ e)).2.trans
        (k _ (Finset.mem_filter.mp (Finset.min'_mem _ e)).1 a w b'),
        fun he => Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨w,he⟩)⟩
  · next e =>
      exact iff_of_false (not_le.mpr (h.trans_lt (lt_add_one _)))
        (fun g => e ⟨_,Finset.mem_filter.mpr ⟨w,g⟩⟩)

theorem On.cut_rescore_of (hx : X.On s) {t c} (h : ∀ a ∈ s, c ≤ a ↔ t ≤ p a) :
    (X.rescore p m b l).cut t = X.cut c := by
  apply le_antisymm
  · rw [cut_rescore_le]
    exact fun _ e => hx.le fun a w v => (h a w).mpr (e.trans (m v))
  · rcases le_or_gt c s.hi with v|v
    · rw [← hx.ceil v]
      exact le_cut_rescore ((h _ (Grain.ceil_mem v)).mp (Grain.le_ceil v))
    · rw [hx.high v]; exact bot_le

theorem On.cut_rescore (hx : X.On s) {t} :
    (X.rescore p m b l).cut t = X.cut (back s p t) :=
  hx.cut_rescore_of fun _ w => back_le m w l

theorem cut_rescore_of {t c} (h : ∀ a, c ≤ a ↔ t ≤ p a) :
    (X.rescore p m b l).cut t = X.cut c :=
  let ⟨_,hx⟩ := X.grain; hx.cut_rescore_of fun _ _ => h _

theorem _root_.OAI.NumberTheory.RankCircuits.HX.CutMap.map_rescore
    {κ₁ : HX.Sig G} {D : HX G κ₁} {W : D.Obj} (g : CutMap V W) (X : V.Flag) :
    g.map (X.rescore p m b l) = (g.map X).rescore p m b l := by
  obtain ⟨_,hx⟩ := X.grain
  ext1
  rw [CutMap.cut_map,hx.cut_rescore,(hx.map g).cut_rescore,CutMap.cut_map]

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
