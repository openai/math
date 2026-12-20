/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Combine

/-!
# Cone operations on flags
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

instance : Add V.Flag := ⟨fun X Y =>
  X.combine Y (· + ·) ⟨fun h k => add_le_add h k, fun m n => m.add n, by legal⟩⟩

def shift (X : V.Flag) (a : ℝˢ) (ma : G.Mod a := by score_mod) : V.Flag :=
  X.rescore (· + a) (fun _ _ h => add_le_add h le_rfl) (fun _ m => m.add ma)

/-- Multiply scores by max a 0. -/
def scale (X : V.Flag) (a : ℝˢ) (ma : G.Mod a := by score_mod) : V.Flag :=
  X.rescore (fun x => max a 0 * x)
    (fun _ _ h => mul_le_mul_of_nonneg_left h (le_max_right ..))
    (fun _ m => (ma.max G.mod_zero).mul m)

/-- Segment X→Y at clamped parameter. -/
def seg (X Y : V.Flag) (t : ℝˢ) :=
  X.scale (1 - min (max t 0) 1) + Y.scale (min (max t 0) 1)

/-- Clip to [a,b]; constant b when a > b. -/
def clamp (X : V.Flag) (a b : ℝˢ)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :=
  (X ⊔ V.const a ma) ⊓ V.const b mb

def clip (X : V.Flag) (b : ℝˢ) (mb : G.Mod b := by score_mod) := X.clamp (-b) b mb.neg mb

@[legal] theorem legal_add : Legal (fun (V : C.Obj) (X Y : V.Flag) => X + Y) := by legal
@[legal] theorem legal_shift : Legal (@shift G κ C) := by unfold shift; legal
@[legal] theorem legal_scale : Legal (@scale G κ C) := by unfold scale; legal
@[legal] theorem legal_seg : Legal (@seg G κ C) := by unfold seg; legal
@[legal] theorem legal_clamp : Legal (@clamp G κ C) := by unfold clamp; legal
@[legal] theorem legal_clip : Legal (@clip G κ C) := by unfold clip; legal

variable {X Y X' Y' : V.Flag} {s r : Grain G} {u : V.Sub}
variable {a b c d t : ℝˢ} {ma : G.Mod a} {mb : G.Mod b}

theorem cut_add_le : (X + Y).cut t ≤ u ↔
    ∀ x y, t ≤ x + y → X.cut x ⊓ Y.cut y ≤ u :=
  cut_combine_le

theorem le_cut_add (h : t ≤ a + b) : X.cut a ⊓ Y.cut b ≤ (X + Y).cut t :=
  cut_add_le.mp le_rfl a b h

theorem add_mono (h : X ≤ X') (k : Y ≤ Y') : X + Y ≤ X' + Y' := combine_mono h k

theorem On.add (h : X.On s) (k : Y.On r) : (X + Y).On (s+r) :=
  h.combine k fun _ x _ y => Grain.add_mem x y

theorem Within.add (h : X.Within a b) (k : Y.Within c d) :
    (X + Y).Within (a+c) (b+d) := h.combine k

theorem box.add (h : X.box a) (k : Y.box b) : (X + Y).box (a+b) := by
  unfold box; rw [neg_add]; exact Within.add h k

@[simp] theorem cut_shift : (X.shift a ma).cut t = X.cut (t - a) :=
  cut_rescore_of fun _ => sub_le_iff_le_add

theorem shift_mono (h : X ≤ X') (k : a ≤ b) : X.shift a ma ≤ X'.shift b mb :=
  fun t => by rw [cut_shift,cut_shift]; exact (h _).trans (X'.antitone (by trop))

theorem On.shift (hx : X.On s) (h : ∀ x ∈ s, x + a ∈ r) :
    (X.shift a ma).On r := hx.rescore h

theorem Within.shift (hx : X.Within c d) (a) (ma : G.Mod a := by score_mod) :
    (X.shift a ma).Within (c+a) (d+a) := hx.rescore

theorem box.shift (hx : X.box c) (a) (ma : G.Mod a := by score_mod) :
    (X.shift a ma).box (c + |a|) :=
  (Within.shift hx a ma).mono (by trop) (by trop)

theorem cut_scale (h : 0 < a) : (X.scale a ma).cut t = X.cut (t / a) :=
  cut_rescore_of fun x => by simp only [max_eq_left h.le,div_le_iff₀' h]

theorem scale_mono (h : X ≤ X') : X.scale a ma ≤ X'.scale a ma := rescore_mono h

theorem On.scale (hx : X.On s) (h : ∀ x ∈ s, max a 0 * x ∈ r) :
    (X.scale a ma).On r := hx.rescore h

theorem Within.scale (hx : X.Within c d) (a) (ma : G.Mod a := by score_mod) :
    (X.scale a ma).Within (max a 0 * c) (max a 0 * d) := hx.rescore

theorem box.scale (hx : X.box c) (a) (ma : G.Mod a := by score_mod) :
    (X.scale a ma).box (max a 0 * c) := by
  unfold box; rw [← mul_neg]; exact Within.scale hx a ma

theorem seg_mono (h : X ≤ X') (k : Y ≤ Y') : X.seg Y t ≤ X'.seg Y' t :=
  add_mono (scale_mono h) (scale_mono k)

theorem Within.seg (hx : X.Within a b) (hy : Y.Within a b) (t) :
    (X.seg Y t).Within a b := by
  let z := min (max t 0) 1
  have ez : 0 ≤ z ∧ z ≤ 1 := by unfold z; trop
  have h := (hx.scale (1-z)).add (hy.scale z)
  rw [max_eq_left ez.1,max_eq_left (sub_nonneg.mpr ez.2),
    ← add_mul, ← add_mul, sub_add_cancel, one_mul, one_mul] at h
  exact h

@[simp] theorem cut_clamp : (X.clamp a b ma mb).cut t =
    if b < t then ⊥ else if t ≤ a then ⊤ else X.cut t := by
  simp only [clamp,cut_inf,cut_sup,cut_const,← not_le]
  split_ifs <;> simp

@[simp] theorem cut_clip : (X.clip b mb).cut t =
    if b < t then ⊥ else if t ≤ -b then ⊤ else X.cut t := cut_clamp

theorem On.clamp (hx : X.On s) (ha : a ∈ s) (hb : b ∈ s) :
    (X.clamp a b ma mb).On s :=
  (hx.sup (on_const ha)).inf (on_const hb)

theorem clamp_within (h : a ≤ b) : (X.clamp a b ma mb).Within a b where
  low k := by rw [cut_clamp, ite_eq_right (not_lt.mpr (k.trans h)), ite_eq_left k]
  high k := by rw [cut_clamp, ite_eq_left k]

theorem Within.clamp (hx : X.Within a b) : X.clamp a b ma mb = X :=
  let ⟨h,k⟩ := (within_iff X a b ma mb).mp hx
  by rw [Flag.clamp,sup_eq_left.mpr h,inf_eq_left.mpr k]

theorem clip_box (h : 0 ≤ b) : (X.clip b mb).box b := clamp_within (by trop)

theorem box.clip (hx : X.box b) : X.clip b mb = X := hx.clamp

theorem scale_of_nonpos (h : a ≤ 0) : X.scale a ma = 0 := by
  obtain ⟨_,_,_,hx⟩ := X.exists_box
  have k := hx.scale a ma
  rw [max_eq_right h,zero_mul] at k
  obtain ⟨l,r⟩ := (within_iff _ (-0) 0).mp k
  exact le_antisymm r (by simpa using l)

theorem On.trim (hx : X.On s) (hx' : X.Within a b)
    (h : ∀ x ∈ s, min (max x a) b ∈ r) : X.On r := by
  -- clamp support
  constructor
  · intro t u k
    rcases le_or_gt u a with l | l
    · rw [hx'.low l]; exact le_top
    rcases lt_or_ge b t with m | m
    · rw [hx'.high m]; exact bot_le
    exact hx.le fun x e w => by trop [k _ (h x e) (by trop)]
  · intro t k
    rcases le_or_gt t a with l | l
    · exact hx'.low l
    exact hx.full fun x e => by trop [k _ (h x e)]
  · intro t k
    rcases lt_or_ge b t with l | l
    · exact hx'.high l
    exact hx.empty fun x e => by trop [k _ (h x e)]

theorem Within.trim (hx : X.Within a b) (hab : a ≤ b)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :
    ∃ s, X.On s ∧ ∀ x ∈ s, a ≤ x ∧ x ≤ b := by
  obtain ⟨s,h⟩ := X.grain
  refine ⟨s.map (fun x => min (max x a) b) (fun _ e => ((s.mod e).max ma).min mb),
    h.trim hx (fun x e => Grain.mem_map.mpr ⟨x,e,rfl⟩), ?_⟩
  intro x e
  obtain ⟨y,_,rfl⟩ := Grain.mem_map.mp e
  trop

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.CutMap
open NSA
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable (f : CutMap V W) (X : V.Flag)

@[simp] theorem map_shift (a ma) : f.map (X.shift a ma) = (f.map X).shift a ma :=
  f.map_rescore X

@[simp] theorem map_scale (a ma) : f.map (X.scale a ma) = (f.map X).scale a ma :=
  f.map_rescore X

@[simp] theorem map_clamp (a b ma mb) :
    f.map (X.clamp a b ma mb) = (f.map X).clamp a b ma mb := by
  ext1; simp; split_ifs <;> simp
@[simp] theorem map_clip (b mb) :
    f.map (X.clip b mb) = (f.map X).clip b mb := f.map_clamp ..

end OAI.NumberTheory.RankCircuits.HX.CutMap
