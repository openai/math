/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Flag
public import OAI.NumberTheory.RankCircuits.Flags.Layer

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj}

variable {W : D.Obj}

section
variable (X : V.Flag) (Y : W.Flag) (h : V.Sub → W.Sub → G.R)

def diff (t) := h (X.cut t) (Y.cut t) - h ((0 : V.Flag).cut t) ((0 : W.Flag).cut t)

@[legal] theorem legal_diff : Legal (@diff G κ C κ₁ D) := by unfold diff; legal

theorem diff_on {a b} (hx : X.Within a b) (hy : Y.Within a b)
    (l : a ≤ 0) (r : 0 ≤ b) : VanishesOutside (X.diff Y h) a b := by
  intro t k
  unfold diff
  rcases le_or_gt t a with e | e
  · simp [hx.low e,hy.low e,e.trans l]
  · have g : b < t := not_le.mp fun f => k ⟨e,f⟩
    simp [hx.high g,hy.high g,not_le.mpr (r.trans_lt g)]

def crossDensity (lh : Legal h) : Piece G :=
  ⟨_,by legal,
    let ⟨_,m,_,x⟩ := X.exists_box
    let ⟨_,n,_,y⟩ := Y.exists_box
    ⟨_,m.max n,diff_on X Y h (x.mono (by trop)) (y.mono (by trop)) (by trop) (by trop)⟩⟩

@[legal] theorem legal_crossDensity : Legal (@crossDensity G κ C κ₁ D) := by
  legal_intro I v hv w hw x hx y hy f hf l hl
  obtain ⟨_,m,_,s⟩ := boxes hx.asLegal
  obtain ⟨_,n,_,r⟩ := boxes hy.asLegal
  rw [plot_iff_legal,Piece.legal_iff (I := I)]
  exact ⟨show Legal (fun i => (x i).diff (y i) (f i)) by legal,_,m.max n,fun i =>
    diff_on _ _ _ ((s i).mono (by trop)) ((r i).mono (by trop)) (by trop) (by trop)⟩

@[layer_val] theorem crossDensity_val (lh t) : X.crossDensity Y h lh t =
    h (X.cut t) (Y.cut t) - h ((0 : V.Flag).cut t) ((0 : W.Flag).cut t) := rfl

open Classical in
/-- Two-flag layer lift. Zero for illegal input. -/
def cross := if l : Legal h then (X.crossDensity Y h l).integral else 0

@[layer_integral] theorem cross_layer (l : Legal h) :
    X.cross Y h = (X.crossDensity Y h l).integral := dite_eq_left l

@[legal] theorem legal_cross : Legal (@cross G κ C κ₁ D) := by
  legal_intro I v hv w hw x hx y hy f hf
  rw [funext fun i => cross_layer _ _ _ (hf.legal i)]
  legal

end

variable (X : V.Flag) (h : V.Sub → G.R)

/-- The layer lift; no condition needed on h(⊥) or h(⊤). -/
def lift := X.cross X (fun x _ => h x)

@[legal] theorem legal_lift : Legal (@lift G κ C) := by unfold lift; legal

def density (lh : Legal h) := X.crossDensity X (fun x _ => h x) (by legal)

@[legal] theorem legal_density : Legal (@density G κ C) := by unfold density; legal

@[layer_integral] theorem lift_layer (lh : Legal h) :
    X.lift h = (X.density h lh).integral :=
  cross_layer ..

@[layer_val] theorem density_val (lh t) :
    X.density h lh t = h (X.cut t) - h ((0 : V.Flag).cut t) := rfl

theorem lift_const (a ma) (lh : Legal h := by legal) :
    (V.const a ma).lift h = G.res a * (h ⊤ - h ⊥) := by
  rw [← Piece.integral_stair _ ma]
  layer t
  rw [cut_const,cut_zero]
  split_ifs <;> ring

@[simp] theorem lift_zero : (0 : V.Flag).lift h = 0 := by
  rw [lift,cross]; split
  · layer t; simp
  · rfl

theorem lift_add (k) (lh : Legal h := by legal) (lk : Legal k := by legal) :
    X.lift (fun x => h x + k x) = X.lift h + X.lift k := by
  layer t; ring

theorem lift_neg (lh : Legal h := by legal) :
    X.lift (fun x => -h x) = -X.lift h := by
  layer t; ring

theorem lift_sub (k) (lh : Legal h := by legal) (lk : Legal k := by legal) :
    X.lift (fun x => h x - k x) = X.lift h - X.lift k := by
  layer t; ring

theorem lift_mul (c : G.R) (lh : Legal h := by legal) :
    X.lift (fun x => c * h x) = c * X.lift h := by
  layer t; ring

theorem lift_div (c : G.R) (lh : Legal h := by legal) :
    X.lift (fun x => h x / c) = X.lift h / c := by
  layer t; ring

theorem lift_mix {I : NSA.Obj.{0}} (μ : HMeasure I) [G.ModMass μ] [HMeasure.SlimSupport μ]
    (f : I → V.Sub → G.R) (lf : Legal f := by legal) :
    X.lift (fun x => reval μ (fun i => f i x)) =
      reval μ (fun i => X.lift (f i)) := by
  layer t
  open Tally in focus_sum
  intro; rfl

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.NSA
variable {G : Scale} {κ : HX.Sig G}

def Piece.window (a b : ℝˢ) (ma : G.Mod a) (mb : G.Mod b)
    (f : ℝˢ → G.R) (l : Legal f) :=
  Piece.make (fun t => if a < t ∧ t ≤ b then f t else 0) (by legal)
    a b ma mb (fun _ h => ite_eq_right h)

@[legal] theorem Piece.legal_window : Legal (@window G) := by unfold window; legal

@[layer_val] theorem Piece.window_val (a b ma mb) (f : ℝˢ → G.R) (l t) :
    Piece.window a b ma mb f l t = if a < t ∧ t ≤ b then f t else 0 := rfl

/-- Line integral on (a,b]. -/
def lineInt (a b : ℝˢ) (f : ℝˢ → G.R)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod) :=
  reval (G.line a b ma mb) f

@[legal] theorem legal_lineInt : Legal (@lineInt G) := by unfold lineInt; legal

open Tally in
@[layer_integral] theorem lineInt_layer (a b) (f : ℝˢ → G.R) (ma mb) (l : Legal f) :
    lineInt a b f ma mb = (Piece.window a b ma mb f l).integral := by
  rw [lineInt, Piece.integral_eq ma mb (fun _ h => ite_eq_right h)]
  focus_sum +ae
  intro t ht; exact (ite_eq_left (Scale.line_supp ht)).symm

open Growth in
theorem lineInt_const {a b : ℝˢ} (h : a ≤ b) (x : G.R) {ma mb} :
    lineInt a b (fun _ => x) ma mb = (G.res b - G.res a) * x := by
  rw [lineInt,Scale.reval_line_const,max_eq_left (by rtrop)]

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {κ₁ : HX.Sig G} {D : HX G κ₁} {V : C.Obj} {W : D.Obj}
variable {X : V.Flag} {Y : W.Flag} {a b : ℝˢ}

/-- Layer formula on (a,b]. -/
theorem Within.cross (hx : X.Within a b) (hy : Y.Within a b) (e : a ≤ b)
    (h : V.Sub → W.Sub → G.R)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod)
    (l : Legal h := by legal) :
    X.cross Y h =
      G.res a * h ⊤ ⊤ - G.res b * h ⊥ ⊥ +
      lineInt a b (fun t => h (X.cut t) (Y.cut t)) ma mb := by
  rw [← Piece.integral_stair _ ma, ← Piece.integral_stair _ mb]
  layer t
  simp only [cut_zero]
  rcases le_or_gt t a with lo | lo
  · rw [hx.low lo,hy.low lo,ite_eq_left lo,ite_eq_left (lo.trans e),
      ite_eq_right (mt And.left (not_lt.mpr lo))]
    split <;> ring
  rw [ite_eq_right (not_le.mpr lo)]
  rcases le_or_gt t b with hi | hi
  · rw [ite_eq_left hi, ite_eq_left (And.intro lo hi)]; split <;> ring
  · rw [hx.high hi,hy.high hi, ite_eq_right (not_le.mpr hi),
      ite_eq_right (mt And.right (not_le.mpr hi))]
    split <;> ring

theorem Within.lift (hx : X.Within a b) (e : a ≤ b) (h : V.Sub → G.R)
    (ma : G.Mod a := by score_mod) (mb : G.Mod b := by score_mod)
    (l : Legal h := by legal) :
    X.lift h = G.res a * h ⊤ - G.res b * h ⊥ + lineInt a b (fun t => h (X.cut t)) ma mb :=
  hx.cross hx e (fun x _ => h x) ma mb

theorem lift_comm (X : V.Flag) (Y : W.Flag) (h : V.Sub → W.Sub → G.R)
    (l : Legal h := by legal) :
    X.lift (fun x => Y.lift (fun y => h x y)) =
      Y.lift (fun y => X.lift (fun x => h x y)) := by
  obtain ⟨r,m,e,hx⟩ := X.exists_box
  have w : X.Within (-r) r := hx
  have z : -r ≤ r := by trop
  rw [w.lift z _ m.neg m, funext fun y => w.lift z (fun x => h x y) m.neg m]
  unfold lineInt
  rw [Y.lift_add _ _, Y.lift_sub _ _, Y.lift_mul _ _, Y.lift_mul _ _,
    Y.lift_mix _ (fun t y => h (X.cut t) y)]

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
