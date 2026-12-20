/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Pair

public section
@[expose] noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
set_option synthInstance.maxSize 4096
namespace OAI.NumberTheory.RankCircuits
open NSA Growth
variable {G : Scale}


namespace NSA.Piece
open Tally

/-- Density of a single cell difference. -/
def slope (x : ℝˢ) (m : G.Mod x) : Piece G :=
  make (fun t => 2 * G.res' (if 0 < t then max (x - t) 0 else 0) (by split <;> trop)) (by legal) 0 x G.mod_zero m
    (by intro t h; simp only [Scale.res']
        rw [show (if 0 < t then max (x-t) 0 else 0) = 0 by split <;> trop,Scale.res_zero,mul_zero])
@[legal] theorem legal_slope : Legal (@slope G) := by unfold slope; legal

theorem slope_val (x : ℝˢ) (m : G.Mod x) (t) (mt : G.Mod t) :
    slope x m t = if 0 < t then 2 * max (G.res x - G.res t) 0 else 0 := by
  simp only [slope,make_val, Scale.res']
  split <;> rtrop

theorem made_on (f : ℝˢ → G.R) (l a b ma mb s) :
    (make f l a b ma mb s).On a b := s

theorem integral_slope (x : ℝˢ) (m : G.Mod x) :
    (slope x m).integral = max (G.res x) 0 ^ 2 := by
  rw [integral_eq G.mod_zero m (show (slope x m).On 0 x from made_on _ _ _ _ _ _ _)]
  let μ := G.line 0 x G.mod_zero m
  calc
    _ = 2 * (reval μ (fun _ => G.res x) - reval μ G.res) := by
      let p (t : ℝˢ) := G.res x - slope x m t / 2
      have e := reval_approx_on μ (f := p) (g := fun t => t) (by legal) (by
        intro t h
        obtain ⟨l,u⟩ := Scale.line_supp h
        dsimp only [p]
        rw [slope_val x m t (by trop),ite_eq_left l]
        rtrop)
      have e' := reval_approx_on μ (f := G.res) (g := fun t => t) (by legal) (by
        intro t h; rtrop [Scale.line_supp h])
      rw [show reval μ G.res = reval μ p by rtrop only [e,e']]
      unfold p
      focus_sum; intro t
      cash
    _ = _ := by
      rw [Scale.reval_line_const, Scale.reval_line_id,Scale.res_zero]
      cash

end NSA.Piece

namespace HX.Obj
open Tally

variable {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

namespace Flag
variable (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag)

def stain (t u : ℝˢ) : G.R :=
  if 0 < t then 2 * (f.image (X.cut (u+t))).leak (Y.cut u) else 0
@[legal] theorem legal_stain : Legal (@stain G _ C) := by unfold stain; legal

theorem stain_support {a b} (hx : X.box a) (hy : Y.box b)
    {t u} (z : X.stain f Y t u ≠ 0) :
    0 < t ∧ u+t ≤ a ∧ -b < u := by
  unfold stain at z
  split at z
  · refine ⟨by assumption, le_of_not_gt fun h => z ?_, lt_of_not_ge fun h => z ?_⟩
    · simp [hx.high h]
    · simp [hy.low h]
  · contradiction

theorem stain_on {a b} (hx : X.box a) (hy : Y.box b) (t) :
    VanishesOutside (X.stain f Y t) (-max a b) (max a b) := by
  intro u e
  by_contra z; trop [X.stain_support f Y hx hy z]

def stainRow (t : ℝˢ) : Piece G :=
  ⟨X.stain f Y t, by legal, by
    obtain ⟨_, m, _, x⟩ := X.exists_box
    obtain ⟨_, n, _, y⟩ := Y.exists_box
    exact ⟨_,m.max n,X.stain_on f Y x y t⟩⟩

@[layer_val] theorem stainRow_val (t u) :
    X.stainRow f Y t u = X.stain f Y t u := rfl

@[legal] theorem legal_stainRow : Legal (@stainRow G _ C) := by
  legal_intro I v hv w hw x hx g hg y hy t ht
  obtain ⟨_,m,_,xs⟩ := boxes hx.asLegal
  obtain ⟨_,n,_,ys⟩ := boxes hy.asLegal
  rw [plot_iff_legal,Piece.legal_iff (I := I)]
  refine ⟨show Legal (fun i => (x i).stain (g i) (y i) (t i)) by legal,
    _,m.max n,fun i => stain_on _ _ _ (xs i) (ys i) _⟩

theorem stainRow_on {a b} (hx : X.box a) (hy : Y.box b) :
    VanishesOutside (fun t => (X.stainRow f Y t).integral) (-(a+b)) (a+b) := by
  intro t e
  change (X.stainRow f Y t).integral = _
  layer u
  by_contra z; trop [X.stain_support f Y hx hy z]

def pond : Piece G :=
  ⟨fun t => (X.stainRow f Y t).integral, by legal, by
    obtain ⟨_, m, _, x⟩ := X.exists_box
    obtain ⟨_, n, _, y⟩ := Y.exists_box
    exact ⟨_,m.add n,X.stainRow_on f Y x y⟩⟩

@[layer_val] theorem pond_val (t) :
    X.pond f Y t = (X.stainRow f Y t).integral := rfl

@[legal] theorem legal_pond : Legal (@pond G _ C) := by
  legal_intro I v hv w hw x hx g hg y hy
  obtain ⟨_,m,_,xs⟩ := boxes hx.asLegal
  obtain ⟨_,n,_,ys⟩ := boxes hy.asLegal
  rw [plot_iff_legal,Piece.legal_iff (I := I)]
  exact ⟨show Legal (fun i t => ((x i).stainRow (g i) (y i) t).integral) by legal,
    _,m.add n,fun i => stainRow_on _ _ _ (xs i) (ys i)⟩

/-- Squared-directional leakage along a map. -/
@[layer_integral] def bleed := (X.pond f Y).integral

@[legal] theorem legal_bleed : Legal (@bleed G _ C) := by unfold bleed; legal

theorem stainRow_slide (t) (mt : G.Mod t) :
    (X.stainRow f Y t).integral =
      if 0 < t then 2 * (X.shift (-t) mt.neg).leak f Y else 0 := by
  split
  · rename_i e
    layer u; rw [cut_shift,sub_neg_eq_add,stain,ite_eq_left e]
  · rename_i e
    layer u; rw [stain,ite_eq_right e]


theorem bleed_nonneg : 0 ≤ X.bleed f Y := by
  layer t; layer u
  unfold stain
  split
  · exact mul_nonneg (by norm_num) (Sub.leak_nonneg ..)
  · exact le_rfl

variable (Y : V.Flag)

/-- Directed hinge² at zero. -/
@[layer_integral] def pondSq := X.bleed (Hom.id V) Y

/-- Distance². -/
@[layer_integral] def chordSq := X.pondSq Y + Y.pondSq X

@[legal] theorem legal_pondSq : Legal (@pondSq G _ C) := by unfold pondSq; legal
@[legal] theorem legal_chordSq : Legal (@chordSq G _ C) := by unfold chordSq; legal

theorem stain_id (t u) : X.stain (Hom.id V) Y t u =
    if 0 < t then 2 * (X.cut (u+t)).leak (Y.cut u) else 0 := by
  have e (u : V.Sub) : (Hom.id V).image u = u := by ext; simp [Hom.mem_image]
  rw [stain,e]

theorem pondSq_nonneg : 0 ≤ X.pondSq Y := bleed_nonneg ..
theorem chordSq_nonneg : 0 ≤ X.chordSq Y := add_nonneg (pondSq_nonneg ..) (pondSq_nonneg ..)
theorem chordSq_comm : X.chordSq Y = Y.chordSq X := add_comm ..

end Flag

namespace Frame.Code
variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)


theorem pondSq : X.pondSq Y = Scale.sum (fun i => max (x.res i - y.res i) 0 ^ 2 * F.mass i) := by
  calc
    _ = Scale.sum (fun i =>
          (Piece.slope _ ((x.mod i).sub (y.mod i))).integral * F.mass i) := by
      layer t mt
      rw [Flag.stainRow_slide _ _ _ _ mt,Flag.leak_id,(x.shift (-t) mt.neg).over y]
      split
      · rename_i h
        focus_sum; intro i
        rw [Piece.slope_val _ _ _ mt,ite_eq_left h,res_shift,Scale.res_sub (x.mod i) (y.mod i),
          Scale.res_neg]
        simp only [res,Scale.res']
        cash
      · rename_i h
        focus_sum; intro i
        rw [Piece.slope_val _ _ _ mt,ite_eq_right h,zero_mul]
    _ = _ := by
      focus_sum; intro i
      rw [Piece.integral_slope,Scale.res_sub (x.mod i) (y.mod i)]; rfl

theorem chordSq :
    X.chordSq Y = Scale.sum (fun i => (x.res i - y.res i)^2 * F.mass i) := by
  rw [Flag.chordSq,x.pondSq y,y.pondSq x]
  focus_sum; intro i; rw [← add_mul]; congr 1; cash [x.res i - y.res i]

end Frame.Code

namespace Flag
variable (X Y : V.Flag)

theorem chordSq_eq :
    X.chordSq Y = X.pair X + Y.pair Y - 2 * X.pair Y := by
  obtain ⟨_,x,y,_⟩ := X.frame Y
  rw [x.chordSq y,x.pair x, y.pair y,x.pair y]
  focus_sum; intro i; cash

theorem pondSq_eq : X.pondSq Y = (X ⊔ Y).chordSq Y := by
  obtain ⟨_,x,y,_⟩ := X.frame Y
  rw [x.pondSq y,(x.sup y).chordSq y]
  focus_sum; intro i; rw [Frame.Code.res_sup]; cash

@[simp] theorem chordSq_self : X.chordSq X = 0 := by rw [chordSq_eq]; ring
@[simp] theorem pondSq_self : X.pondSq X = 0 := by simp [pondSq_eq]

end Flag
end HX.Obj
end OAI.NumberTheory.RankCircuits
