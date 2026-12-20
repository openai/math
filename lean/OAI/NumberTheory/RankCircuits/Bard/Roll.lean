module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Trine
public import OAI.NumberTheory.RankCircuits.Bard.Joule

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync
open scoped Cabinet

local notation "C" => z.harpCab
local notation "R" => z.harpRotor
local notation "G" => z.main.G
local notation "g" => gS.v

open Cabinet (Ink)
namespace Bale

variable {z} {u v w : Rod z.E} {α β : Ink}

open Rotor.Trine (window)
variable {f x y f' x' y' : z.Bale} {k l q : ℝˢ}

variable (z) in
structure Rich (β : Ink) (q : ℝˢ) : Prop where
  bid : Bid q
  one : ((R).charge β).val =ₐ[g] q
  two : ((R).charge (β+β)).val =ₐ[g] 4*q

theorem rich (a : z.Pigment α) {m : ℕˢ} (b : Bid m) :
    Rich z (m • α) ((m : ℝˢ)^2) where
  bid := by trop
  one := (a.splash b.2.1).2
  two := by
    rw [show m • α + m • α = (m+m) • α by standardize; exact (add_nsmul ..).symm]
    have e : ((m+m : ℕˢ) : ℝˢ) = m+m := by standardize; push_cast; rfl
    have t := (a.splash (m:=m+m) (by trop)).2
    rw [e] at t
    xtrop -triggers only [t]

theorem rich_base (a : z.Pigment α) : Rich z α 1 := by
  have one : ((1:ℕˢ):ℝˢ) = 1 := by standardize; simp
  have := rich a (m:=1) (by trop)
  rwa [show (1:ℕˢ) • α = α by standardize; simp,
    one,one_pow] at this

theorem Rich.neg (h : Rich z β q) : Rich z (-β) q where
  bid := h.bid
  one := by rw [Rotor.charge_neg]; exact h.one
  two := by rw [show -β + -β = -(β+β) by abel, Rotor.charge_neg]; exact h.two

private theorem works
    (k_ : 0 ≤ k ∧ gS.Mod k) (l_ : Bid l) (h : Rich z β q) :
    Rotor.Trine.Works (R) ((G).res k) ((G).res l) ((G).res q) β := by
  rcases h with ⟨b,o,t⟩
  constructor <;> rw [harpB]
  · rtrop only [k_]
  · rtrop only [l_]
  · rtrop only [l_,b]
  · rtrop only [b,o]
  · rtrop only [b,t]

def D (x y : z.Bale) := dsq x.face y.face

theorem D_mod (x y : z.Bale) : gS.Mod (D x y) := by
  unfold D; trop only [x.len_mod y]

theorem D_dist (x y : z.Bale) :
    (sqDist x.flag y.flag).val =ₐ[g] D x y := by
  unfold D; trop only [x.dist y]

theorem window_mod (k_ : gS.Mod k) (l_ : gS.Mod l) (f x y b : z.Bale) :
    gS.Mod (window D k l f x y b) := by
  unfold window
  trop -triggers [f.D_mod b,b.D_mod x,b.D_mod y,f.D_mod x,f.D_mod y,x.D_mod y]

private theorem window_eq (k_ : gS.Mod k) (l_ : gS.Mod l) (f x y b : z.Bale) :
    (window sqDist ((G).res k) ((G).res l) f.flag x.flag y.flag b.flag).val
      =ₐ[g] window D k l f x y b := by
  unfold window
  xrtrop [f.D_dist b,b.D_dist x,b.D_dist y,f.D_dist x,f.D_dist y,x.D_dist y,
    f.D_mod b,b.D_mod x,b.D_mod y,f.D_mod x,f.D_mod y,x.D_mod y]

def Paid (x : z.Bale) (u : Rod z.E) (v : (C).Line) (β : Ink) (y : z.Bale) :=
  (R).Places u baleCap v β x.flag y.flag

theorem Paid.mod {i} (p : Paid x u i β y) : gS.Mod y.cost :=
  ((y.ready u).mp p.ready).1

section
variable (z) in
@[trop_unfold] private def Blend (x : (G).R) (a : ℝˢ) := x.val =ₐ[g] a

variable (z) in
@[trop_unfold] private def Brush (x : (G).R) (a : ℝˢ) :=
  x.val =ₐ[(G).v] a ∧ gS.Mod a

variable {c d : z.main.G.R} {a b : ℝˢ}

private theorem Blend.add (p : Blend z c a) (r : Blend z d b) :
    Blend z (c+d) (a+b) := by rtrop

private theorem Blend.half (p : Blend z c a) : Blend z (c/2) (a/2) := by rtrop

private theorem Blend.quarter (p : Blend z c a) : Blend z (c/4) (a/4) := by rtrop

private theorem Blend.le (p : Blend z c a) (r : Blend z d b)
    (h : c ≤ₐ[(R).B] d) : a ≤ₐ[g] b := by rw [harpB] at h; rtrop

private theorem Brush.add (p : Brush z c a) (r : Brush z d b) :
    Brush z (c+d) (a+b) := by rtrop

private theorem Brush.half (p : Brush z c a) : Brush z (c/2) (a/2) := by rtrop

private theorem Brush.mul (p : Brush z c a) (r : Brush z d b) :
    Brush z (c*d) (a*b) := by xrtrop

private theorem Brush.scale (p : Brush z c a) (r : Blend z d b) :
    Blend z (c*d) (a*b) := by xrtrop [a*d.val]

end

private theorem brush (z : Archive) [z.Ukulele] {k : ℝˢ} (m : gS.Mod k) :
    Brush z (z.main.G.res k) k := by rtrop

theorem roll {i : (C).Line}
    (k_ : 0 ≤ k ∧ gS.Mod k) (l_ : Bid l) (h : Rich z β q) (ok : (C).Works i)
    (p : Paid f u i 0 f') (r : Paid x u i β x') (s : Paid y u i (-β) y') :
    ∃ (b : z.Bale) (t : Pick z.E), Blue t ∧
      (k+l)*(b.move ((C).play hiSlot i)).cost +
        (l*q)*b.joule u t + (l*q)/2 * window D k l f x y b
        ≤ₐ[g] k*f'.cost + l*(x'.cost+y'.cost)/2 ∧
      ∀ d, obj ((C).play hiSlot i) (l*q) x y b ≤ₐ[g]
        obj ((C).play hiSlot i) (l*q) x y d := by
  obtain ⟨F,t,box,T,a,best⟩ :=
    Rotor.Trine.draw (works k_ l_ h) ok z.harpCap p r s
  let b : z.Bale := ⟨_,box⟩

  have cost_ (d : z.Bale) : Blend z (z.harpStage.height d.flag) d.cost := AlmostEq.refl _
  have moved (d : z.Bale) := cost_ (d.move ((C).play hiSlot i))
  have k₁ := brush z k_.2
  have l₁ := brush z l_.2.1
  have n₁ := l₁.mul (brush z h.bid.2.1)
  refine ⟨b,t,T,?_,?_⟩
  · exact Blend.le
      ((((k₁.add l₁).scale (moved b)).add (n₁.scale (b.energy u T))).add
        (n₁.half.scale (window_eq k_.2 l_.2.1 f x y b)))
      ((k₁.scale (cost_ _)).add ((l₁.scale ((cost_ _).add (cost_ _))).half))
      a
  · intro d
    have prox (v : z.Bale) :=
      (moved v).add (n₁.scale (Blend.add (z:=z) (v.D_dist x) (v.D_dist y))).quarter
    exact (prox b).le (prox d) (best d.flag d.box)

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
