module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Net
public import OAI.NumberTheory.RankCircuits.Bard.Stamp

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

variable {z} {u v : Rod z.E} {α β : Ink}

open Rotor.Trine (window)
variable {f x y f' x' y' : z.Bale} {k l q : ℝˢ}

variable {p : z.Bale} {A B j : ℝˢ}

/-- Gap for upgrading a roll: the Drinks competitor W
may use a nearby b's joule cost. -/
def Catch (f p x y : z.Bale) (u : Rod z.E) (k A : ℝˢ) :=
  ∀ w b : z.Bale, Drinks x y w → gS.Tiny (len w.face b.face) →
    ∀ t : Pick z.E, Blue t →
      A + k*(D f x + D f y)/4 + k*D p w/2
        ≤ₐ[g] b.joule u t + k*D f w/2

private theorem upgrade
    (k_ : Bid k) (l_ : Bid l) (e : Catch f p x y u k A)
    {w b : z.Bale} (d : Drinks x y w) (n : gS.Tiny (len w.face b.face))
    {t} (T : Blue t) :
    A - l*(D p x + D p y)/2 + k*D p w/2
      ≤ₐ[g] b.joule u t + window D k l f x y b/2 := by
  have dist : D f w =ₐ[g] D f b :=
    dsq_close (by rw [len_self]; trop) n (f.len_mod w)
  unfold window
  xtrop -triggers only [k_,l_,e w b d n t T,dist,
    D_tri p x y,D_tri b x y,D_nn b x,D_nn b y]

variable (k_ : Bid k) (l_ : Bid l) (e : Catch f p x y u k A)
  (X : x.Crackles v) (Y : y.Crackles v)
  (m : (k+l)*j ≤ (l*q)*k/2)

include k_ l_ e X Y m

private theorem carry
    (a : z.Pigment α) (h : Rich z β q)
    (s : Paid f u ((C).lamp v α) 0 f')
    (r : Paid x u ((C).lamp v α) β x')
    (t : Paid y u ((C).lamp v α) (-β) y') :
    ∃ w : z.Bale, w.Load v α ∧
      (k+l)*net v p j w α + l*q*(A - l*(D p x + D p y)/2)
        ≤ₐ[g] k*f'.cost + l*(x'.cost + y'.cost)/2 := by
  have N : Bid (l*q) := by trop -triggers only [l_,h.bid]
  obtain ⟨b,t₀,T,r₁,r₂⟩ := roll ⟨k_.1.le,k_.2.1⟩ l_ h (a.mark.works v) s r t
  obtain ⟨w,d,n,c⟩ := settle _ _ _ _ _ (z.comm_rawSound (a.mark.works v)) N r₂
  refine ⟨w,load a (d.crackles X Y) ?_,?_⟩
  · unfold hoist
    trop -triggers only [k_,l_,N,r₁,c,s.mod,r.mod,t.mod,
      b.joule_nn u t₀,(b.move ((C).play hiSlot ((C).lamp v α))).cost_nn,
      window_mod k_.2.1 l_.2.1 f x y b]
  · unfold net hoist
    xtrop -triggers only [k_,l_,N,m,r₁,c,upgrade k_ l_ e d n T,p.D_nn w,k+l]

/-- Stamp price bound from two rolls.

A is the joule cost captured by the first roll, up to
an explicit distance rebate; B banked floor cost captured
via second roll. -/
theorem due
    (j_ : Bid j) (floor : Bank p v j B)
    (a : z.Pigment α) (h : Rich z β q)
    {c r s : ℝˢ} (c_ : f.Stamp u v α 0 c)
    (r_ : x.Stamp u v α β r)
    (s_ : y.Stamp u v α (-β) s) :
    (k+l)*B + l*q*(A - l*(D p x + D p y)/2)
        ≤ₐ[g] k*c + l*(r + s)/2 := by
  obtain ⟨f₁,f₂,c₁,c₂,C₀⟩ := c_
  obtain ⟨x₁,x₂,r₁,r₂,R₀⟩ := r_
  obtain ⟨y₁,y₂,s₁,s₂,S₀⟩ := s_
  rw [neg_zero] at c₂
  obtain ⟨_,a₁,b₁⟩ := carry k_ l_ e X Y m a h
    (f':=f₁) (x':=x₁) (y':=y₁) c₁ r₁ s₁
  obtain ⟨_,a₂,b₂⟩ := carry k_ l_ e X Y m a.neg h.neg
    (f':=f₂) (x':=x₂) (y':=y₂) c₂ r₂ s₂
  xtrop -triggers only [k_,l_,C₀,R₀,S₀,b₁,b₂,bank j_ floor a a₁ a₂]

end Bale

end Archive
end OAI.NumberTheory.RankCircuits
