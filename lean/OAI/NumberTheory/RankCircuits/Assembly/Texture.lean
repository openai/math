/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Laminate

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Pas Collision

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
    {V : C.Obj} {V' : HPrime → H.Obj}

set_option synthInstance.maxSize 4096

namespace Laminate

variable {S : NSA.Obj.{0}} [HIdx S] [Testable S]

/-- Packed value data for slot quadratic penalty.
`q` is reciprocal cost unit. `y` is scalar target. -/
structure Folio (a : w.Bundle V V') (g : Scale)
    (q : G.R) (s : Grain G) (X : (S ⟶ᵢ S) → V.Flag) (y : S → G.R) where
  board : Board S V
  venue : Venue g board
  book : Book g board X
  free : ∀ P, zHt P = 0 → a.Budget g a (board.seat P) 0
  le : g ≤ t.h
  q_ok : 0 ≤ q ∧ q ≼ₐ[G.res g.v] 1
  mesh : g.Mod s.lo ∧ g.Mod s.hi
  reg : Legal y

variable [C.Compact]

variable (a : w.Bundle V V') (q : G.R) (s : Grain G)

def proxValue (p : G.R) (X : V.Flag) :=
  value a q (p / V.volumeUnit) s X

omit [C.Compact] in
lemma price_eq (p : G.R) (X F : V.Flag) :
    price a q (p / V.volumeUnit) X F = -(a.dg F) * q + p * F.nd X ^ 2 := by
  rw [Flag.nd_comm, Flag.nd_sq, price]; ring

lemma proxValue_le (n : 0 ≤ q) (p : G.R) (X) {F} (h : F.On s) :
    proxValue a q s p X ≤ -(a.dg F) * q + p * F.nd X ^ 2 := by
  rw [← price_eq]; exact value_le _ _ _ _ n _ h

lemma realize (p : G.R) (X) :
    ∃ F : V.Flag, F.On s ∧
      proxValue a q s p X = -(a.dg F) * q + p * F.nd X ^ 2 :=
  ⟨_,(choice _ _ _ _ _).property,price_eq ..⟩

variable [w.Graded] [Nonempty S] {a q s}
variable {X : (S ⟶ᵢ S) → V.Flag} {y : S → G.R}
local notation "π" => G.res g.v
local notation "ave" => rexpect (HDist.unif S)
local notation "x" => X (iid S)

namespace Folio
variable (f : Folio a g q s X y)
include f

omit [w.Graded] [Nonempty S] [Testable S] in
lemma regPV (p) : Legal (fun i => proxValue a q s p (X (iconst S i))) := by
  have lx : Legal X := f.book.reg
  unfold proxValue
  apply legal_value a q _ s f.q_ok.1 (fun i => X (iconst S i))
  legal

lemma bill {p : G.R} (hp : 0 ≤ p ∧ p ≼ₐ[π] 1) :
    proxValue a q s p x - ave y =ₐ[π]
      ave (fun i => proxValue a q s p (X (iconst S i)) - y i) := by
  have v := f.venue
  have r : Ready t g q (p / V.volumeUnit) s :=
    ⟨f.le,f.q_ok,⟨div_nonneg hp.1 V.volumeUnit_pos.le, by
      rw [v.unit_eq]
      rtrop only [v.lower, v.small, hp]⟩,f.mesh⟩
  rw [rexpect, rexpect, reval_sub (G:=G) _ (f.regPV _) f.reg]
  have e := value_pack a r f.book v f.free (iid S)
  simp only [iid_apply] at e
  unfold proxValue
  unfold rexpect at e
  trop only [e]

omit [w.Graded] [Nonempty S] [Testable S] in
lemma regSub (p) : Legal (fun i => proxValue a q s p (X (iconst S i)) - y i) := by
  have sub (u v : S → G.R) (hu : Legal u) (hv : Legal v) :
      Legal (fun i => u i - v i) := by legal
  exact sub _ _ (f.regPV p) f.reg

lemma recover {e : G.R} (he : 0 < e ∧ e ≺ 1 ∧ 1 ≼ₐ[π] e)
    (small : ave y ≼ 1)
    (floor : ∀ F : V.Flag, F.On s → -1 ≤ -(a.dg F) * q)
    (lane : ∀ i, ∃ F : V.Flag, F.On s ∧
      -(a.dg F) * q ≤ y i + e ^ 10 ∧ F.nd (X (iconst S i)) ≤ e ^ 10) :
    ∃ F : V.Flag, F.On s ∧
      -(a.dg F) * q ≤ ave y + e ^ 3 ∧ F.nd x ≤ e ^ 3 := by
  let p := (e ^ 8)⁻¹
  have hp : 0 ≤ p ∧ p ≼ₐ[π] 1 := by unfold p; trop only [he]
  obtain ⟨F,hF,eq⟩ := realize a q s p x
  refine ⟨F,hF,?_⟩
  have b : proxValue a q s p x - ave y ≤ₐ[π] e ^ 10 + p * (e ^ 10)^2 := by
    refine (f.bill hp).le.trans (AlmostLE.of_le ?_)
    rw [← rexpect_const (HDist.unif S) (e ^ 10 + p * (e ^ 10)^2)]
    unfold rexpect; apply reval_mono
    · exact f.regSub p
    · legal
    intro i
    obtain ⟨Z,hZ,c,d⟩ := lane i
    have d' := pow_le_pow_left₀ (Z.nd_nonneg _) d 2
    have t := proxValue_le a q s f.q_ok.1 p (X (iconst S i)) hZ
    have := hp.1
    linear_combination c + t + p*d'
  rw [eq] at b
  unfold p at b
  trop only [b, he, small, F.nd_nonneg x, floor F hF]

lemma lower {e c : G.R} (he : 0 < e ∧ e ≺ 1 ∧ 1 ≼ₐ[π] e)
    (hc : 0 ≤ c ∧ c ≼ 1)
    (lane : ∀ i (Z : V.Flag), Z.On s →
      y i ≤ -(a.dg Z) * q + c * Z.nd (X (iconst S i)) + e ^ 10)
    {F : V.Flag} (hF : F.On s) :
    ave y ≤ -(a.dg F) * q + c * F.nd x + e ^ 4 := by
  let d := F.nd x + e ^ 6
  let p := c / (2*d)
  have dn := F.nd_nonneg x
  have hd : 0 < d ∧ 1 ≼ₐ[π] d := by unfold d; trop only [dn,he]
  have hp : 0 ≤ p ∧ p ≼ₐ[π] 1 := by unfold p; trop only [hd,hc]
  have pe : p * (2*d) = c := div_mul_cancel₀ _ (by trop only [hd])
  have b : -(p * d^2 + e ^ 10) ≤ₐ[π] proxValue a q s p x - ave y := by
    refine AlmostLE.trans (AlmostLE.of_le ?_) (f.bill hp).symm.le
    rw [← rexpect_const (HDist.unif S) (-(p*d^2+e^10))]
    unfold rexpect; apply reval_mono
    · legal
    · exact f.regSub p
    intro i
    obtain ⟨Z,hZ,eq⟩ := realize a q s p (X (iconst S i))
    have := hp.1
    rw [eq]
    set t := Z.nd (X (iconst S i))
    linear_combination lane i Z hZ - t*pe + p*sq_nonneg (d-t)
  have t := proxValue_le a q s f.q_ok.1 p x hF
  have nd : F.nd x ≤ d := by unfold d; trop only [he]
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dn nd 2) hp.1
  have eq : p*d^2 + p*d^2 = c * F.nd x + c * e^6 := by
    rw [←mul_add c]
    change _ = c * d
    linear_combination d*pe
  trop only [he,hc,b,t,u,eq]
