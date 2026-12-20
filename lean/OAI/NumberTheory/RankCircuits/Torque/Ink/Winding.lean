/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.XTrop.Residue
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Engrave

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace Square.Station

variable {z : Station} {s : Slot} {g : Scale} {p : HPrime} {i j : ℕˢ}

local notation "γ" => z.G.res g.v
local notation "tar(" i ")" => z.G.res (z.fare p (i : ℕˢ))
local notation "v(" i ")" => z.ver s (z.powMat p (i : ℕˢ))
local notation "en(" i ")" => z.engrave s p i
attribute [local trop_trigger hintCast] hintCast_hnatCast


/-- Price slope for coarse etching at a live slot. -/
@[trop_unfold] def burr (z : Station) (s : Slot) (p : HPrime) (i : ℕˢ) : z.G.R :=
  (z.G.res (z.fare p i) + z.G.res (s.t * p.log)) *
  z.G.res s.a⁻¹

/-- Flag version of forward fee. `X` winds forward `i` powers, is then
engraved at depth `j`, then we trace. -/
def wind (z : Station) (s : Slot) (p : HPrime) (i j : ℕˢ) (X : (z.X s).Flag) :=
  X.lift (fun U => (z.etch s p j ((z.ver s (z.powMat p i)).image U)).dim)

@[legal] lemma legal_wind : Legal z.wind := by unfold wind; legal



namespace Room

variable (X Y Y' : (z.X s).Flag)

lemma burr_mod (h : z.Room g s p i) : z.burr s p i ≼ₐ[γ] 1 := by rtrop

lemma burr_over (h : z.Room g s p i) :
    (en(i) X).over (en(i) Y) ≤ z.burr s p i * X.over Y := by
  layer t
  rw [z.cut_engrave s i h.hp,z.cut_engrave s i h.hp]
  have r : s.hrate z.G = z.G.res s.a⁻¹ := by
    unfold Slot.hrate; rw [min_eq_left (by trop)]
  have n : ¬ Mode.canon.IsRatio := by standardize; decide
  simpa only [burr,r, Mode.flag,ite_eq_right n,mul_one] using h.leak_coarse (X.cut t) (Y.cut t)

def twirl (h : z.Room g s p i) : (z.X s).Aut :=
  ⟨v(i), h.model.bijective (by trop)⟩

lemma wind_eq (h : z.Room g s p i) :
    z.wind s p i j X = (en(j) (h.twirl.move X)).tr := by
  rw [z.engrave_eq s j h.hp]
  unfold wind
  layer t
  conv_rhs => rw [←(z.etching s j h.hp).map_zero,←h.twirl.move_zero]
  rfl

lemma wind_gap (h : z.Room g s p i) (k : z.Room g s p j) :
    z.wind s p i j X - z.wind s p i j Y ≤ z.burr s p j * X.over Y := by
  rw [h.wind_eq,h.wind_eq]
  refine Flag.tr_sub_le_over .. |>.trans ((k.burr_over ..).trans ?_)
  rw [h.twirl.over_move]


lemma wind_step (h : z.Room g s p i) (k : z.Room g s p j) :
    z.wind s p (i+j) (i+j) X = z.wind s p (i+j) i X + z.wind s p j j X := by
  have e : v(i+j) = v(i).comp (v(j)) := by
    rw [show ((i+j : ℕˢ) : ℤˢ) = (i : ℤˢ) + j from by push_cast; rfl,
      z.powMat_add,z.ver_mul h.live (by trop) (by trop)]
  have c := h.model.cocycle (i := i) (j := j) (by trop) (by trop)
  unfold wind
  layer t
  simp only [dim_etch_eq,e,Hom.image_comp]
  rw [c,c]; ring

lemma wind_zero (h : z.Room g s p 0) :
    z.wind s p 0 0 X = 0 := by
  have e := h.wind_step X h
  rw [add_zero] at e
  cash


lemma wind_progress (h : z.Room g s p i) (k : z.Room g s p j)
    (x : (X.leak (v(j)) X) ≺ₐ[γ] 1)
    (y : (Y.leak (v(j)) Y') ≺ₐ[γ] 1) :
    (en(i) X).tr - (en(i) Y').tr ≤ₐ[γ] z.wind s p j i X - z.wind s p j i Y := by
  rw [k.wind_eq X, k.wind_eq Y]
  have mf := h.burr_mod
  have a (A B : (z.X s).Flag) (l : A.over B ≺ₐ[γ] 1) :
      (en(i) A).tr ≤ₐ[γ] (en(i) B).tr := by
    trop only [l,mf,h.burr_over A B,(en(i) A).tr_sub_le_over (en(i) B)]
  suffices (en(i) X).tr ≤ₐ[γ] (en(i) (k.twirl.move X)).tr ∧
      (en(i) (k.twirl.move Y)).tr ≤ₐ[γ] (en(i) Y').tr by trop -triggers only [this]
  constructor
  · refine a _ _ ?_
    change X.leak k.twirl.hom X ≺ₐ[γ] 1 at x
    rw [k.twirl.leak_eq_over,Flag.over_eq,sup_comm] at x
    rwa [Flag.over_eq,k.twirl.tr_move]
  · apply a
    rw [←k.twirl.leak_eq_over]
    exact y


/-- Amplification: if Y winds into Y' for some time and X into X, charge
the *coarse* slope at the amplified depth, to bound the target step. -/
lemma windup {n : ℕˢ}
    (h : z.Room g s p i) (pos : 0 < n) (m : g.Mod n)
    (e : z.Room g s p (n*i))
    (x : ∀ j : ℕˢ, j ≤ n*i → (X.leak (v(j)) X) ≺ₐ[γ] 1)
    (y : ∀ j : ℕˢ, j ≤ n*i → (Y.leak (v(j)) Y') ≺ₐ[γ] 1) :
    z.G.res n * ((en(i) X).tr - (en(i) Y').tr)
      ≤ₐ[γ] z.burr s p (n*i) * X.over Y := by
  have l : Legal (fun d : ℕˢ =>
      z.wind s p (d*i) (d*i) X - z.wind s p (d*i) (d*i) Y) := by legal
  obtain ⟨d,sm,le⟩ := l.nat_step pos (by trop)
  have zero := e.mono (i := 0) (by standardize; exact Nat.zero_le _)
  have s : d*i ≤ n*i := by standardize with sm; gcongr
  have t : i+d*i ≤ n*i := by
    standardize with sm
    rw [←one_add_mul]
    gcongr; omega

  rw [zero_mul, zero.wind_zero, zero.wind_zero, sub_self, sub_zero,
      show (d+1)*i = i+d*i by standardize; ring,
      h.wind_step X (e.mono s), h.wind_step Y (e.mono s)] at le
  have nm : 0 ≤ z.G.res n ∧ z.G.res n ≼ₐ[γ] 1 := by
    xrtrop +cash only [m,h]
  xtrop -triggers only [le,e.wind_gap X Y e,
    h.wind_progress X Y Y' (e.mono t) (x _ t) (y _ t), nm]
