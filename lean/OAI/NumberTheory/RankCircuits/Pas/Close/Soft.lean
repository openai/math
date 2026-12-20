/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Close.Wheel

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace Pas
variable {G : Scale} {a b c r : G.R}

/-- Comparison allowing infinitesimal relative loss. -/
def Soft (a b : G.R) := ∃ u : G.R, u =ₐ[2] 1 ∧ u*a ≤ₐ[2] b

namespace Soft

lemma direct (h : a ≤ₐ[2] b) : Soft a b := ⟨1,by trop only,by rwa [one_mul]⟩

lemma trans (h : Soft a b) (k : Soft b c) : Soft a c := by
  obtain ⟨u,x,y⟩ := h
  obtain ⟨v,p,q⟩ := k
  refine ⟨v*u,?_,?_⟩
  · calc
      _ =ₐ[2] v*1 := x.mul_left (by trop only [p])
      _ =ₐ[2] 1 := by rwa [mul_one]
  rw [mul_assoc]
  exact (y.mul_left_nonneg (by trop only [p]) (by trop only [p])).trans q

lemma shrink (h : Soft a b) : Soft (3/4*a) (3/4*b) := by
  obtain ⟨u,x,y⟩ := h
  exact ⟨u,x,by rw [mul_left_comm]; exact y.mul_left_nonneg (by trop only) (by trop only)⟩

lemma firm (h : Soft a b) (small : b ≼ 1) (nn : 0 ≤ a) : a ≤ₐ[2] b := by
  obtain ⟨u,x,y⟩ := h
  rw [← one_mul a]
  exact (x.symm.mul_right (by trop)).le.trans y


lemma of_square (nn : 0 ≤ b) (h : Soft (a^2) (b^2)) : Soft a b := by
  obtain ⟨u,x,y⟩ := h
  -- avoid sqrt continuity
  let t := min u 1
  have l : t =ₐ[2] 1 := by unfold t; trop only [x]
  refine ⟨t, l, Pas.of_square nn ?_⟩
  apply AlmostLE.trans _ y
  rw [mul_pow]
  exact AlmostLE.of_le (mul_le_mul_of_nonneg_right
    (by cash only [show 0 < t by trop only [l],min_le_left u 1,min_le_right u 1])
    (sq_nonneg _))


lemma via (near : r =ₐ[2] 1) (h : a ≤ₐ[2] r*b) : Soft a b := by
  have rp : 0 < r := by trop only [near]
  have k : r⁻¹ =ₐ[2] 1 := by
    rw [AlmostEq,show r⁻¹ - 1 = (1-r)/r by field_simp]; trop only [near]
  have l := h.mul_left_nonneg (show 0 ≤ r⁻¹ by positivity) (by trop only [near])
  rw [inv_mul_cancel_left₀ rp.ne'] at l
  exact ⟨_,k,l⟩

end Soft


variable {z : Archive} {s : Slot} {p : HPrime} {e : ℕˢ}

private lemma near_band (z : Archive) (n : s.ell ≺ 1) :
    z.main.band s =ₐ[2] 1 := by
  have e : s.b / s.a - 1 = (s.b-s.a) / s.a := by rw [sub_div,div_self s.a_pos.ne']
  unfold Station.band Scale.res'
  rtrop only [n,e,s.rel_width]

namespace Hold
variable (h : Hold z s p e) (n : s.ell ≺ 1)
variable {X Y : (z.main.X s).Flag}
variable (x : Station.SheetStable pin X) (y : Station.SheetStable pin Y)
local notation "emb" => z.main.engrave s p e
include h n x y

lemma soft_bite : Soft (bite (emb X) (emb Y)) (bite X Y) := by
  apply Soft.of_square (by trop only)
  apply Soft.via (near_band z n)
  trop only [(h.vaulted.contract x y).ntail_sq]

lemma soft_nd : Soft ((emb X).nd (emb Y)) (X.nd Y) := by
  apply Soft.of_square (by trop only)
  apply Soft.via (near_band z n)
  trop only [(h.vaulted.contract x y).nd_sq (h.vaulted.contract y x)]
