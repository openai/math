/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Echo.Carrier

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup
open NSA HX Growth Square HX.Obj Square.Aperture Square.Curve
open scoped Square.CastFees HX.Sizes
set_option synthInstance.maxSize 4096


variable {z : Station} {k : Setup z}

structure Scroll (k : Setup z) (p : HPrime) (w : ℝˢ) where
  has : z.Has p
  pos : 0 < w
  small : k.f.Mod w
  regular : k.f.Mod w⁻¹
  n : ℕˢ
  fills : k.LongSpan (n * w)

namespace Scroll

variable {p : HPrime} {w : ℝˢ} (u : Scroll k p w)

section

theorem exists_scroll (p' : z.Has p) (pos : 0 < w) (small : k.f.Mod w)
    (regular : k.f.Mod w⁻¹) : Nonempty (Scroll k p w) := by
  let b := k.W.v / w
  obtain ⟨n,lo,hi⟩ : ∃ n : ℕˢ, (n : ℝˢ) ≤ b ∧ b < n+1 := by
    have bp : 0 ≤ b := by unfold b; trop
    standardize with bp
    exact ⟨_,Nat.floor_le bp,Nat.lt_floor_add_one _⟩
  unfold b at lo hi
  exact ⟨p',pos,small,regular,n, by xtrop⟩

theorem npos : 0 < u.n := by
  have : (0 : ℝˢ) < u.n := by trop only [u.fills,u.pos]
  exact_mod_cast this

theorem nmod : k.W.Mod u.n := by trop only [u.pos,u.regular,u.fills]

def v (i : ℕˢ) : ℝˢ := ((min i u.n : ℕˢ) : ℝˢ) * w

def turn (i : ℕˢ) := z.powMat p (((u.n - i) * z.step p w : ℕˢ) : ℤˢ)


@[legal] theorem legal_v : Legal u.v := by unfold v; legal
@[legal] theorem legal_turn : Legal u.turn := by unfold turn; legal

theorem v_last : u.v u.n = (u.n : ℝˢ) * w := by rw [v,min_self]

theorem span : k.LongSpan (u.v u.n) := u.v_last.symm ▸ u.fills

theorem v_first : u.v 0 = 0 := by rw [v,min_eq_left u.npos.le,hnatCast_zero,zero_mul]

theorem filament (i) : k.Filament (u.v i) := by
  rw [v]
  have : (0 : ℝˢ) ≤ ((min i u.n : ℕˢ) : ℝˢ) ∧
      ((min i u.n : ℕˢ) : ℝˢ) ≤ u.n := by
    generalize u.n = n; standardize; exact ⟨by positivity, by exact_mod_cast min_le_right _ _⟩
  exact ⟨mul_nonneg this.1 u.pos.le,(mul_le_mul_of_nonneg_right this.2 u.pos.le).trans u.fills.1.2⟩

theorem step {i} (hi : i < u.n) : z.Radix p w (u.v i) (u.v (i+1)) := by
  refine ⟨u.has,by trop only [u.pos,u.small], (u.filament i).width, ?_⟩
  have le : i+1 ≤ u.n := by generalize u.n = n at *; standardize with hi; exact hi
  rw [v,v,min_eq_left hi.le,min_eq_left le,hnatCast_add,hnatCast_one]
  ring

private theorem fare_mul (z : Station) (p : HPrime) (i e : ℕˢ) :
    z.fare p ((i * e : ℕˢ) : ℤˢ) = (i : ℝˢ) * z.fare p e := by
  standardize
  push_cast
  ring


private theorem fare (i : ℕˢ) :
    z.fare p (((u.n - i) * z.step p w : ℕˢ) : ℤˢ) =ₐ[z.sharp.v] u.v u.n - u.v i := by
  have e : ((u.n-i : ℕˢ) : ℝˢ) = u.n - ((min i u.n : ℕˢ) : ℝˢ) := by
    rw [eq_sub_iff_add_eq,←hnatCast_add,hnatCast_inj]
    generalize u.n = n; standardize; omega
  have m : z.sharp.Mod ((u.n-i : ℕˢ) : ℝˢ) := by xtrop +cash only [u.nmod]
  rw [fare_mul,v_last,v,←sub_mul,←e]
  xtrop -triggers only [m,z.step_sharp u.has u.pos.le]

theorem pass (i) : z.Pass (u.v i) (u.v u.n) (u.turn i) :=
  ⟨(u.filament i).width, u.span.1.width,z.ok_powMat .., by
    unfold turn
    trop only [u.fare i]⟩

theorem price (i) : k.W.Mod (z.price (u.turn i)) := by
  unfold turn
  trop only [u.fare i,u.span,u.filament i]

theorem turn_step {i} (hi : i < u.n) : u.turn (i+1) * z.shiftCode p w = u.turn i := by
  rw [turn,Station.shiftCode,←z.powMat_add,turn,←hnatCast_add]
  have s : u.n - (i+1) + 1 = u.n - i := by
    generalize u.n = n at *; standardize with hi; omega
  rw [←s,add_mul,one_mul]

theorem turn_last : u.turn u.n = 1 := by
  have e : u.n - u.n = 0 := by generalize u.n = n; standardize; omega
  rw [turn,e,zero_mul,hnatCast_zero,z.powMat_zero]

end


def embed (i : ℕˢ) := z.vx (u.v i) (u.v u.n) (u.turn i)

theorem embed_inj (i) : (u.embed i).Injective := by
  rw [embed,turn,z.powMat_ofNat]
  apply z.vx_nat_inj (u.filament i).width u.span.1.width
  · generalize ((_ - _) * _ : ℕˢ) = e
    standardize; exact pow_pos p.prop.pos _
  · rw [z.logSize_power]
    xtrop only [u.fare i]

def draw (i) : CutMap k.space (z.V (u.v i)) :=
  (u.embed_inj i).cutMap.comp u.span.1.cutMap

@[legal] theorem legal_embed : Legal u.embed := by unfold embed; legal

@[legal] theorem legal_draw : Legal u.draw := by unfold draw; legal

theorem draw_apply (i U) :
    u.draw i U = (u.embed i).preimage (k.source (u.v u.n) U) := rfl

theorem tail {i} (hi : i < u.n) (U) :
    (u.step hi).tailGrade (u.draw (i+1) U) = u.draw i U := by
  rw [(u.step hi).tailGrade_apply,u.draw_apply,u.draw_apply,←Hom.preimage_comp]
  unfold embed Station.Radix.rear
  rw [←z.vx_mul (u.pass (i+1)) (u.step hi).tailPass, u.turn_step hi]

theorem tail_map {i} (hi : i < u.n) (Z) :
    (u.step hi).tailGrade.map ((u.draw (i+1)).map Z) = (u.draw i).map Z := by
  ext1; exact u.tail hi _

theorem last (Z) : (u.draw u.n).map Z = u.span.1.cutMap.map Z := by
  ext1 t
  rw [CutMap.cut_map,u.draw_apply,embed,u.turn_last,z.vx_one u.span.1.width,u.span.1.cut]
  ext; simp


end Scroll
end OAI.NumberTheory.RankCircuits.SQ.Setup

namespace OAI.NumberTheory.RankCircuits.HX

section
open NSA Growth
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y : C.Obj} {s : Obs G} {U V : X.Sub}

theorem LeAt.im (h : U ⊆[s] V) (f : X ⟶ₕ Y) : f.image U ⊆[s] f.image V :=
  Hom.image_leAt.mpr (h.trans (Hom.image_leAt.mp (LeAt.refl _)))

theorem LeAt.pre (h : U ⊆[s] V) (f : Y ⟶ₕ X) : f.preimage U ⊆[s] f.preimage V :=
  Hom.image_leAt.mp ((Hom.image_leAt.mpr (LeAt.refl _)).trans h)

theorem EqAt.im (h : U ≡[s] V) (f : X ⟶ₕ Y) : f.image U ≡[s] f.image V :=
  ⟨h.1.im f,h.2.im f⟩

theorem EqAt.pre (h : U ≡[s] V) (f : Y ⟶ₕ X) : f.preimage U ≡[s] f.preimage V :=
  ⟨h.1.pre f,h.2.pre f⟩

end
end OAI.NumberTheory.RankCircuits.HX
