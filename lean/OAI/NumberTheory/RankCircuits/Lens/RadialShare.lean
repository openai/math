/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.SlotShare
public import OAI.NumberTheory.RankCircuits.Lens.HWarm
public import OAI.NumberTheory.RankCircuits.Lens.RadialPrimitive

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

variable {g d G : Scale} {κC : HX.Sig G} {C : HX G κC}

namespace RadialView
variable {X : C.Obj}

def hard (P : RadialView X) (s : Slot) (U : X.Sub) : X.Sub :=
  U ⊓ (P.slice s.a s.b).range

def spread (P : RadialView X) (s : Slot) (U : X.Sub) : X.Sub :=
  (P.slice s.a s.b).image U

def lenShare (P : RadialView X) (s : Slot) (U : X.Sub) : ℝˢ :=
  ((P.lenUp U s.b).val - (P.lenUp U s.a).val) / s.mu

def hlShare (P : RadialView X) (s S : Slot) (U : X.Sub) : ℝˢ :=
  ((P.hlUp S U s.b).val - (P.hlUp S U s.a).val) / s.nu

/-- Price bracket with the hard/spread endpoints. -/
abbrev Bracket (P : RadialView X) (s : Slot) (U : X.Sub) (g : Scale) :=
  s.ShareBracket g (P.hard s U).dim.val (P.spread s U).dim.val

@[legal] theorem legal_hard : Legal (@hard G _ C) := by unfold hard; legal
@[legal] theorem legal_spread : Legal (@spread G _ C) := by unfold spread; legal

variable {P : RadialView X} {s S : Slot} {U : X.Sub} {k : G.R}

namespace On

theorem len_bracket (p : P.On S.a S.b) (s : Slot) (U : X.Sub) (g : Scale) :
    P.Bracket s U g 0 (s.nu * P.lenShare s U) := by
  have e := p.len_increment U s.lt.le
  rw [lenShare,← Scale.R.val_sub,e]
  exact Slot.ShareBracket.from_rank
    (Obj.Sub.dim_nonneg _) (Obj.Sub.dim_mono (p.le_gain U s.lt.le))
    (Obj.Sub.dim_mono (P.gain_le ..))

theorem hl_endpoints (p : P.On S.a S.b) (w : S.Warm d G) (r : s.RadSub S)
    (u : U ≤ (P.slice s.a s.b).range) (m : d.Mod U.dim.val) :
    U.dim.val ≤ₐ[d.v] s.b * (P.hl' S U).val ∧
    s.a * (P.hl S U).val ≤ₐ[d.v] U.dim.val := by
  obtain ⟨l,h⟩ := p.hl_slice_at w r.cell u m
  have w' := r.mod w.1
  have l := l.mul_left_nonneg s.b_pos.le (by trop [s.b_le])
  have h := h.mul_left_nonneg s.a_pos.le (by trop)
  rw [← mul_assoc,mul_inv_cancel₀ s.b_pos.ne',one_mul] at l
  conv_rhs at h => rw [← mul_assoc,mul_inv_cancel₀ s.a_pos.ne',one_mul]
  exact ⟨l,h⟩


end On

/-- Local radial stability on the one slice used by the lens. -/
def Locked (P : RadialView X) (g : Scale) (s : Slot) (U : X.Sub) :=
  P.spread s U ⊆ₐ[g] U

theorem Split.locked (h : P.Split g U) (s : Slot) : P.Locked g s U :=
  h.slice_le _ _

theorem On.locked_full (p : P.On S.a S.b) (g : Scale) (U : X.Sub) : P.Locked g S U := by
  rw [Locked,spread,p.slice_all]
  intro x h
  obtain ⟨y,yu,rfl⟩ := Hom.mem_image.mp h
  simpa

theorem Locked.close (h : P.Locked g s U) (p : P.On S.a S.b) :
    (P.hard s U).dim.val =ₐ[g.v] (P.spread s U).dim.val := by
  rw [Locked,spread] at h
  have e := h.tiny
  rw [Obj.Sub.leak,inf_comm _ U,(p.slice_proj s.lt.le).inf_image] at e
  rw [hard,spread]
  rtrop

namespace Sized

theorem tight (p : P.Sized S k) (m : S.Mod G) (r : s.RadSub S)
    (ell : g.Mod s.ell⁻¹) (th : g.Mod s.t⁻¹)
    (h : P.Locked g s U) :
    s.TightShare g (P.hard s U).dim.val (P.spread s U).dim.val where
  ell := ell
  mu := by trop
  close := h.close p.toOn
  size := by
    rw [← r.muOn]
    exact p.dim_density m r.cell (Hom.image_le_range ..)


theorem hl_bracket (p : P.Sized S k) (w : S.Warm d G) (gd : g ≤ d)
    (r : s.RadSub S) (U : X.Sub) :
    P.Bracket s U g 0 (s.nu * P.hlShare s S U) := by
  obtain ⟨l,u⟩ := p.hl_endpoints w r (P.gain_range U s.a s.b) (p.dim_mod w.1 _)
  have l : (P.gain U s.a s.b).dim.val ≤ₐ[d.v] s.b * (P.hl S (P.gain U s.a s.b)).val :=
     l.trans (AlmostLE.of_le (mul_le_mul_of_nonneg_left (p.hl'_le _) s.b_pos.le))
  have a : (P.hard s U).dim ≤ _ := Obj.Sub.dim_mono (p.le_gain U s.lt.le)
  have b : _ ≤ (P.spread s U).dim := Obj.Sub.dim_mono (P.gain_le U s.a s.b)
  rw [hlShare,mul_div_cancel₀ _ s.nu_pos.ne',← Scale.R.val_sub,p.hl_increment U s.lt.le,
      Bracket,Slot.ShareBracket,sub_zero,add_zero,one_mul,one_mul]
  rtrop only [l,u,a,b,gd]

end Sized
end RadialView
end OAI.NumberTheory.RankCircuits.Square
