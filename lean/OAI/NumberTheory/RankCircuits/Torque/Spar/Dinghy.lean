/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Spar.Tack
public import OAI.NumberTheory.RankCircuits.Torque.Ink.Line

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


lemma veer {G} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {u v : V.Aut} (h : Commute u v) (X : V.Flag) :
    u • v • X = v • u • X := by rw [← mul_smul,h.eq,mul_smul]

lemma act_nd₁ {G} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} (u : V.Aut) (X Y : V.Flag) :
    Flag.nd₁ (u • X) (u • Y) = Flag.nd₁ X Y :=
  u.nd₁_move X Y


variable [PlaceAPI] {z : Archive}
  {s : Slot} {F : Cab z} {q : HParam} {k l : Steps z} {x y w : Paint z.Spect}

variable {δ θ : ℝˢ}

omit [PlaceAPI] in
lemma neat_vertical (h : s.Good gS) {u : (z.main.X s).Aut}
    (n : Neat u) : Vertical z s u := by
  rintro f (rfl|⟨p,i,m,_,rfl⟩)
  · simp
  · have d : z.main.Cheap (z.main.powMat p i) := by trop
    exact n (link_scalar (live h) d)

lemma tack_still (F : Cab z) (r : Ready s) (n : NS q) (k x) :
    Still z s (tack F s q k x) :=
  ((lamp_floats F r n).toStill.move (neat_vertical r.good (Neat.swing ..))).move
    (neat_vertical r.good (Neat.mast ..))

omit [PlaceAPI] in
lemma peak_exists {S : NSA.Obj.{0}} [f : HFinite S] (i : S) (s : Slot) (k : Shift S) :
    ∃ j : S, ∀ i, |phase s.a (k i)| ≤ |phase s.a (k j)| := by
  revert i
  standardize with f
  intro i
  have : Nonempty S := ⟨i⟩
  exact Finite.exists_max _


@[trop_unfold] def flaw (z : Archive) (q : HParam) :=
  std (coarseK z.E) * (q.dome z.E).swap.charge

lemma girder_cross (n : NS q) (a : Rig F s k) (b : Rig F s l) (c : Breeze F s x)
    (d : Kindling δ) :
    (F.torch.girder s δ (l-k) • tack F s q k x).nd₁ (tack F s q l x) ≤ₐ[2]
      z.main.G.res (flaw z q * δ) := by
  let y := F.lamp s q
  let M := F.torch.mast s
  let U := F.torch.girder s δ (l-k)
  have r := b.sub a
  have h := live (z:=z) c.good
  have u : Commute (puff F s x) U :=
    (F.torch.tuned_girder h d).move_fire (F.torch.girder_gun h d).symm
      c.ready r.load r.free
  have v : Commute U (M k) :=
    F.torch.girder_mast h d r.load a.load
  rw [tack,tack,veer (c.mast a).symm,veer (c.mast b).symm,veer u.symm,act_nd₁,veer v]
  have lft := F.lamp_slip c.good n a.load r.load
  rw [add_sub_cancel,mul_smul] at lft
  have tr := (M k • U • y).nd₁_triangle (M k • M (l-k) • y) (M l • y)
  rw [act_nd₁,Flag.nd₁_comm (U • y)] at tr
  unfold flaw
  xtrop +zetaDelta only [lft,(M k • M (l-k) • y).nd₁_le_nd (M l • y),tr,
    F.girder_nd₁ c.good d n r.load]



@[trop_unfold] def fee (z : Archive) (θ δ : ℝˢ) : ℝˢ :=
  std (coarseK z.E) * θ^2 / δ

lemma Rig.freight (a : Rig F s k) (d : Kindling δ)
    (p : ∀ i, |phase s.a (k i)| ≤ θ) (m : θ ≼ 1) :
    z.main.Freight s (F.torch.girder s δ k).hom (fee z θ δ * s.mu) :=
  F.torch.girder_freight d (by xtrop only [a.good]) (by xtrop only [m]) p

lemma Rig.budget (a : Rig F s k) (d : Kindling δ)
    (p : ∀ i, |phase s.a (k i)| ≤ θ) (m : θ ≼ 1) :
    (z.torque.body s 0).Budget z.main.u (z.torque.body s 0)
      (F.torch.girder s δ k).hom (fee z θ δ * s.mu) :=
  (a.freight d p m).sq z.torque z.main.u.mod_zero z.torque.ready_coat

lemma Rig.cheap (a : Rig F s k) (d : Kindling δ) (c : 1 ≺ δ * hsqrt packetLog) :
    (z.fixture.bank s).pole (z.fixture.bank s) (F.torch.girder s δ k).hom ≺ flood z s := by
  obtain ⟨j,p⟩ := peak_exists (Classical.ofNonempty) s k
  have m : |phase s.a (k j)| ≼ 1 := by xtrop only [a.small j]
  have u : (z.fixture.bank s).Budget z.main.u (z.fixture.bank s)
      (F.torch.girder s δ k).hom (fee z |phase s.a (k j)| δ * s.mu) :=
    (a.freight d p m).raw z.main.u.mod_zero z.fixture.worn_base
  have n := (z.fixture.bank s).pole_nonneg (z.fixture.bank s) (F.torch.girder s δ k).hom
  xrtrop only [a.good,d,c,m,u,n]


omit [PlaceAPI] in
lemma flaw_limited (n : NS q) : flaw z q ≼ 1 := by
  xtrop only [charge_rate (HParam.ns_dome z.E n).pan_swap]

lemma Floats.retack (h : Floats z s (tack F s q k x)) (r : Ready s) (n : NS q)
    (a : Rig F s k) (b : Rig F s l) (c : Breeze F s x) :
    Floats z s (tack F s q l x) := by
  let δ := (hsqrt (hsqrt packetLog))⁻¹
  have d : Kindling δ := by unfold δ; trop
  have big : 1 ≺ δ * hsqrt packetLog := by unfold δ; trop
  apply Floats.of_approx (tack_still F r n l x)
  intro e p m
  have f := h.move (neat_vertical r.good (Neat.cold ..)) ((b.sub a).cheap d big)
  refine ⟨F.torch.girder s δ (l-k) • tack F s q k x,f,?_⟩
  rw [Flag.nd₁_comm]
  have h : flaw z q * δ ≺ 1 := by
    have g : δ ≺ 1 := by unfold δ; trop
    xtrop only [flaw_limited (z:=z) n,g]
  xrtrop only [h,girder_cross n a b c d,p,m]

lemma floats_zero (r : Ready s) (n : NS q) (a : Rig F s k) :
    Floats z s (tack F s q k 0) := by
  apply Floats.retack _ r n (.zero F r.good) a (.zero F r.good)
  rw [tack_nil F r.good,puff_zero F r.good,one_smul]
  exact lamp_floats F r n
