module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Clip
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotFilm
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Switching pane crops

If the width fits both slots jointly, orbital masks act consistently
on common portions of the apertures. This file also gives slot beam
locality: on a visor within a pane, the slot beam only depends on
slot restriction to an appropriate prefix.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K}
variable {w a b : ℝ} {p : Nat.Primes} {F G : Profile K.G} {L : k.Mask p}
variable {C : R.Bundle} {x : k.Acut C w p a b}

theorem fitsPair (h : F.mass + G.mass ≤ w) : (F ⊔ G).mass ≤ w :=
  (mass_le (G := F + G) (.of_forall fun z =>
    max_le (le_add_of_nonneg_right (G.nonneg z))
      (le_add_of_nonneg_left (F.nonneg z)))).trans ((Profile.mass_add ..).le.trans h)

namespace Hall

variable (H : k.Hall p w F)
include H

theorem switchMono (hg : G.toFun ≤ᵐ[K.κ] F) (hl : k.Orbital p L)
    (hx : x ≤ k.aper C w p a b G) :
    x ⊓ k.pane C w p a b F L = x ⊓ k.pane C w p a b G L := by
  rw [← H.pane_restrict _ _ _ hl hg, ← inf_assoc, inf_eq_left.mpr hx]

theorem zoneMono (hg : G.toFun ≤ᵐ[K.κ] F)
    (hx : x ≤ k.aper C w p a b G) :
    k.Zoned C w p a b F x ↔ k.Zoned C w p a b G x := by
  constructor
  · intro z
    refine ⟨hx, fun L h => ?_⟩
    rw [← H.switchMono hg h hx, ← H.switchMono hg h.compl hx]
    exact z.2 L h
  · intro z
    refine ⟨hx.trans (H.aper_mono _ _ _ hg), fun L h => ?_⟩
    rw [H.switchMono hg h hx, H.switchMono hg h.compl hx]
    exact z.2 L h

theorem switch (hb : (F ⊔ G).mass ≤ w) (hl : k.Orbital p L)
    (hf : x ≤ k.aper C w p a b F) (hg : x ≤ k.aper C w p a b G) :
    x ⊓ k.pane C w p a b F L = x ⊓ k.pane C w p a b G L :=
  let J := H.openAt hb
  (J.switchMono (.of_forall fun _ => le_sup_left) hl hf).symm.trans
    (J.switchMono (.of_forall fun _ => le_sup_right) hl hg)

variable [Arith.EvalRank]

theorem clip_sp_prefix {y : k.Ecut C w} (hx : k.Split C F w y)
    (hL : k.Orbital p L)
    (le : ∀ e, ∀ᵐ z ∂K.κ, z ∈ L e → F z ≤ G z) :
    k.sp C w p a b y ⊓ k.pane C w p a b F L ≤
      k.sp C w p a b (k.slot C w G ⊓ y) := by
  refine (k.P.place p).le_of_ele fun e => (H.clip_sp hx hL e).1.trans
    (e.ele_of_le (H.stop.sp_mono _ _ _ _ (le_inf
      (inf_le_right.trans (H.slot_mono C H.nonneg ?_)) inf_le_left)))
  filter_upwards [le e] with z h
  by_cases hz : z ∈ L e
  · simp [hz, h hz]
  · simp [hz]

theorem pane_le_prefix (hL : k.Orbital p L)
    (le : ∀ e, ∀ᵐ z ∂K.κ, z ∈ L e → F z ≤ G z) :
    k.pane C w p a b F L ≤ k.aper C w p a b G :=
  (le_inf (H.pane_le C a b hL) le_rfl).trans
    ((H.clip_sp_prefix (H.split_slot H.nonneg F) hL le).trans
      (H.stop.sp_mono _ _ _ _ inf_le_left))

end Hall

namespace SetUp

variable {M : MountOp S R} (T : k.SetUp M w p a b)
variable {Srf : Surface K S} {s : Side} {D : SideDeck k M Srf s} {A : Alphabet}
variable {X Y : Shape K}
variable (hs : Srf.SlotLaw) (hd : D.Good)
variable (H : k.Hall p w (s.form X.thick)) (hw : (s.form X.thick).mass < w)

include H hw hd in
theorem zoned_sp_read (x : (Srf.slot X).Cut A) :
    k.Zoned (M.r.tile A) w p a b (s.form X.thick)
      (k.sp (M.r.tile A) w p a b (D.read x w)) :=
  H.zone _ _ _ ((hd.normal x).read.split hw)

variable [Arith.EvalRank] (hL : k.Orbital p L)
variable (le : ∀ e, ∀ᵐ z ∂K.κ, z ∈ L e → s.form X.thick z ≤ s.form Y.thick z)

include hs hd H hw hL le in
theorem sp_read_prefix (h : Y.Starts X) (x : (Srf.slot X).Cut A)
    {z : k.Acut (M.r.tile A) w p a b}
    (hz : z ≤ k.pane (M.r.tile A) w p a b (s.form X.thick) L) :
    z ⊓ k.sp (M.r.tile A) w p a b (D.read x w) =
      z ⊓ k.sp (M.r.tile A) w p a b (D.read ((Srf.crop h).cut x) w) := by
  rw [hd.read_crop hs h hw]
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf inf_le_right (inf_le_left.trans hz)).trans
      (H.clip_sp_prefix ((hd.normal x).read.split hw) hL le))
  · exact inf_le_inf le_rfl (H.stop.sp_mono _ _ _ _ inf_le_right)

include H hL le in
theorem input_local {V : Visor T.win} (hV : V ≤ T.aperVisor (s.form X.thick))
    (hv : T.frame V A ≤ k.pane (M.r.tile A) w p a b (s.form X.thick) L)
    (h : Y.Starts X)
    {x y : (Srf.slot X).Cut A} (hxy : (Srf.crop h).cut x = (Srf.crop h).cut y) :
    (T.input hs hd hw hV).cut x = (T.input hs hd hw hV).cut y := by
  apply T.glass_injective
  rw [glass_input, glass_input, sp_read_prefix hs hd H hw hL le h x hv,
    sp_read_prefix hs hd H hw hL le h y hv, hxy]

end SetUp
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
