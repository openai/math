/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Biscuit.Whorl

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Ink


section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {S : NSA.Obj.{0}}

lemma layers (X : V.Flag) {a b c : ℝˢ} {ma mb mc}
    (p : 0 < b) (q : 0 ≤ a) (h : b*a = c) :
    (X.scale a ma).scale b mb = X.scale c mc := by
  subst c
  rcases q.eq_or_lt with e|q'
  · subst a; simp
  ext1 t
  rw [Flag.cut_scale p,Flag.cut_scale q',Flag.cut_scale (mul_pos p q'),show t / b / a = t / (b*a) by ring]

lemma stretch [HIdx S] {B : Board S V} {f : Paint S} {X : V.Flag} (h : B.Striped f X)
    {b : ℝˢ} (p : 0 < b) {mb} :
    B.Striped (b • f) (X.scale b mb) := by
  intro t
  rw [Flag.cut_scale p, h]
  congr 2
  standardize with p
  ext; simp [div_le_iff₀' p]

lemma nd_dilate (X Y : V.Flag) (a ma) :
    (X.scale a ma).nd (Y.scale a ma) = max (G.res a) 0 * X.nd Y := by
  simp [Flag.nd,Flag.unitPt_scale]

end

variable [PlaceAPI] {z : Archive} {F : Cab z} {ε : ℝˢ} {s : Slot}
  {m : ℕˢ} {D : Rotor z.Spect m}

abbrev pinion (F : Cab z) : Bit z.Spect := F.air.probe

namespace Oven

variable (e : Oven ε s)
include e

lemma mast_ramp (F : Cab z) (k) : F.torch.mast s k • z.main.rampX s = z.main.rampX s :=
  have u := z.main.rampX_follows (e.live (z:=z))
  (u.via u (fun r _ => Stairs.move_ker ((link_res z e.live (s.thin_le r)).mast _ _).eq)).fixed

lemma mast_stripe (F : Cab z) {k} (l : LoadsRaw k)
    {f : Paint z.Spect} {X} (h : (z.helm s).Striped f X) :
    F.torch.mast s k • X = X := by
  have c (d) : (F.torch.mast s k).comp ((z.helm s).mask d) =
               ((z.helm s).mask d).comp (F.torch.mast s k).hom :=
    ((F.torch.trio e.live).mast.fits (e.wire.ok_mask d) l l
      (fits_mask (fun _ _ => rfl))).symm
  apply Flag.Via.fixed
  intro t
  rw [h,← Hom.image_top,← Hom.image_comp,c,Hom.image_comp]
  exact Hom.image_mono _ le_top


lemma cookie_tack {p : HParam} (n : NS p) {k} (l : Rig F s k)
    {x} (h : Breeze F s x) :
    let X i := (tack F s p ((pinion F).take i k) ((pinion F).take i x)).scale ε⁻¹
    Blur ((X false).prod (X true)) (e.cookie F (tack F s p k x)) := by
  dsimp only
  rw [← Flag.scale_prod,cookie,e.wire.send_scale, (pinion F).take_eq,
    (pinion F).take_eq,(pinion F).take_eq,(pinion F).take_eq]
  have m := e.wire.send_ramp (tack_ramp l h n (F.air.orth_probe_wing ..).symm)
    (loft_tack F e.good n _ _) (fun _ => loft_tack F e.good n _ _)
  rw [Blur,nd_dilate]
  xrtrop only [m,e.1]

lemma bite_sorted (F : Cab z) (v : D.Valid s.t) (o) (Z : Bool → _) {c : ℝˢ} {mc}
    (st : ∀ i, (z.helm s).Striped ((pinion F).take i ((2:ℝˢ) • D.paint o)) (Z i))
    (eq : 2*D.a = c) :
    let X i := Z i + (z.main.rampX s).scale c mc
    e.topping F (D.sorted z s o) = (X false).prod (X true) := by
  dsimp only
  rw [topping,v.sorted_eq,Flag.plus_comm,Flag.scale_add,e.wire.send_add,
    layers _ (by norm_num) v.a_pos.le eq (mc:=mc),
    e.wire.send_striped _ _ (stretch (e.wire.stripe (v.ink o)) (by norm_num)) Z st,
    e.wire.send_scale, e.send_ramp, Flag.scale_prod, Flag.add_prod]

lemma bite {p} (n : NS p) {k} (l : Rig F s k)
    {x} (h : Breeze F s x)
    {f} (pf : Printable z.main.G f)
    (Z : Bool → _) (st : ∀ i, (z.helm s).Striped ((pinion F).take i (ε⁻¹ • f)) (Z i))
    {c b : ℝˢ} (eq : ε⁻¹ * (min 1 (max c 0)) = b) {mb} :
    let X i := (tack F s p ((pinion F).take i k) ((pinion F).take i x)).scale ε⁻¹
      + Z i + (z.main.rampX s).scale b mb
    Blur ((X false).prod (X true)) (e.cookie F (wheat F s p k x f c)) := by
  dsimp only
  rw [wheat,cookie,Flag.scale_add,Flag.scale_add]
  rw [e.wire.send_add,e.wire.send_add,
    e.wire.send_striped _ _ (stretch (e.wire.stripe pf) (by xtrop)) Z st,
    layers _ (by xtrop) (by xtrop) eq (mc:=mb),
    e.wire.send_scale _ (z.main.rampX s),e.send_ramp,Flag.scale_prod,
    ← Flag.add_prod,← Flag.add_prod]
  exact ((e.cookie_tack n l h).add (.refl _)).add (.refl _)
