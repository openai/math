module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.RankCircuits.Square.Curve

/-!
# Seat size through curve construction
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Venue

variable {G : Scale} {k : Sig G} {H : HX G k} {I : Type}
  (P : Palette H I) (s : Set I)
  {X Y : H.Obj}

private lemma part_inf (U V : X.Sub) : P.part s (U ⊓ V) = P.part s U ⊓ V := by
  refine le_antisymm (le_inf (P.part_mono s inf_le_left)
    ((P.part_le s _).trans inf_le_right)) ?_
  intro o x hx
  rw [← P.image_proj, Hom.mem_image]
  obtain ⟨hu,hv⟩ := Sub.mem_inf.mp hx
  exact ⟨x, Sub.mem_inf.mpr ⟨P.part_le _ _ hu,hv⟩,
    P.proj_of _ (P.part_mono _ le_top hu)⟩

private lemma yard_part {a} (S : Yard.Stage a X) (h : S.Good) (U : X.Sub) :
    (P.pick s (S.pull U)).dim - (P.pick s (S.pull ⊥)).dim = (P.part s U).dim := by
  have e : S.proj.image (P.part s (S.proj.preimage U)) = P.part s U := by
    rw [← P.image_proj, ← P.image_proj, ← Hom.image_comp,
      show S.proj.comp (P.proj s _) = (P.proj s _).comp S.proj from
        Hom.ext (fun x => by simp [P.natural_apply]),
      Hom.image_comp, h.image_preimage]
  rw [← e, ← Sub.leak_bot, Hom.leak_image, Sub.leak, ← part_inf,
    inf_of_le_right (S.proj.preimage_mono bot_le), P.part_dim, P.part_dim]
  unfold Yard.Stage.pull
  ring

variable [H.Rolls] {B m n : G.R}

private lemma part_roll (U : X.Sub) (t : G.R) :
    P.part s (U.roll t) = (P.part s U).roll t := by
  rw [← P.image_proj, ← P.image_proj, Hom.image_roll]

private lemma half (f : Portal X Y) (v : f.Valid B)
    (h : X.Free (2*B) m) {U : X.Sub} (g : U.Free (2*B) n) :
    2 * (P.part s (f.send U)).dim = (P.part s U).dim := by
  have map : f.Maps f (P.proj s _) (P.proj s _) := by
    rintro _ _ ⟨x,rfl,rfl⟩
    exact ⟨P.proj s _ x,(P.natural_apply s _ _).symm,(P.natural_apply s _ _).symm⟩
  have ker : X.rollKer B = X.rollIm B := by
    rw [h.ker]; congr 1; ring
  have e : P.part s (f.send U) = f.send (P.part s U) := by
    rw [← P.image_proj, ← f.send_cross U,
      ← map.send_image v.injective (f.cross U) inf_le_right, P.image_proj]
    rw [Portal.cross, part_inf]
    exact f.send_cross _
  have e' : f.cross (P.part s U) = P.part s (f.cross U) := (part_inf ..).symm
  have m : (f.cross U) ⊓ f.lattice.roll B = (f.cross U).roll B := by
    rw [v.roll_cross h g le_rfl, Portal.cross, inf_assoc]
    rw [inf_of_le_right (Sub.roll_le_self ..)]
  rw [e, f.dim_send v.injective, v.image_ker, Sub.leak, e', ← part_inf, m,
    part_roll, Sub.dim_roll, ← part_inf, Portal.cross, inf_assoc,
    inf_of_le_right (v.ker_le h le_rfl)]
  have r := Sub.dim_roll (P.part s U) B
  rw [← part_roll, ← part_inf, ker, ← g.inf_rollIm h] at r
  rw [ker]
  linarith

end Venue

namespace Venue

variable {z : Station} {p : HPrime} {I : Type} [Fintype I] {P : z.H.Palette I}
    {e : fixed I ⟶ᵢ z.k.fin p} (hp : z.Has p) (h : z.Seats p I e P)
    {X : z.C.Obj} {X' : HPrime → z.H.Obj}
include hp h

private lemma raw_yard (a : z.yard.Bundle X X') (U : X.Sub) (i : I) :
    (P.part {i} (a.red p U)).dim * Fintype.card I = z.G.res z.roof.double.bar * U.dim := by
  induction a using Yard.Back.ind with
  | label b =>
    rw [← b.dim_red hp, ← yard_part P _ _ (b.good_hot hp), ← (b.good_hot hp).dim (b.label.red _ _),
      b.pull_red hp, ← b.bot hp, sub_mul, h.red, h.red]

theorem room (a : z.curve.Bundle X X') (U : X.Sub) (i : I) :
    ((P.panels.proj i _).image (a.red p U)).dim * Fintype.card I =
      z.G.res z.roof.bar * U.dim := by
  obtain ⟨c,hc⟩ := Curve.Cover.exists_label a
  rw [hc, Curve.Cover.red_label]
  change ((P.proj {i} _).image _).dim * _ = _
  have fr := c.root.free hp
  have fu := c.root.free_red hp U
  rw [Roof.res_double] at fr fu
  apply mul_left_cancel₀ (two_ne_zero' _)
  rw [P.image_proj, ← mul_assoc, half P _ _ (c.valid hp) fr fu, raw_yard hp h, Roof.res_double,
    mul_assoc]

end Venue
end OAI.NumberTheory.RankCircuits.Square
