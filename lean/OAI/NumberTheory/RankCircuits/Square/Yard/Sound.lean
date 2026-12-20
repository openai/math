/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.HX.BarExact
public import OAI.NumberTheory.RankCircuits.Square.Yard.Base

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

namespace Yard.Back

variable (a : Back z X X') (b : Back z Y Y')

theorem mark_top : a.label.mark ⊤ = z.height (a.cold.pull ⊥) := by
  rw [a.mark,a.flat,sub_zero]

theorem mark_le (U : X.Sub) : a.label.mark U ≤ a.label.mark ⊤ := by
  rw [a.mark_top,a.mark]
  exact sub_le_self _ (z.Q.ht_nonneg ..)

theorem mark_mod (U : X.Sub) : z.r.Mod (max (a.label.mark U) 0) := by
  rtrop [a.mark_le U,a.mark_top,a.cost]

theorem pull_red (hp : z.Has p) (U : X.Sub) :
    (a.hot p).pull (a.label.red p U) = z.red₂ p (a.cold.pull U) := by
  rw [a.red]
  apply Stage.pull_send
  · rw [← a.bot hp]
    exact z.Q.red_mono _ (a.cold.pull_mono bot_le)
  · rw [← a.top hp]
    exact z.Q.red_mono _ (a.cold.pull_mono le_top)

theorem red_top (hp : z.Has p) : a.label.red p ⊤ = ⊤ := by
  apply (a.good_hot hp).inj
  rw [a.pull_red hp,a.top hp]

theorem red_mono (hp : z.Has p) : Monotone (a.label.red p) := by
  intro U V h
  apply (a.good_hot hp).le
  rw [a.pull_red hp,a.pull_red hp]
  exact z.Q.red_mono _ (a.cold.pull_mono h)

theorem B2_pos (z : Station) : (0 : z.G.R) < 2 * z.B := by
  unfold Params.B
  rtrop

theorem dim_red (hp : z.Has p) (U : X.Sub) :
    (a.label.red p U).dim = z.G.res z.roof.double.bar * U.dim := by
  rw [← (a.good_hot hp).dim,a.pull_red hp,← a.bot hp]
  unfold Chassis.red₂
  rw [z.Q.dim_red_pos hp,z.Q.dim_red_pos hp,
    ← mul_sub,a.good.dim,z.roof.res_double]

theorem red_carries {f f'} (hf : a.label.Arrow b.label f f')
    (hp : z.Has p) (U : X.Sub) :
    (f' p).image (a.label.red p U) ≤ b.label.red p (f.image U) := by
  obtain ⟨F,h⟩ := arrow.mp hf
  apply ((h.hot hp).carries (a.good_hot hp) ..).mp
  rw [a.pull_red hp,b.pull_red hp]
  exact z.Q.red_carries _ _ _ _ ((h.cold.carries a.good ..).mpr le_rfl)

instance : z.yard.Sound where
  mod_dim a := size a
  mark_bot a := sub_self _
  mark_top a := by induction a using ind; rw [mark_top]; exact cost _
  mark_upper a := mark_mod a
  red_top a := red_top a
  dim_red a := dim_red a
  red_mono a := red_mono a
  arrow_zero a b := ⟨_, (a.cold.maps_zero b.cold), fun _ => (a.hot _).maps_zero _⟩
  arrow_add := by
    intro _ _ _ _ a b f g f' g' hf hg
    obtain ⟨F,h⟩ := hf
    obtain ⟨P,k⟩ := hg
    exact ⟨_,h.cold.add k.cold,fun hp => (h.hot hp).add (k.hot hp)⟩
  arrow_neg := by
    intro _ _ _ _ a b f f' hf
    obtain ⟨F,h⟩ := hf
    exact ⟨_,h.cold.neg,fun hp => (h.hot hp).neg⟩
  arrow_id a := ⟨_,a.cold.maps_id,fun _ => (a.hot _).maps_id⟩
  arrow_comp := by
    intro _ _ _ _ _ _ a b c f g f' g' hg hf
    obtain ⟨P,k⟩ := hg
    obtain ⟨F,h⟩ := hf
    exact ⟨_,k.cold.comp h.cold,fun hp => (k.hot hp).comp (h.hot hp)⟩
  arrow_inl a b := ⟨_,a.cold.maps_inl b.cold,fun _ => (a.hot _).maps_inl (b.hot _)⟩
  arrow_inr a b := ⟨_,a.cold.maps_inr b.cold,fun _ => (a.hot _).maps_inr (b.hot _)⟩
  arrow_fst a b := ⟨_,a.cold.maps_fst b.cold,fun _ => (a.hot _).maps_fst (b.hot _)⟩
  arrow_snd a b := ⟨_,a.cold.maps_snd b.cold,fun _ => (a.hot _).maps_snd (b.hot _)⟩
  arrow_red := by intro _ _ _ _ a b _ _ h p; exact red_carries a b h

private theorem freeLeak {G κ} {C : HX G κ} [C.Rolls] {A} {U V : C.Zone A} {B m n}
    (u : U.obj.Free B m) (v : V.obj.Free B n) (h : U ≤ V) (t) :
    (V.roll t).leak U = max (B-max t 0) 0 * (n-m) := by
  let x : V.obj.Sub := ⟨U,bot_le,h⟩
  have a : x.Free B m := (x.free_obj).mp u
  have e : (V.obj.rollIm t).zone = V.roll t := sup_bot_eq _
  rw [← e]
  change (V.obj.rollIm t).zone.leak x.zone = _
  rw [Sub.leak_zone, Sub.leak, inf_comm, a.inf_rollIm v, v.dim_rollIm, a.dim_roll]
  ring

theorem free_red (hp : z.Has p) (U : X.Sub) :
    (a.label.red p U).Free (2*z.B) U.dim := by
  refine ⟨(B2_pos z).le, fun t => ?_⟩
  rw [(a.good_hot hp).dim_roll,a.pull_red hp,← a.bot hp]
  unfold Chassis.red₂
  rw [freeLeak (z.Q.free_red hp _) (z.Q.free_red hp _)
    (z.Q.red_mono p (a.cold.pull_mono bot_le)), a.good.dim]

instance : z.yard.IsFree where
  free_red a _ hp U := by rw [z.roof.res_double]; exact free_red a hp U

end Yard.Back
end OAI.NumberTheory.RankCircuits.Square
