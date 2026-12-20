/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Square.STA.Branch
public import OAI.NumberTheory.RankCircuits.SQ.Bill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth HX HX.Obj Square
open scoped Square.CastFees


set_option synthInstance.maxSize 4096

namespace Square

open scoped Classical
def Swatch.frost (M : Swatch) : Swatch where
  atP p := if (M p).IsSep then M p else Mode.sep.twist (M p).shift


theorem Swatch.frost_apply (M : Swatch) (p) :
    M.frost p = if (M p).IsSep then M p else Mode.sep.twist (M p).shift := rfl

theorem Swatch.frost_sep (M : Swatch) (p) : (M.frost p).IsSep := by
  rw [M.frost_apply]; split
  · assumption
  · simp [Mode.IsSep]

namespace Station
open Params Chassis Sheets Plates Trial Factory


variable {z : Station} {M : Swatch}

theorem Worn.frost (h : z.Worn M) : z.Worn M.frost := by
  intro p hp
  rw [Swatch.frost_apply]
  split
  · exact h p hp
  · exact z.valid_sep.twist (h p hp)

variable (z : Station) {s : Slot}

theorem under_frost (s : Slot) (M : Swatch) : z.Under s M M.frost := by
  intro p hp
  rw [Swatch.frost_apply]
  split
  · exact z.sub_refl ..
  next e =>
    exact z.sub_shape (by simpa using (not_le.mp e).le) (by simp) _ _

theorem index_frost (hs : z.Live s) (hm : z.Worn M) :
    z.index s M.frost - z.index s M ≤ z.G.res (s.t * s.nu * z.ash / 2) := by
  refine le_trans ?_ (z.index_sep hs)
  unfold index
  rw [← Scale.sumOn_sub (G := z.G) z.primes]
  · refine Scale.sumOn_mono (G := z.G) z.primes (by legal) (by legal) fun p hp => ?_
    rw [Swatch.sep_at,Swatch.frost_apply]
    split
    · rw [sub_self,← z.cost_canon hs hp]
      exact z.cost_mono hs hp z.valid_canon z.valid_sep (z.under_sep s p hp)
    · rw [z.cost_twist hs hp z.valid_sep (hm p hp)]
      linarith only [(z.cost_bounds hs hp (hm p hp)).1]
  all_goals legal

variable {x y : ℝˢ}

@[trop_unfold] def frostFee (s : Slot) :=
  6 * z.tax s + s.t * s.nu * z.ash / 2

@[legal] theorem legal_frostFee : Legal z.frostFee := by unfold frostFee; legal

theorem slot_frost (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) {A} (ha : z.OkB A)
    (w : x + z.htB A ≤ₐ[z.u.v] y) :
    (z.slot s x M).Budget z.u (z.slot s y M) (z.br s A) (z.frostFee s) := by
  have ls : z.Live s := by trop
  have i := z.under_frost s M
  have k : z.Route s M M.frost A := fun p hp =>
    z.flies_from_sub (z.flies_sep (ha.okLocal p) le_rfl (M.frost_sep p) le_rfl s) (i p hp)
  have a := z.slot_br hs hx hy hm hm.frost ha w k
  have b := (z.slot_shrink ls y hm hm.frost i).budget (σ := z.u) (by trop)
  have c := b.reverse.comp a
  rw [Hom.id_comp,zero_add] at c
  apply c.relax
  unfold frostFee
  have m : z.G.Mod (s.t * s.nu * z.ash / 2) := by trop
  rtrop only [m,z.gaps,z.slot_vol ls hy hm, z.slot_vol ls hy hm.frost,
    z.index_frost ls hm, hs]

end Station
end Square

namespace SQ.Setup
variable [PlaceAPI]
variable {z : Station} (k : Setup z) {s : Slot} {x y : ℝˢ} {M : Swatch}

theorem slot_frost (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : k.Ready M) {A} (ha : z.OkB A)
    (w : x + z.htB A ≤ₐ[z.u.v] y) :
    (k.slot s x M).Budget z.u (k.slot s y M) (z.br s A) (z.frostFee s) := by
  refine k.copy_bill (k.compatible_br (by trop) x y hm hm
    (by trop [z.priceB_le ha]) ?_)
    (z.slot_frost hs hx hy hm.worn ha w) (by trop)
  exact fun p hp => z.flies_coherent (ha.okLocal p)
    (z.coherent_unram hp.unram _) le_rfl le_rfl s

end SQ.Setup
end OAI.NumberTheory.RankCircuits
