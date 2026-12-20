/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Rig
public import OAI.NumberTheory.RankCircuits.Lens.PaintVL

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

open scoped HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
variable {e : ℕˢ} (he : z.d.Mod (z.fare k.p₀ e))

local notation "M" => k.pad e
local notation "p" => k.p₀
local notation "move" => (fun q => z.changeY s q (k.base q) (M q))

theorem twist_p (k : Setup z) (e : ℕˢ) :
    (k.pad e k.p₀).twist e = k.base k.p₀ := by
  rw [pad, Swatch.twist_at_self, ← Mode.twist_add, neg_add_cancel, Mode.twist_zero]

include hs he

theorem pad_shrink (x) :
    (z.slot s x M).Shrink (z.slot s x k.base) move :=
  z.slot_shrink hs.live x k.worn_base (k.ready_pad e he).worn (k.base_under_pad s e)

theorem pad_range :
    (z.changeY s p (k.base p) (M p)).range = (z.powY s p (M p) e).range := by
  rw [z.range_powY hs.live k.has₀ ((k.ready_pad e he).worn p k.has₀)
    (by rw [twist_p]; exact k.worn_base p k.has₀), twist_p]

omit he in
theorem pad_away (e' : ℕˢ) {q} (hq : z.Has q) (ne : q ≠ p) :
    (z.changeY s q (k.base q) (k.pad e' q)).range = ⊤ := by
  rw [pad, Swatch.twist_at_ne _ ne, z.changeY_self hs.live hq (k.worn_base q hq)]
  exact Hom.Surjective.range (fun _ y => ⟨y, Hom.id_apply _⟩)

theorem pad_fee (x) (U) :
    (z.slot s x M).fee move U =
      ((z.slot s x M).red p U).leak (z.powY s p (M p) e).range := by
  rw [← hs.pad_range he]
  change _ = (z.slot s x M).wear move U p
  have hp : p ∈ z.roof.pays := k.has₀
  refine Eq.trans ?_ (Scale.sumOn_spike _ hp _)
  apply Scale.sumOn_congr _ ((hs.pad_shrink he x).legal_wear_p U) (by legal)
  intro q h
  split
  · subst q; rfl
  · rename_i ne
    change ((z.slot s x M).red q U).leak (z.changeY s q (k.base q) (M q)).range = 0
    rw [hs.pad_away _ h (Ne.symm ne), Sub.leak_top]

variable {x : ℝˢ}

/-- Pad gain is between the two horizontal formulas. -/
theorem pad_gain {U} (u : z.r.Mod ((z.slot s x M).d U)) {y}
    (eq : z.fare p e =ₐ[z.r.v] y) :
    ((z.slot s x k.base).d U).val + y * (z.rad s).hl' s U ≤ₐ[z.r.v] (z.slot s x M).d U ∧
    ((z.slot s x M).d U).val ≤ₐ[z.r.v] ((z.slot s x k.base).d U).val + y * (z.rad s).hl s U := by
  have b := (z.slot_vlSpec («M» := M) hs.live k.has₀ x ((k.ready_pad e he).worn p k.has₀)).vlModel.fee
    (i := e) (U := U) he (by trop [hs.mod_dim U])
  have ratio : (M p).IsRatio := by
    rw [pad, Swatch.twist_at_self, k.base₀, Mode.IsRatio, Mode.shape_twist]
  rw [Mode.flag, ite_eq_left ratio, mul_zero, Scale.res_zero, sub_zero, add_zero,
    ← hs.pad_fee he x] at b
  xrtrop only [b, (hs.pad_shrink he x).degree u, eq, he, hs.mod_hl U, hs.mod_hl' U]

omit he

/-- Combined comparison, still paying correction. Needs roof affordability. -/
theorem body_change {U} (u : z.r.Mod ((k.body s x).d U)) :
    let d := ((k.body s x).d U).val + k.cost s U
    let b := ((z.slot s x k.base).d U).val
    b + k.W.v * (z.rad s).hl' s U ≤ₐ[z.r.v] d ∧
    d ≤ₐ[z.r.v] b + k.W.v * (z.rad s).hl s U := by
  dsimp
  have r := (k.slot_mod_iff s x k.coat U).mp u
  have g := hs.pad_gain (e := k.offset) (by trop) r (y := k.W.v) (by trop)
  unfold body coat
  unfold coat at r
  rtrop only [g, k.slot_degree hs.live («M» := k.pad k.offset) k.ready_coat r]

theorem body_roof (x U) :
    z.r.Mod ((k.body s x).d U) ↔ z.r.Mod ((z.slot s x k.base).d U) :=
  (k.slot_mod_iff s x k.coat U).trans
    ((hs.pad_shrink (e := k.offset) (by trop) x).mod_degree U).symm

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
