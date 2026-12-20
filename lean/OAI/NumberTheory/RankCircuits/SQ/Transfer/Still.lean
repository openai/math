/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Footfall
public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Wheel
public import OAI.NumberTheory.RankCircuits.Lens.DepthFactor

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees


open scoped HX.Sizes

variable {z : Station} {k : Setup z} {s : Slot} (hs : k.Sail s)
include hs

theorem still_pi (V : (i : k.Rix) → (k.node s i).Sub)
    (h : ∀ d i, k.Hit s i → TotLittle (z.G.res k.J.v)
      (((k.turn s d i).image (V i)).leak (V i)) (k.node s i).dim)
    (lv : Legal V := by legal) :
    (wheel k s).Still k.T (Sub.pi V) := by
  intro d
  change k.T.Tiny (((Hom.block (A := k.node s) (B := k.node s) (k.turn s d)).image
    (Sub.pi V)).leak (Sub.pi V))
  rw [Hom.image_block_pi, Sub.leak_pi (fun i => (k.turn s d i).image (V i)) V]
  have t : TotLittle (z.G.res k.J.v)
      (Scale.sum fun i => ((k.turn s d i).image (V i)).leak (V i)) (k.screen s).dim := by
    rw [screen_sum]
    focus_sum
    intro i
    by_cases a : k.Hit s i
    · exact h d i a
    · rw [off_leak k a]; rtrop only
  rtrop only [t,hs,hs.screen_dim]


/-- A projection killing a cheap suffix needs only modest scalar
invariance to be still. Estimate at one summand, charging to
its dimension even though the prime count is larger than J-modest. -/
private theorem still_node {t : Slot} (ht : z.Live t) {U} (hu : z.ScalarStable t k.J U)
    {i} (h : k.Hit s i) (d)
    (q : z.Y t (k.prime i) .canon ⟶ₕ k.node s i)
    (eq : (k.turn s d i).comp q =
      q.comp (z.verY t (k.prime i) .canon .canon (z.scalar (k.dial d i))))
    {c : z.G.R} (mc : k.J.Mod c)
    {P : (z.X t).Sub → (k.node s i).Sub}
    (pe : ∀ V, P V = q.image (z.paint t (k.prime i) .canon V))
    (lip : ∀ V, (P V).leak (P U) ≤
      (c * z.G.res (HitSide.hi.depth s k.B (k.prime i))) * V.leak U) :
    TotLittle (z.G.res k.J.v) (((k.turn s d i).image (P U)).leak (P U)) (k.node s i).dim := by
  have m : k.J.Mod (z.price (z.scalar (k.dial d i))) := by
    trop [k.dial_height d i, z.price_scalar (k.dial_whole d i)]
  let V := (z.ver t (z.scalar (k.dial d i))).image U
  have l : (k.turn s d i).image (P U) ≤ P V := by
    rw [pe, pe, ← Hom.image_comp, eq, Hom.image_comp]
    exact q.image_mono ((z.home_spec_ver ht (k.has i) z.valid_canon z.valid_canon (by trop)
      (z.fliesV (dial_int k i d) ..)).red_image U)
  have b := (Sub.leak_mono_left l (P U)).trans (lip V)
  rw [hs.cross.depth_eq (hit.mpr h), ← hs.node_lens h] at b
  have close : V ⊆ₐ[k.J] U := hu _ m
  rtrop only [b, close.tiny, mc, hs.reads.depthFactor_mod]

theorem still_read {U} (hu : z.ScalarStable s k.J U) :
    (wheel k s).Still k.T (k.read s U) := by
  refine hs.still_pi (k.pixel s U) (fun d i h =>
    hs.still_node hs.live hu h d (k.tuned s i .canon) (k.act_tuned hs.live (dial_int k i d))
      (P := fun V => k.pixel s V i) (c := 1) (by rtrop) (fun _ => rfl) (fun V => ?_))
  rw [hs.pixel_leak h, one_mul]
  exact hs.cross.low_lip (hit.mpr h) V U

theorem still_scan {Z} (hz : k.Fixed Z) :
    (wheel k s).Still k.T (k.scan s Z) := by
  rw [k.scan_glint]
  refine hs.still_pi (k.glint s Z) (fun d i h =>
    hs.still_node k.live_B hz h d (k.hi s i) (k.act_hi s (dial_int k i d))
      (P := fun V => k.glint s V i) (c := 4) (by rtrop) (fun _ => rfl) (fun V => ?_))
  rw [hs.glint_leak h]
  exact hs.cross.high_lip (hit.mpr h) V Z

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
