module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Meter
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest
import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Continuous quote on the unary XP axis
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Salaire

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
  {U : UFrame I} {m : f.records I} {F : Face}
variable {c : Seal.Mode} {k : ℚ} {τ : XP.Narrow (f.years I)}

open Filter
open scoped Topology

namespace MoonFinder
variable (b : MoonFinder f U F m c τ k)

abbrev fiber (_ : MoonFinder f U F m c τ k) (d : ℚ) : Portion U (f.lamp m) :=
  ((τ.office F k m).duo.hi d).salad U

abbrev tag (_ : MoonFinder f U F m c τ k) : Qty → ℚ → ℝ :=
  (f.paid U F m c τ k).stickerPrice

lemma cont : Continuous (Function.uncurry b.tag) := by
  have s : Continuous (Function.uncurry (XP.head F k).label) := by
    apply continuous_pi
    rintro (_ | i)
    · exact continuous_snd
    · change Continuous (fun z : Qty × ℚ => z.1 i)
      exact (continuous_apply i.val).comp continuous_fst
  exact @Objective.stickerPrice_continuous _ _ _ _ _ _ (f.paid U F m c τ k)
    (inferInstance : TopologicalSpace ℚ) s

/-- Uniform voucher: meal fraction is the continuous tag / volume.
Holds on any live swarm, external to the actual chamber. -/
structure Coupon (vol : Qty → ℝ) : Prop where
  fee : 0 < k
  there : F.Nonempty
  year : Hold.Staffed (f.years I) U m F
  cal : Calories (m.station U F) (f.lamp m) vol
  sharp : b.focus.Sharp
  flavor {w d} : XP.Live F k w d →
    Flavor (m.station U F) (b.fiber d) w (b.tag w d / vol w)
  sends {w w' d} : XP.Live F k w d → XP.Live F k w' d → w ≤ w' →
    ∀ {a a'}, Swarm (m.station U F) w a → Swarm (m.station U F) w' a' →
    ∀ g : Tape (f.press m) a a',
      (mealMap U (f.lamp m) g).push (b.fiber d w a) ≤ b.fiber d w' a'
  free {w} : F.White w → b.tag w 0 = vol w

variable {b} {vol : Qty → ℝ}

section
open Lab
omit [Serre.Available] [Db.Law] in
private lemma dim {w d} (hf : F.Nonempty) (hk : 0 < k)
    (p : (XP.head F k).pos w d)
    {u : Qty} (h : Flight.Sunny F u) :
    ∀ᶠ t : ℚ in 𝓝[>] 0, (XP.head F k).pos u (t * d) := by
  have e : ∀ᶠ t : ℚ in 𝓝[>] 0, ∀ i : F, t * w i ≤ u i := by
    rw [eventually_all]
    intro i
    have c : Tendsto (fun t : ℚ => t * w i) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Tendsto id (𝓝[>] (0:ℚ)) (𝓝 0) from tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const (w i)
    exact c.eventually (ge_mem_nhds (h.2 _ i.2))
  filter_upwards [e, self_mem_nhdsWithin] with t ut ht
  have : Nonempty ↥F := ⟨⟨_,hf.choose_spec⟩⟩
  have free := (XP.wedge_safe (σ := F) hk).nn (x := qr fun i => u i - t * w i)
    (orthant_nn.mpr fun i => by simp [qr]; exact_mod_cast ut i)
  rw [Route.ofRat_vec, rx_qr] at free
  change (XP.wedge F k).cone.Pos (qr (XP.duo (fun i => w i) d)) at p
  change (XP.wedge F k).cone.Pos (qr (XP.duo (fun i => u i) (t*d)))
  have q := Lab.Pos.add_nn (Lab.Pos.smul p (show 0 < (t:ℝ) by exact_mod_cast (show 0 < t from ht))) free
  convert q using 1
  ext (_ | i) <;> simp [qr,XP.only]
end

lemma slot_charge {a q} (v : Hold.Staffed (f.years I) U m F)
    (cal : Calories (m.station U F) (f.lamp m) vol)
    (sharp : b.focus.Sharp) (h : b.cashier.actor.live a q)
    {r : ℝ} (fl : Flavor (m.station U F)
      (b.fiber (b.cashier.actor.fee a q)) (b.cashier.actor.width a q) r) :
    len _ (b.cashier.actor.roll.obj a q) =
      b.cashier.actor.mass a q * vol (b.cashier.actor.width a q) * r := by
  change XP.Live _ _ _ _ at h
  have w := b.cashier.actor.wave v h.white
  calc
    _ = (len _).sb (b.cashier.actor.seat a q).range :=
      ((len _).rk_monic (b.cashier.monic sharp h)).symm
    _ = len _ (meal U (f.lamp m) (b.cashier.actor.plate a q).box) * r := by
      erw [b.occupied a q h]
      exact fl.length (Swell.swarm w le_rfl)
    _ = _ := congrArg (· * r) (cal.worthy.price w)

lemma Coupon.canopy (v : b.Coupon vol) :
    b.cashier.actor.Canopy vol b.tag where
  year := v.year
  head := XP.head_valid v.there v.fee
  worth := v.cal.worthy
  mono h := b.cashier.monic v.sharp h
  test := b.cashier.test v.sharp
  seed := b.cashier.seed v.sharp
  price h := by
    change XP.Live _ _ _ _ at h
    erw [slot_charge v.year v.cal v.sharp h (v.flavor h)]
    rw [mul_assoc, mul_div_cancel₀ _ (v.cal.pos h.white).ne']
  relief := by
    intro w u d s p h ε he
    change ℚ at d
    have c : Tendsto (fun t : ℚ => b.tag u (t*d)) (𝓝[>] 0) (𝓝 (b.tag u 0)) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      have l := (b.cont.comp (continuous_const (y := u) |>.prodMk (continuous_id.mul (continuous_const (y := d))))).tendsto 0
      simpa [Function.uncurry, Function.comp_def] using l
    obtain ⟨t,⟨⟨z,z'⟩,l⟩,lt⟩ := ((((dim v.there v.fee p s).and (dim v.there v.fee p h)).and
      (c.eventually (lt_mem_nhds (sub_lt_self _ he)))).and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one))).exists
    have V := XP.head_valid v.there v.fee
    have ld : XP.Live F k w d := V.live_of_pos s.1 p
    have lu : XP.Live F k u (t*d) := V.live_of_pos h.1 z'
    refine ⟨t*d, show 0 ≤ d - t*d from sub_nonneg.mpr (mul_le_of_le_one_left ld.nonneg (le_of_lt lt)),
      z,z',?_⟩
    rw [← v.free lu.white]
    exact (sub_lt_iff_lt_add.mp l).le

end MoonFinder

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
