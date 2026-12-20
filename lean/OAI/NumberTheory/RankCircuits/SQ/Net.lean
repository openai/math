/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Travel
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)

open scoped Square.CastFees HX.Sizes

/-- Positive unit at coarse (API) scale. -/
@[trop_unfold]
def Live (x : ℝˢ) : Prop := 0 < x ∧ k.g.Mod x ∧ k.g.Mod x⁻¹

/-- Count per half. -/
def ticks := hnceil k.f.v

@[trop_trigger hnatCast]
theorem ticks_bounds : k.f.v ≤ (k.ticks : ℝˢ) ∧ (k.ticks : ℝˢ) ≤ k.f.v+1 := by
  unfold ticks
  xtrop +cash

theorem ticks_pos : 0 < k.ticks := by xtrop +cash

/-- Step for radius A. -/
def pitch (A : ℝˢ) := A / k.ticks

theorem pitch_width (A : ℝˢ) : k.ticks * k.pitch A = A := by
  unfold pitch
  xtrop

variable {A : ℝˢ}

theorem pitch_spec (ha : k.Live A) :
    0 < k.pitch A ∧ k.g.Tiny (k.pitch A) ∧ k.f.Mod (k.pitch A)⁻¹ := by
  unfold pitch
  xtrop only [ha]

/-- Uniform mesh with `k.ticks` cells per half. -/
def mesh (A : ℝˢ) (ma : z.G.Mod A := by score_mod) :=
  Grain.line z.G (-A) (k.pitch A) (2*k.ticks)
    ma.neg (by unfold pitch; xtrop only [ma]) (by xtrop +cash)

theorem mesh_spec (ha : k.Live A) {ma} :
    (k.mesh A ma).HasMesh (-A) A (k.pitch A) (k.pitch A) := by
  unfold mesh
  convert Grain.line_mesh (k.pitch_spec ha).1.le using 1
  xtrop +cash only [k.pitch_width A]

theorem mesh_card {ma} : k.f.Mod (k.mesh A ma).card := by
  have c : ((k.mesh A ma).card : ℝˢ) ≤ (↑(2*k.ticks):ℝˢ) + 1 := Grain.line_card
  xtrop +cash only [c]

theorem zero_mesh {ma} : (0 : ℝˢ) ∈ k.mesh A ma :=
  Grain.line_mem.mpr ⟨k.ticks, by xtrop +cash, by rw [pitch_width, neg_add_cancel]⟩

theorem _root_.OAI.NumberTheory.RankCircuits.HX.Obj.Flag.On.mod_cut_of_upper
    {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X : V.Flag} {s : Grain G} (hx : X.On s)
    (lo : g.Mod s.lo) (hi : g.Mod s.hi) (hw : ∀ i, g.Mod (s.width i)⁻¹)
    (f : V.Sub → G.R) (bot : g.Mod (f ⊥)) (top : g.Mod (f ⊤))
    {b : G.R} (upper : ∀ U, f U ≤ b) (mb : g.Mod b)
    (mod : g.Mod (X.lift f)) (t) (l : Legal f := by legal) :
    g.Mod (f (X.cut t)) := by
  rcases s.cases t with e | e | ⟨i,e⟩
  · rwa [hx.low e]
  · rwa [hx.high e]
  rw [hx.cell e]
  have x : X.lift (fun U => b - f U) = -X.lift f := by
    layer r
    abel
  rw [hx.lift (fun U => b - f U)] at x
  let F := fun j => s.mass j * (b - f (X.cut (s.right j)))
  change _ + Scale.sum F = _ at x
  have ms : g.Mod (Scale.sum F).val := by rtrop only [x, lo, hi, bot, top, mb, mod]
  have nn (j) : 0 ≤ F j := mul_nonneg (s.mass_nonneg j) (sub_nonneg.mpr (upper _))
  have mi : g.Mod (F i).val := by rtrop only [ms, nn i, Scale.single_le_sum (by legal) nn i]
  unfold F at mi
  rw [Grain.mass_eq] at mi
  rtrop only [mi, hw i, mb, lo, hi]

variable [Soundness]

omit [Soundness] in
theorem mod_tax {s : Slot} {m : Scale} (h : s.Mod m) : m.Mod (k.tax s) := by xtrop only [h]

theorem paidFlag_of_on {s : Slot} (hs : s.Good k.f) {T : Grain z.G}
    (lo : k.f.Mod T.lo) (hi : k.f.Mod T.hi) (width : ∀ i, k.f.Mod (T.width i)⁻¹)
    {U : (z.X s).Flag} (h : U.On T) (m : k.f.Mod ((k.body s 0).dg U)) :
    k.PaidFlag s U := by
  refine ⟨h.within.fits lo hi, fun t => ?_⟩
  have tx : k.f.Mod (k.tax s) := k.mod_tax (by trop only [hs])
  have upper (V) : (k.body s 0).d V ≤ z.G.res (k.tax s+1) := by
    open scoped Foam in foam only [tx]
    trop only [k.body_upper hs k.f.mod_zero V]
  exact h.mod_cut_of_upper lo hi width (fun V => (k.body s 0).d V)
    (k.paid_bot s) (k.paid_top hs) upper (by rtrop only [tx]) m t

theorem paidFlag_of_mesh {s : Slot} (hs : s.Good k.f) (ha : k.Live A)
    {ma} {U : (z.X s).Flag} (h : U.On (k.mesh A ma))
    (m : k.f.Mod ((k.body s 0).dg U)) : k.PaidFlag s U := by
  have spec := k.mesh_spec ha (ma := ma)
  refine k.paidFlag_of_on hs ?_ ?_ ?_ h m
  · rw [spec.lo]
    trop only [ha]
  · rw [spec.hi]
    trop only [ha]
  · intro i
    trop only [spec.lower i, k.pitch_spec ha]

end OAI.NumberTheory.RankCircuits.SQ.Setup
