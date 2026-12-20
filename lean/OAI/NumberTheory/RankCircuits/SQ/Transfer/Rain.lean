/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Transfer.Pad

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Sail

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

open Correction

variable {z : Station} (k : Setup z) (s : Slot)

/-- Port sensor on sections, untuned. -/
def pipe (y : ℝˢ) : (k.port s).Sensor (z.Vy y) :=
  fun i => (k.hi s i).comp (z.ey k.B (k.prime i) y)

@[legal] theorem pipe_legal (y) : Legal (pipe k s y) := by unfold pipe; legal

variable {y : ℝˢ}

theorem read_ker (hy : z.Width y) :
    (k.port s).read (z.sec y) (pipe k s y) (z.ev k.B y).ker = ⊥ := by
  suffices h : (k.port s).peek (z.sec y) (pipe k s y) (z.ev k.B y).ker = fun _ => ⊥ by
    rw [Port.read,h]
    exact Sub.pi_bot
  funext i
  have h := (z.slot_spec_ev k.live_B (k.has i) hy y).red_image (z.ev k.B y).ker
  rw [show (z.ev k.B y).image (z.ev k.B y).ker = ⊥ from le_bot_iff.mp (Hom.image_le.mpr le_rfl),
    Bundle.red_bot _ (k.has i), le_bot_iff] at h
  exact (Hom.image_comp (k.hi s i) (z.ey k.B _ _) ((z.sec y).red (k.prime i) (z.ev k.B y).ker)).trans
    ((congrArg (k.hi s i).image h).trans (Hom.image_bot _))

theorem carries_drop (hs : z.Live s) {e : ℕˢ} (he : z.d.Mod (z.fare k.p₀ e))
    (hy : z.Width y) (x) :
    Carries (z.sec y) (pipe k s y) (z.slot s x _) (k.eye s (k.pad e)) (k.drop s e y)
      (fun i => k.act s i (z.powMat k.p₀ ((k.offset : ℤˢ) - e))) where
  compat i := ⟨_, k.drop_spec hs he hy x (k.has i), (k.drop_eye hs he hy i).symm⟩

variable {k s} (hs : k.Sail s)
variable {e : ℕˢ} (he : z.d.Mod (z.fare k.p₀ e))
variable (hy : z.Width y) (len : s.mu + k.B.mu ≤ₐ[z.G.v] y)

include hs he hy len

theorem poured : (k.drop s e y).image (z.ev k.B y).ker = ⊤ := by
  have r := z.ev_pair_surj hs.live k.live_B hy (by left; trop [s.b_le]) len
  have j : (z.ver s (z.powMat k.p₀ (-(e : ℤˢ)))).comp
      (z.ver s (z.powMat k.p₀ e)) = Hom.id _ := by
    rw [← z.ver_mul hs.live (by trop) (by trop), ← z.powMat_add, neg_add_cancel,
      z.powMat_zero, z.ver_one hs.live]
  apply top_unique
  intro g u _
  obtain ⟨v,h⟩ := r ((z.ver s (z.powMat k.p₀ e) u).pair 0)
  rw [Hom.pair_apply] at h
  have h' : (z.ev s y) v = z.ver s (z.powMat k.p₀ e) u := by
    simpa using congrArg El.fst h
  refine Hom.mem_image.mpr ⟨v,Hom.mem_ker.mpr (by simpa using congrArg El.snd h), ?_⟩
  rw [drop, Hom.comp_apply, h', ← Hom.comp_apply, j, Hom.id_apply]

theorem collect (x U) :
    (k.screen s).dim - (k.read s U).dim ≤
      (z.sec y).rebate (z.slot s x (k.pad e)) (k.drop s e y) (z.ev k.B y).ker U := by
  have p := ((carries_drop k s hs.live he hy x).pass (z.ev k.B y).ker U).trans
    (k.corr.credit_le ..)
  rw [read_ker k s hy, Hom.pass, hs.poured he hy len, top_sup_eq,
    Hom.pass, Hom.image_bot, bot_sup_eq, k.read_slot hs.live x (k.ready_pad e he),
    k.read_slot hs.live x (k.ready_pad e he), hs.read_top, Sub.leak,
    Sub.dim_top, top_inf_eq] at p
  exact p

end OAI.NumberTheory.RankCircuits.SQ.Setup.Sail
