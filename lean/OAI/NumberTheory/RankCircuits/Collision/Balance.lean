/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Profiles
public import OAI.NumberTheory.RankCircuits.Collision.Hush
public import OAI.NumberTheory.RankCircuits.VF.Dawn
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Cold
import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096

open Stairs ScaleSeq Square VF Igneous

lemma thin_good {s : Slot} {g : Scale} (hs : s.Good g) {r}
    (hr : StairFrac r) (hr' : g.Mod r⁻¹) :
    (s.thin r).Good g := by
  simp only [Slot.Good, Slot.Mod, Slot.a, Slot.ell, s.thin_t hr, Slot.thin_I]
  trop

variable [PlaceAPI]
variable {z : Archive} {o : Output z}

lemma dawn_res_push (d : Dawn o) {s t : Slot} (hs : s.Good pin) (ht : t.Good pin)
    (e : t ≤ s) :
    (z.main.res_surj (by trop) e).push (o.Y s) = o.Y t :=
  HX.Obj.Flag.ext (d.res hs ht e)

lemma dawn_fits (d : Dawn o) (s : Slot) : (o.Y s).Fits gS :=
  (d.boxY s).fits (by trop)

lemma dawn_tr (d : Dawn o) {s t : Slot} (hs : s.Good pin) (ht : t.Good pin)
    {r : z.main.G.R} (e : z.main.G.res s.mu = r * z.main.G.res t.mu) :
    (o.Y s).tr =ₐ[z.main.G.res pin.v] r * (o.Y t).tr := by
  refine tr_rat (by trop) ((dawn_fits d _).up (by trop)) ((dawn_fits d _).up (by trop)) ?_ ?_
  · rw [z.main.dim_X (by trop), z.main.dim_X (by trop)]
    rtrop only [e]
  intro u
  suffices ∀ (x y a b : z.main.G.R), a = r*b → a ≼ₐ[z.main.G.res pin.v] 1 →
      a ≠ 0 → b ≠ 0 → x/a =ₐ[z.main.G.res pin.v] y/b →
      x =ₐ[z.main.G.res pin.v] r * y from
    this _ _ _ _ e (by rtrop) (by rtrop) (by rtrop) (d.length hs ht u)
  intro x y a b e ha na nb p
  xtrop only [ha,p,(x/a-y/b)*a,
    div_mul_cancel₀ x na, show y/b*a = r*y by rw [e]; field_simp]


lemma dawn_neutral (d : Dawn o) {s : Slot} (hs : s.Good pin) :
    pin.Tiny ((z.main.rampX s).pair (o.Y s)) := by
  have hl : z.main.Live s := by trop
  refine neutral (z.main.rampX_follows hl) _ fun i => ?_
  have ht := thin_good hs (part i) (frac_inv (by trop) (by trop) i)
  rw [profile_kernel _ _ (z.main.res_surj hl (s.thin_le (frac i))) rfl,
    dawn_res_push d hs ht (s.thin_le _)]
  rtrop only [dawn_tr d ht hs (s.res_thin (part i) (by trop))]

end OAI.NumberTheory.RankCircuits.Collision
