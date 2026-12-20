/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Power

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Harp Arena
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]
  {X Y : z.Z.Pt}

omit [z.Ukulele] in
private theorem tr_owe (e : X ≤ Y) : Y.owe X 0 = Y.tr - X.tr := by
  rw [Pt.owe_eq,Pt.shift_zero,sup_eq_left.mpr e]

theorem noise_release (u) (e : X ≤ Y) (b) :
    z.noise u Y (Y.shift b) ≤ z.noise u X (X.shift b) + (Y.tr - X.tr) := by
  have g := z.noise_triangle u Y (Y.shift b) X (X.shift b)
  rw [tr_owe z e,Pt.owe_shift_shift,show X.owe Y 0 = 0 by simpa] at g
  cash

theorem noise_sink (u) (e : X ≤ Y) :
    z.noise u X X ≤ z.noise u Y Y + (Y.tr - X.tr) := by
  have g := z.noise_triangle u X X Y Y
  rw [tr_owe z e,show X.owe Y 0 = 0 by simpa] at g
  cash

variable {z}

theorem spend {D N : NSA.Obj.{0}} {u} (a : Soft u)
    {d : Book z.E D} {n : Book z.E N} (p : Portable d) (q : Portable n)
    (buy : Buys (oneBook u) d n)
    {b} (td : ∀ k, Written d k → z.Transmits k X Y)
    (tn : ∀ t, Written n t → z.Transmits t X (Y.shift b)) :
    z.noise u X (X.shift b) ≤ Y.tr - X.tr := by
  obtain ⟨k,w,r,l⟩ := buy.fund (portable_oneBook a) p q
  have v : Vivid k := ⟨r.soft p,w⟩
  replace r := (z.transmits_sound v X Y).mp (td _ r)
  specialize l (std ())
  rw [oneBook_apply] at l
  replace l := tn _ l
  have g := z.noise_mul l.soft v.inv.soft X (Y.shift b) (X.shift b)
  have e : k*u*k⁻¹ = u := by
    have m := v.ring.mul_inv; standardize with m
    rw [mul_right_comm,m,one_mul]
  rwa [e,l.noise,zero_add,noise_shift,z.noise_sound v.inv,z.sound_inv v,
    ← (z.sound k).owe,Obj.Iso.apply_inv_apply,tr_owe z r,Obj.Iso.tr] at g

end OAI.NumberTheory.RankCircuits.Archive
