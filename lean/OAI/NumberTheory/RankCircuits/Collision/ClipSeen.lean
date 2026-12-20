/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Car
public import OAI.NumberTheory.RankCircuits.SQ.ND
public import OAI.NumberTheory.RankCircuits.Assembly.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Por Arena Window
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}

lemma nd_translate (X : V.Flag) {a b : ℝˢ} (ma : G.Mod a) (mb : G.Mod b) :
    (X.shift a ma).nd (X.shift b mb) ≤ |G.res a - G.res b| := by
  rw [Flag.nd,Flag.unitPt_shift,Flag.unitPt_shift,
    show G.res a = (G.res a - G.res b) + G.res b by ring,
    ← Pt.shift_shift,Pt.d_shift_shift, add_sub_cancel_right]
  apply (sq_le_sq₀ (Pt.d_nonneg ..) (abs_nonneg _)).mp
  rw [Pt.d_shift_sq, Pt.d_self, sub_self, sq_abs]
  simpa using mul_le_of_le_one_right (sq_nonneg (G.res a - G.res b)) V.mass_unitView_le

variable {c : Car V}

lemma seenConst (y : c.Seen 0 Y)
    {a : ℝˢ} {b : ℝ} (h : HasSt a b) (m : G.Mod a) :
    c.Seen (fun _ => b) (Y.shift a m) := by
  have p := y.shift b
  simp only [Pi.zero_apply,zero_add] at p
  apply p.of_tiny
  let l : G.Mod (std b) := by trop
  rtrop [nd_translate Y m l, (Y.shift a m).nd_nonneg (Y.shift _ l)]

lemma signed_clip (s b v : ℝ) :
    clip (|s| * b) (s*v) = s * clip b v := by
  rcases le_total 0 s with p|p
  · rw [abs_of_nonneg p,clip_scale p]
  rw [abs_of_nonpos p, show s*v = -(-s*v) by ring, clip_neg,
     clip_scale (neg_nonneg.mpr p), neg_mul, neg_neg]

lemma seenClip (y : c.Seen 0 Y)
    {s k b : ℝ} {a : ℝˢ}
    (x : c.Seen (fun z => (s*k)*z.1) X)
    (p : 0 ≤ b) (h : HasSt a (|s| * b))
    (m : G.Mod a := by trop) :
    c.Seen (fun z => s * clip b (k*z.1)) ((X ⊔ Y.shift (-a) m.neg) ⊓ Y.shift a m) := by
  convert (x.sup (seenConst y h.neg m.neg)).inf (seenConst y h m) using 1
  funext z
  rw [← signed_clip, clip_eq_min_max (mul_nonneg (abs_nonneg _) p),
    ← mul_assoc,min_comm,max_comm]

end OAI.NumberTheory.RankCircuits.Collision
