/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Pack.Ramp
public import OAI.NumberTheory.RankCircuits.Pas.Board.Draft

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth ScaleSeq HX HX.Obj Arena
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
variable {S A : NSA.Obj.{0}} [HIdx S]

open HX.Obj.Iso

variable {m n : ℕˢ}

private lemma slide2 {p : HP S (HFin n)} {x : HP S (HFin m)}
    (h : hpOrth p x) (hm : m ≤ n) (t r : ℤˢ) :
    (hpShift p (iconst S t) * hpShift x (-(r • hpNode p))) * hpPass p m =
    (hpShift x (-(r • (hpNode p + iconst S t))) * hpShift p (iconst S t)) * hpPass p m := by
  standardize with h hm

  apply h.interpolate_int (fun z => shiftM m (-(r • z))) m hm _ t
  apply IsMahler.mono _ (Nat.le_succ m)
  simpa only [smul_eq_mul, neg_mul,add_zero] using (isMahler_shiftM m).affine (-r) 0

namespace Board

variable {b : Board S V} {d : Dial S V}
variable {x : HP S (HFin m)} {p : HP S (HFin n)} {t : ℤˢ}

/-- Interpolate wheels on another axis (no flag assumptions). -/
lemma Tuned.draft_wheel_slide (hd : b.Tuned d) (hG : G.Mod (Q 1000000))
    (hx : hpOrth p x) (hn : Vol n) (hmE : (m:ℝˢ) ≺ₐ[Q 1000000] n)
    (ht : (t:ℝˢ) ≼ₐ[pasFuel] Igneous.shearBase)
    (r : ℤˢ) (hr : (r:ℝˢ) ≼ₐ[pasFuel] 1) :
    Draft (b.shift p (iconst S t))
      (b.wheel d x (r • hpNode p))
      (b.wheel d x (r • (hpNode p + iconst S t))) := by
  have hmV : Vol m := by trop only [hmE,hn]
  have ht' : LoadsRaw (iconst S t) := .const ht
  have hc := hd.shift_fire_raw (x := p) hn ht' (.const ..)
    (hmV.node x).driven (hx.node.smul drive)
  refine ((Draft.comm hc.inv_right).mul ?_).mul (Draft.comm hc)

  have hmEE : m ≤ n := by exact_mod_cast (show (m:ℝˢ) ≤ n by trop only [hmE])
  apply hd.toFueled.dust_pass hG p hn m hmE
  have hz := (hn.node p).raw
  have hi := (hz.smul hr).neg
  have hj := ((hz.add ht').smul hr).neg
  have Ni := hmV.shift x hi
  have Nj := hmV.shift x hj
  have T := hn.shift p ht'
  rw [hom_mul,hom_mul,
      hd.toFueled.shift_seat_of_free hn ht' (.const ..),
      hd.toFueled.shift_seat_of_free hmV hi ((hx.symm.node.smul r).neg),
      hd.toFueled.shift_seat_of_free hmV hj (((hx.symm.node.add (.const ..)).smul r).neg),
      ← hd.mul T Ni, ← hd.mul Nj T,
      ← hd.mul (T.mul Ni) (hn.pass p m),
      ← hd.mul (Nj.mul T) (hn.pass p m),
      slide2 hx hmEE]



namespace Tuned

variable [Nonempty S] {Y : V.Flag} {z : G.R}

/-- If short motion is effectively still on 0 ≤ i < n,
then short and long motion agree on any scalar.
No composition or small-distance hypothesis on the driving dial itself. -/
theorem align
    (hd : b.Tuned d) (hy : Linen b Y)
    (hz : z ≼ₐ[G.res (Q 1000000)] 1)
    (hx : hpOrth x p) (hn : Vol n)
    (hm : (m:ℝˢ) ≺ₐ[Q 1000000] n)
    (still : ∀ i : ℤˢ, 0 ≤ i → i < n →
      Fog z (b.move d x (iconst S i) • Y) Y)
    (ht : (t:ℝˢ) ≼ₐ[pasFuel] Igneous.pencilWidth) :
    Fog z (b.move d x (iconst S t) • Y) (b.move d p (iconst S t) • Y) := by
  let k := iconst S t
  let i := hpNode p
  let f := d (drive • i)
  let R := b.wheel d x
  let E := b.shift p (-k)
  have := hp_nonempty p
  have vm : Vol m := by trop only [hm,hn]
  have hi : Ready x i := ⟨vm,hn.node p,hx.node⟩
  have hk : Ready x k := .const vm _ ht
  have hk' : Ready p k := .const hn _ ht
  -- Pack the hypothesis up to a comparison on the long node.
  have hmoves : Fog z (b.move d x i • Y) Y := by
    have := hn.test
    have r := hy.ramp_port p
    apply (r.smul (hd.route_move hi hx)).fog r hz
    intro j
    have a : atPort p i j = iconst S (hval j : ℤˢ) := by
      unfold i
      standardize
      funext; simp
    rw [a]
    exact still _ (by standardize; simp) (by standardize; simp)

  have hc {j} (hj : Ready x j) : Commute (R j) f :=
    hd.wheel_fire hd.self hj hi.loads.driven (hi.free.smul _)
  have feed : Fog z (f • Y) (R (-i) • Y) := by
    rw [move_eq, ← (hc hi).eq] at hmoves
    change Fog z _ (b.wheel d x (-i) • Y)
    rw [hy.fueled.wheel_neg d hi]
    simpa only [← mul_smul,inv_mul_cancel_left] using hmoves.smul (R i)⁻¹
  -- Slide.
  have slide : Draft E (R (-i)) (R (k + -i)) := by
    have h := hd.draft_wheel_slide (by trop only [hy.le]) hx.symm hn hm
      (t := -t) (by push_cast; trop only [ht]) (-1) (by push_cast; trop)
    rw [show iconst S (-t) = -k by unfold k; standardize; rfl, neg_one_smul,neg_one_smul,
      neg_add_rev,neg_neg] at h
    exact h
  have park : Fog z (E • Y) Y :=
    ((hy.shift hn hk'.neg.loads.raw hk'.neg.free).mono hz).fog
  have h := ((dust_mist hy.toLoft slide).mono hz).fog
  rw [mul_smul,mul_smul] at h
  replace h := ((feed.smul E).trans h).trans (park.smul (R (k + -i)))
  rw [show R (k + -i) = R k * R (-i) from hy.fueled.wheel_add d hk hi.neg,mul_smul] at h
  replace h := h.trans (feed.symm.smul (R k))
  rw [← mul_smul,← mul_smul,(hc hk).eq] at h
  replace h := h.symm.smul f⁻¹
  rw [← mul_smul,← mul_smul,inv_mul_cancel_left,← mul_assoc] at h
  rw [move_eq,move_eq,mul_smul,mul_smul]
  exact h.smul _

end Board.Tuned


variable {x : HP S (HFin m)} {p : HP S A} {k : A ⟶ᵢ fixed ℤ}

omit [HIdx S] in
lemma Ready.get (hm : Vol m) (hx : hpOrth x p) (hk : Loads k) :
    Ready x (icomp k (hpGet p)) :=
  ⟨hm, by intro s; rw [icomp_apply]; exact hk _, hx.get.map k⟩

lemma Board.Tuned.route_move_get [HIdx A] {b : Board S V} {d : Dial S V}
    (hd : b.Tuned d) (hm : Vol m) (hx : hpOrth x p) (hk : Loads k) :
    Route (b.focus p) (b.move d x (icomp k (hpGet p)))
      (fun i => b.move d x (iconst S (k i))) := by
  simpa only [atPort_put] using hd.route_move (.get hm hx hk) hx
