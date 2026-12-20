/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.WFlags.Rich
public import OAI.NumberTheory.RankCircuits.Rich.Metric
public import OAI.NumberTheory.RankCircuits.Rich.Stock

public import OAI.NumberTheory.RankCircuits.Assembly.Verso
public import OAI.NumberTheory.RankCircuits.Assembly.DuoGrade
public import OAI.NumberTheory.RankCircuits.SQ.Travel
public import OAI.NumberTheory.RankCircuits.Flags.GridCompact

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Pas Collision

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
    {V : C.Obj} {V' : HPrime → H.Obj}

set_option synthInstance.maxSize 4096

namespace Laminate

variable (a : w.Bundle V V') (q p : G.R) (s : Grain G)

def price (X F : V.Flag) := p * (X.d F)^2 - q * a.dg F

@[legal] lemma legal_price [C.Compact] : Legal (price a q p) := by
  have : Legal V' := a.legal_hot
  unfold price
  legal

variable [C.Compact]

lemma optimize {I : NSA.Obj} [Testable I] (x : I → V.Flag) (hx : Legal x) :
    ∃ best : ∀ _ : I, {F : V.Flag // F.On s},
      Legal best ∧ (0 ≤ q → ∀ i F, F.On s →
        price a q p (x i) (best i) ≤ price a q p (x i) F) := by
  have : Legal V' := a.legal_hot
  have : 0 ≤ max q 0 := le_max_right ..
  obtain ⟨best,k,t⟩ := (Flag.stocked_on (fun _ : I => V) (fun _ => s)).min
    (fun i F => price a (max q 0) p (x i) F.val) (by
      unfold price Flag.d Flag.finePt
      rich)
  exact ⟨best,k,fun n i F h => by simpa only [max_eq_left n] using t i ⟨F,h⟩⟩

@[no_expose] def choice (X : V.Flag) : {F : V.Flag // F.On s} :=
  (optimize a q p s (fun _ : fixed Unit => X) (by legal)).choose (std ())

def value (X : V.Flag) := price a q p X (choice a q p s X)

lemma value_le (n : 0 ≤ q) (X) {F : V.Flag} (h : F.On s) : value a q p s X ≤ price a q p X F :=
  (optimize a q p s (fun _ : fixed Unit => X) (by legal)).choose_spec.2 n (std ()) _ h

lemma legal_value_probe (n : 0 ≤ q) {I : NSA.Obj} [Testable I] (x : I → V.Flag) (hx : Legal x) :
    Legal (fun i => value a q p s (x i)) := by
  obtain ⟨best,k,t⟩ := optimize a q p s x hx
  have e : (fun i => value a q p s (x i)) =
      fun i => price a q p (x i) (best i) :=
    funext fun i => le_antisymm (value_le _ _ _ _ n _ (best i).2)
      (t n i _ (choice a q p s (x i)).2)
  rw [e]
  legal

lemma legal_value (n : 0 ≤ q) {I : NSA.Obj} (x : I → V.Flag) (hx : Legal x) :
    Legal (fun i => value a q p s (x i)) := by
  legal_intro J j hj
  apply plot_iff_legal.mpr
  exact legal_value_probe a q p s n (fun i => x (j i)) (by legal)

omit [C.Compact] in
lemma raw_square {X Y F : V.Flag} (r : Room g V)
    (h : Dark g X Y) (x : X.Fits g) (y : Y.Fits g) (f : F.Fits g) :
    X.d F ^ 2 =ₐ[G.res g.v] Y.d F ^ 2 := by
  have e (Z : V.Flag) : Z.d F ^ 2 = Z.nd F ^ 2 * V.dim := by
    rw [Flag.nd_sq, ←r.unit_eq, div_mul_cancel₀ _ V.volumeUnit_pos.ne']
  rw [e, e]
  have gap : X.nd F =ₐ[G.res g.v] Y.nd F := by
    rtrop only [h.nd r x y, X.abs_nd_sub Y F, r.small]
  have xm : X.nd F ≼ₐ[G.res g.v] 1 := by rtrop only [x.nd f, r.small]
  have dm : V.dim ≼ₐ[G.res g.v] 1 := by rtrop only [r.upper,r.small]
  rw [sq,sq]
  exact (gap.mul gap xm xm).mul (by trop) (by trop) dm

structure Ready (t : Roof G) (g : Scale) (q p : G.R) (s : Grain G) : Prop where
  le : g ≤ t.h
  q_ok : 0 ≤ q ∧ q ≼ₐ[G.res g.v] 1
  p_ok : 0 ≤ p ∧ p ≼ₐ[G.res g.v] 1
  mesh : g.Mod s.lo ∧ g.Mod s.hi


variable [w.Graded]
variable {q p s} (h : Ready t g q p s)
include h

lemma value_turn {X Y : V.Flag} (r : Room g V)
    (u : V.Aut) (bu : a.Budget g a u.hom 0)
    (k : Dark g (u • X) Y) (x : X.Fits g) (y : Y.Fits g) :
    value a q p s Y ≤ₐ[G.res g.v] value a q p s X := by
  let F := choice a q p s X
  have f := F.2.within.fits h.mesh.1 h.mesh.2
  refine (AlmostLE.of_le (value_le _ _ _ _ h.q_ok.1 _ (F.2.map u.cutMap))).trans ?_
  change price a q p Y (u.move F.val) ≤ₐ[_] price a q p X F.val
  unfold price
  obtain ⟨A,n,m,b⟩ := f.bound
  have dg := bu.dg_aut_lower b n m
  rw [mul_zero,add_zero] at dg
  have dg' := (show a.dg F.val ≤ₐ[G.res g.v] a.dg (u.move F.val)
    from by rtrop only [dg,r.small]).mul_left_nonneg h.q_ok.1 h.q_ok.2
  have sq := raw_square r k (x.map u.cutMap) y (f.map u.cutMap)
  change (u.move X).d (u.move F.val)^2 =ₐ[_] Y.d (u.move F.val)^2 at sq
  simp only [Flag.d_sq_pair, u.pair_move] at sq ⊢
  trop only [sq.mul_left h.p_ok.2,dg']


local notation "π" => G.res g.v

lemma value_prod (X Y : V.Flag) :
    value (a ×ᵥ a) q p s (X.prod Y) =ₐ[π]
      value a q p s X + value a q p s Y := by
  have lo := h.mesh.1.mono h.le
  have hi := h.mesh.2.mono h.le
  apply AlmostLE.antisymm
  · let F := choice a q p s X
    let T := choice a q p s Y
    refine (AlmostLE.of_le (value_le _ _ _ _ h.q_ok.1 _ (F.2.prod T.2))).trans ?_
    change _ ≤ₐ[_] price _ _ _ X F.val + price _ _ _ Y T.val
    unfold price
    have e : (X.prod Y).d (F.val.prod T.val)^2 = X.d F.val ^ 2 + Y.d T.val ^ 2 := by
      simp only [Flag.d_sq_pair, Flag.pair_prod]; ring
    rw [e, mul_add]
    have dg := a.dg_prod a (F.2.within.fits lo hi) (T.2.within.fits lo hi)
    have dg' : (a ×ᵥ a).dg (F.val.prod T.val) =ₐ[π] a.dg F.val + a.dg T.val :=
      by rtrop only [dg,h.le]
    have b := dg'.mul_left h.q_ok.2
    rw [mul_add] at b
    trop only [b]
  · let F := choice (a ×ᵥ a) q p s (X.prod Y)
    refine (AlmostLE.of_le (add_le_add (value_le _ _ _ _ h.q_ok.1 _ F.2.left)
      (value_le _ _ _ _ h.q_ok.1 _ F.2.right))).trans ?_
    change _ ≤ₐ[_] price _ _ _ _ F.val
    unfold price
    have e : X.d F.val.left ^ 2 + Y.d F.val.right ^ 2 ≤ (X.prod Y).d F.val ^ 2 := by
      simp only [Flag.d_sq_pair, Flag.pair_prod]
      have b := (X.prod Y).pair_left_right F.val
      rw [Flag.left_prod, Flag.right_prod] at b
      linarith only [b, F.val.pair_self_left_right]
    rw [sub_add_sub_comm, ←mul_add, ←mul_add]
    have dg := a.dg_left_right a (F.2.within.fits lo hi)
    have dg' : (a ×ᵥ a).dg F.val ≤ₐ[π] a.dg F.val.left + a.dg F.val.right :=
      by rtrop only [dg,h.le]
    trop only [mul_le_mul_of_nonneg_left e h.p_ok.1,
      dg'.mul_left_nonneg h.q_ok.1 h.q_ok.2]


variable {S : NSA.Obj.{0}} [HIdx S] [Testable S] [Nonempty S] {b : Board S V}

theorem value_pack {X : (S ⟶ᵢ S) → V.Flag} (book : Book g b X)
    (r : Venue g b)
    (free : ∀ P, zHt P = 0 → a.Budget g a (b.seat P) 0) (d) :
    value a q p s (X d) =ₐ[π]
      rexpect (HDist.unif S) (fun i => value a q p s (X (iconst S (d i)))) := by
  have c := r.seats.covers
  refine pack r.seats.log (legal_value a q p s h.q_ok.1 X book.reg) ?_ ?_ d
  · have l (σ : HPerm S) (d) :
        value a q p s (X (hrotate σ d)) ≤ₐ[π] value a q p s (X d) :=
      value_turn _ h r.toRoom _ (by rw [c.rot_hom]; exact free _ (zHt_rot _))
        (book.dark_rotate c σ d) (book.fits _) (book.fits _)
    intro σ d
    exact AlmostLE.antisymm (l σ d) (by
      simpa only [hrotate_symm] using l σ⁻¹ (hrotate σ d))
  · intro sw
    have mask (x) : a.Budget g a (b.mask x) 0 := free _ (zHt_mask _)
    have pay : (a ×ᵥ a).Budget g (a ×ᵥ a) (c.switchIso sw).hom 0 := by
      simpa only [add_zero] using!
        ((mask (toggle sw)).copair (mask sw)).pair ((mask sw).copair (mask (toggle sw)))
    have room : Room g (V ×ₕ V) :=
      ⟨r.small, by rw [dim_prod]; rtrop only [r.small,r.lower],
        by rw [dim_prod]; rtrop only [r.small,r.upper]⟩
    have l (d e) :
        value a q p s (X (hsplice sw d e)) + value a q p s (X (hsplice sw e d))
          ≤ₐ[π] value a q p s (X d) + value a q p s (X e) :=
      (value_prod a h _ _).symm.le.trans
        ((value_turn _ h room _ pay (book.dark_switch c sw d e)
          ((book.fits _).prod (book.fits _)) ((book.fits _).prod (book.fits _))).trans
            (value_prod a h _ _).le)
    intro d e
    exact AlmostLE.antisymm (l d e) (by
      simpa only [hsplice_twice] using l (hsplice sw d e) (hsplice sw e d))
