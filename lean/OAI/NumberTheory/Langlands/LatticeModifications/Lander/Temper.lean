module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Exchange
public import OAI.NumberTheory.Langlands.LatticeModifications.Vacuum
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.SlabBasic

/-!
# Heat transfer across a bounded exchange

Units themselves vary on each word; their ratios between economies
tend to the slot premiums, so the reported volume at each paying slot
is *divided* by its premium. Joint rows are sensitive to the changing
ratios, hence we also allow a little extra error, paid for by the rank
bound on their output. Dial uniformity uses only a common exchange
budget.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands
open Supply Vacuum Kiln Filter
open scoped Ac Topology

public abbrev net (p : ℕ → ℝ) (v : Volume) : Volume :=
  fun s w => v s w / p s

@[expose] public def temper (D : Dial) {B : ℝ} (b : 0 < B) : Dial where
  size := D.size
  size_pos := D.size_pos
  degree := D.degree
  coefBound := D.coefBound * B
  bound R := D.bound R * B
  bound_pos _ := mul_pos (D.bound_pos _) b
  tol R ε δ := D.tol R (ε/2/B) δ / B
  count R ε δ := D.count R (ε/2/B) δ
  tol_pos _ _ _ x _ y := div_pos (D.tol_pos _ _ _ x (by positivity) y) b

section

variable {N : Ac.{0}} [Tensor N] {X Y Z E : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable {G : Gadget N C} {e f : ℝ} {i : Band G X} {o : Screen G Z}
  {g : Mor (X ⊗ₒ E) (Z ⊗ₒ E)}

lemma plays (p : Plays i o g e) (l : e ≤ f) : Plays i o g f :=
  ⟨le_trans p.sends l, le_trans p.base l⟩

lemma side (p : Side i o g e) (l : e ≤ f) : Side i o g f :=
  ⟨plays p.toPlays l, le_trans p.shifts l, le_trans p.detects (by gcongr)⟩

lemma moves {r : Rail G X} {k} {m : Mor (X ⊗ₒ Y) Z}
    (h : Moves G r o k m e) (l : e ≤ f) : Moves G r o k m f := by
  obtain ⟨⟨_,x,p⟩,⟨_,y,q⟩⟩ := h
  exact ⟨⟨_,x,plays p.toPlays l, fun _ j => le_trans (p.shifts _ j) (by gcongr)⟩,
    ⟨_,y,plays q.toPlays l, fun _ j => le_trans (q.shifts _ j) l,
      fun _ j => le_trans (q.detects _ j) (by gcongr)⟩⟩

lemma hall {z} {m : Mor (X ⊗ₒ Y) Z} {P : G.c.Cut (Y ⊗ₒ E)}
    (h : G.SlimHall z m P e) (pos : 0 < z) (l : e ≤ f) :
    G.SlimHall z m P f :=
  fun _ d _ u _ v t => (h _ d _ u _ v t).trans (by gcongr)

end
namespace Exchange

variable {I : Type} {U : UFrame I} {T : Tray} {r q : I → RateCard} {B : ℝ} {p : ℕ → ℝ}
  {F : Face} {D : Dial} {A : I → Mirror.Gear} {m : ∀ i, Dust.Mill (A i).N Badge}
  {v : Volume} (h : Exchange U T q r p B)

structure Shields (B u v : ℝ) : Prop where
  fee {ε : ℝ} : 0 < ε → ε/2/B * u ≤ ε*v
  hit {ε t : ℝ} : 0 < ε → 0 < t → ε/2/B * (t*u) ≤ ε*(t*v)
  test {t z : ℝ} : 0 < t → 0 ≤ z → t*v*(z/B) ≤ t*u*z

include h

variable {s : ℕ} {X : Badges}

lemma shields (x : X ⊆ T.badges) :
    ∀ᶠ i in U.f, Shields B ((q i).unit X) ((r i).unit X) := by
  filter_upwards [h.costs x] with i g
  set u := (q i).unit X
  set v := (r i).unit X
  have up : 0 < u := (q i).unit_pos X
  have b := h.cash
  have fee {ε : ℝ} (p : 0 < ε) : ε/2/B * u ≤ ε*v := by
    apply le_trans (b := ε/B*u)
    · gcongr; exact half_le_self p.le
    rw [div_mul_eq_mul_div,mul_div_assoc]
    gcongr
    exact (div_le_iff₀' b).mpr g.1
  refine ⟨fee, ?_, ?_⟩
  · intro ε t p tp
    rw [mul_left_comm _ t,mul_left_comm ε t]
    exact mul_le_mul_of_nonneg_left (fee p) tp.le
  · intro t z tp zp
    rw [show t*v*(z/B) = t*(v/B)*z by ring]
    gcongr
    exact (div_le_iff₀' b).mpr g.2

lemma premium (x : (T.shelf F).Unary s X) : 0 < p s :=
  (inv_pos.mpr h.cash).trans (h.par x.sub x.slots).1.1

variable {δ : ℝ}

lemma mild (d : 0 < δ) : δ/2/B ≤ δ := by
  rw [div_le_iff₀ h.cash]
  exact (half_le_self d.le).trans (le_mul_of_one_le_right d.le h.one.le)

lemma slack (x : (T.shelf F).Unary s X) (d : 0 < δ) (z : ℝ) :
    ∀ᶠ i in U.f, ∀ t : ℝ, 0 < t →
      t*(r i).unit X * (z/p s - δ) ≤ t*(q i).unit X * (z - δ/2/B) := by
  obtain ⟨⟨b,_⟩,l⟩ := h.par x.sub x.slots
  have gap : p s * (z/p s - δ) < z - δ/2/B := by
    rw [mul_sub,mul_div_cancel₀ _ (h.premium x).ne', sub_lt_sub_iff_left]
    rw [div_eq_mul_inv (δ/2), mul_comm (δ/2)]
    exact mul_lt_mul_of_pos_of_nonneg' b (half_le_self d.le)
      (by positivity) (h.premium x).le
  filter_upwards [(l.mul_const _).eventually (gt_mem_nhds gap)] with i g t tp
  rw [div_mul_eq_mul_div, div_lt_iff₀' ((q i).unit_pos X)] at g
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left g.le tp.le

lemma ceiling (x : (T.shelf F).Unary s X) {e : I → ℝ} {z}
    (l : AtMost U (fun i => e i / (q i).unit X) z) :
    AtMost U (fun i => e i / (r i).unit X) (z/p s) := by
  intro δ d
  have b := h.cash
  filter_upwards [l (δ/2/B) (by positivity), h.slack x d (-z)] with i g k
  specialize k 1 one_pos
  rw [one_mul,one_mul,neg_div, ← neg_add', ← neg_add', mul_neg, mul_neg, neg_le_neg_iff] at k
  exact (div_le_iff₀' ((r i).unit_pos X)).mpr
    (((div_le_iff₀' ((q i).unit_pos X)).mp g).trans k)

variable {L : Face} {c : Dust.Cell Badge} {a g : ℝ}

lemma crystal (x : (T.shelf F).Fee s L c a g) (d : 0 < δ) :
    ∀ᶠ i in U.f, ∀ z > 0, ∀ H,
      Ice (A i).g (m i).b (curve v s L) c a g ((q i).unit c.A) z (δ/2/B) H →
      Ice (A i).g (m i).b (curve (net p v) s L) c a g ((r i).unit c.A) z δ H := by
  filter_upwards [h.slack x.base d (curve v s L a),
    h.slack x.base d (curve v s L a - curve v s L (a-c.G.card*g)), h.shields x.base.sub]
    with i k l f z zp H ic
  obtain ⟨_,t,pp,tp,n,r,start,band,w⟩ := ic
  refine ⟨_,t,pp,tp,n.trans (by gcongr; exact h.mild d),r,(k t tp).trans start,?_,?_⟩
  · specialize l t tp
    rw [sub_div] at l
    exact l.trans band
  intro j y
  obtain ⟨_,b,m⟩ := w j y
  exact ⟨_,b,moves m (f.hit d tp)⟩

variable (z : Steam U (T.shelf F) D q A m v)
include z

lemma coal (x : (T.shelf F).Fee s L c a g) {y} (yg : y ∈ c.G) (d : 0 < δ) :
    ∀ᶠ i in U.f,
      Coal (A i).g (m i).b (curve (net p v) s L) c y a g ((r i).unit c.A) δ := by
  have b := h.cash
  let P := curve v s L
  let e := (c.G.erase y).card*g
  filter_upwards [h.slack x.base d (P (a+g)), h.slack x.base d (P (a+g) - P a),
    h.slack x.base d (P (a+g) - P a - P (a+g-e) + P (a-e)), h.shields x.base.sub,
    z.coal x y yg (δ/2/B) (by positivity)] with i k l m f c
  obtain ⟨_,t,pp,tp,n,r,_,start,band,u,w⟩ := c
  refine ⟨_,t,pp,tp,n.trans (mul_le_mul_of_nonneg_right (h.mild d) (A i).g.pos.le),
    r,_,?_,?_,u,?_⟩
  · specialize l t tp
    rw [sub_div] at l
    exact l.trans start
  · specialize m t tp
    rw [add_div,sub_div,sub_div] at m
    exact m.trans band
  intro j y
  obtain ⟨_,n,l,m,p,s⟩ := w j y
  exact ⟨_,n,l,moves m (f.hit d tp),(k t tp).trans p,side s (f.hit d tp)⟩

lemma cloud {R ε : ℝ} (rp : 0 < R) (ep : 0 < ε)
    {n} {Y Z : Fin n → Badges} (x : (T.shelf F).Bank X Y Z) (up : UpTo R X)
    {t : ℝ} (tp : 0 ≤ t)
    (old : ∀ᶠ i in U.f, Slabs (A i).g (Cloud (A i) (m i).b (q i) X Y Z (ε/2/B) t)) :
    ∀ᶠ i in U.f, Slabs (A i).g (Cloud (A i) (m i).b (r i) X Y Z ε (t/B)) := by
  have b := h.cash
  set e := ε/2/B
  have pos : 0 < e := by unfold e; positivity
  obtain ⟨a,ap,debt⟩ : ∃ a : ℝ, 0 < a ∧ a*(D.bound R + e) = e := by
    have t := add_pos (D.bound_pos R) pos
    exact ⟨_,div_pos pos t, div_mul_cancel₀ _ t.ne'⟩
  have w : ∀ᶠ i in U.f, ∀ j,
      (r i).unit X / (n*(r i).unit (Y j)) ≤
      (1+a) * ((q i).unit X / (n*(q i).unit (Y j))) := by
    refine eventually_all.mpr fun j => ?_
    have t := h.spread x.total.sub (x.left j).sub (by rw [x.total.slots,(x.left j).slots])
    filter_upwards [t.eventually (gt_mem_nhds (lt_add_of_pos_right 1 ap))] with i l
    rw [div_mul_eq_div_div_swap, div_mul_eq_div_div_swap _ (n : ℝ), ← mul_div_assoc]
    gcongr
    exact (div_le_iff₀ (div_pos ((q i).unit_pos X) ((q i).unit_pos _))).mp l.le
  filter_upwards [old,h.costs x.total.sub,h.shields x.total.sub,w,
    z.bound rp (.inr x.total) up] with i slabs cost f weights bound
  obtain ⟨k,c,cp,eq,old⟩ := slabs
  refine ⟨k,c,cp,eq,?_⟩
  let G := (A i).g
  have ck : c ≤ G.W := by
    have p : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun l => G.pos.ne' (by simpa [l] using eq)
    exact eq.ge.trans' (le_mul_of_one_le_left cp.le (by exact_mod_cast p))
  intro E p P slim small D' d U u V v s
  specialize old E p P slim (fun j => le_trans (small j) (f.test cp tp)) D' d U u V v s
  set l := (q i).unit X
  set y := (r i).unit X
  have vb : G.thin c V ≤ c * (D.bound R * l) := by
    refine (G.thin_le cp.le ck V).trans (mul_le_mul_of_nonneg_left ?_ cp.le)
    rw [G.isRank.tensor,G.isRank.tensor,d,(show G.rank E = 1 from p),mul_one,mul_one]
    exact (div_le_iff₀ ((q i).unit_pos X)).mp bound
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left old (by positivity : 0 ≤ 1+a)).trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weights j) (G.thin_nonneg (u j))
  · change (1+a)*(G.thin c V + c*(e*l)) ≤ G.thin c V + c*(ε*y)
    have env : 2*e*l ≤ ε*y := by
      rw [show 2*e*l = ε*(l/B) by unfold e; ring]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀' b).mpr cost.1) ep.le
    calc
      _ = G.thin c V + (a*G.thin c V + (1+a)*c*(e*l)) := by ring
      _ ≤ G.thin c V + (a*(c*(D.bound R*l)) + (1+a)*c*(e*l)) := by gcongr
      _ = G.thin c V + c*((e + a*(D.bound R + e))*l) := by ring
      _ ≤ _ := by rw [debt, ← two_mul]; gcongr

public theorem heat : Steam U (T.shelf F) (temper D h.cash) r A m (net p v) := by
  have pos := h.cash
  constructor
  · exact fun x y => h.paid _ x _ y
  · intro s X x
    apply ((z.rank x).div (h.par x.sub x.slots).2 (h.premium x).ne').congr
    intro i
    exact div_div_div_cancel_right₀ ((q i).unit_pos X).ne' _ _
  · intro R X rp used up
    have sub : X ⊆ T.badges := by
      rcases used with ⟨s,x⟩|x
      · exact x.sub
      · exact x.sub
    filter_upwards [z.bound rp used up,h.costs sub] with i b f
    rw [div_le_iff₀ ((r i).unit_pos X)]
    refine ((div_le_iff₀ ((q i).unit_pos X)).mp b).trans ?_
    rw [temper]
    dsimp only
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left f.1 (D.bound_pos R).le
  · intro s L c a g x
    obtain ⟨k,hk,kb,n,l,lw⟩ := z.curve_law x
    have b := h.premium x.base
    refine ⟨k/p s,by positivity,?_,n,l,fun y yp => ?_⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right kb pos.le)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left ((inv_le_comm₀ b pos).mpr
        (h.par x.base.sub x.base.slots).1.1.le) hk
    · change curve v s L y / _ = _
      rw [lw _ yp, mul_div_right_comm]
  · intro _ _ _ x j l d
    simpa only [zero_div] using h.ceiling x (z.emit x j l d)
  · intro _ _ _ sq
    exact h.ceiling sq.ctx (z.cube sq)
  · intro s L c a g x δ d
    filter_upwards [z.ice x (δ/2/B) (by positivity), h.crystal (m:=m) (v:=v) x d]
      with i ic k
    exact k _ (A i).g.pos _ ic
  · exact fun x _ y _ d => h.coal z x y d
  · intro R ε b s L c a g X rp ep bp f x l ar u w δ d
    have e : 0 < ε/2/B := by positivity
    filter_upwards [z.frost rp e bp f x l ar u w (δ/2/B) (by positivity),
      h.shields f.base.sub, h.shields x.sub, h.crystal (m:=m) (v:=v) f d] with i slabs t y k
    obtain ⟨_,_,p,w,_,j,ic,test⟩ := slabs
    refine ⟨_,_,p,w,_,j,k _ p _ ic,fun _ a _ s l => hall (test _ a _ s (l.trans ?_)) p (y.fee ep)⟩
    exact t.test p (D.tol_pos _ _ _ rp e bp).le
  · intro R ε δ X Y rp ep dp x y dis l u b
    have e : 0 < ε/2/B := by positivity
    filter_upwards [z.trim rp e dp x y dis l u b,h.shields x.sub,h.shields y.sub]
      with i slabs t j
    obtain ⟨_,_,p,w,test⟩ := slabs
    refine ⟨_,_,p,w,fun _ a _ s l => hall (test _ a _ s (le_trans l ?_)) p (t.fee ep)⟩
    exact j.test p (D.tol_pos _ _ _ rp e dp).le
  · intro R ε δ rp ep dp n b X Y Z x up t o
    have e : 0 < ε/2/B := by positivity
    have test := z.bank rp e dp n b X Y Z x up
    rcases o with ⟨rfl,f⟩ | ⟨rfl,f⟩
    · simpa only [zero_div] using h.cloud z rp ep x up le_rfl (test 0 (.inl ⟨rfl,f⟩))
    · exact h.cloud z rp ep x up (D.tol_pos _ _ _ rp e dp).le (test _ (.inr ⟨rfl,f⟩))

end Exchange
end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
