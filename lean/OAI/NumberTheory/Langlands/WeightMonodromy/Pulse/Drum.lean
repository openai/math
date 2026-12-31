module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail.Layer
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Burst.Polar

/-!
# Bulk-chain scan

A drum is for making one row of a bulk segment. The child already
is a burst (the null burst, at target temperature zero, at a leaf).
It finances a reading on an auxiliary tape by a fully metered
difference tap. The tape is the **sum** of all drives; this packing
occurs even though the geometries of parent and child need not be
related.

Here we construct the polarities and gains using clean outputs, without
through-guard projections or padding. Those will be peelable add-ons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Chain Analysis.Langlands.Square NumberField

variable {X : ℝ} {W : Web} {K : GField} {T : Rail X}

structure Drum (W : Web) (K : GField) (T : Rail X) where
  base : ℕ
  j : ℕ
  hj : j ≤ T.m
  /-- layer count = child precision -/
  l : ℕ
  /-- tail width -/
  r : ℕ
  /-- additional digit budget -/
  e : ℕ
  /-- child -/
  x : Burst W K
  /-- child temperature -/
  h : ℝ
  hh : 0 ≤ h

namespace Drum

variable (d : Drum W K T)

def p (q : ℕ) := d.base + (T.m+1)*q

def head (q : ℕ) := d.p q + d.j

def mask : Set ℕ := {i | (i-d.base)%(T.m+1) = d.j}

def n := d.p d.l

def w := d.l + d.r + d.e

def diff (q : ℕ) (b : T.Row K) :=
  digits W.p d.w ((W.p : Ω → 𝓞 K)^q * (∑ j, b j) - d.x.out)

def pulse (q : ℕ) (a b : T.Row K) : Burst W K where
  deal := d.x.deal + heatTap W d.h (d.diff q b) (bill W K d.h d.w)
  out := (W.p : Ω → 𝓞 K)^(d.head q) * T.clean W d.n a b

lemma head_lt (q) : d.head q < d.p (q+1) := by
  rw [head,p,p,Nat.mul_add,Nat.mul_one,← Nat.add_assoc]
  exact Nat.add_lt_add_left (Nat.lt_succ_iff.mpr d.hj) _

lemma mem (q) : d.head q ∈ d.mask := by
  change (d.head q - d.base) % _ = _
  rw [head,p,add_assoc,Nat.add_sub_cancel_left,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_iff.mpr d.hj)]

lemma budget (q a b) :
    (d.pulse q a b).deal.budget = d.x.deal.budget + bill W K d.h d.w := rfl

lemma pool (q a b M) :
    (d.pulse q a b).deal.pool M ↔ d.x.deal.pool M ∧ Warm M d.h (d.diff q b) := .rfl

variable {d} [Calibrated W] {s t : Set ℕ} {a b : T.Row K} {q : ℕ} {H : ℝ}

lemma good (hx : d.x.Good s) (hin : T.Input W s a b) :
    (d.pulse q a b).Good s := by
  refine ⟨hx.good.add ?_, (hin.uses d.n).map ((W.p : 𝓞 K)^(d.head q) * ·)⟩
  have hd : Uses s (d.diff q b) :=
    ((hin.drive.uses_sum.map ((W.p : 𝓞 K)^q * ·)).map₂ hx.uses (· - ·)).map _
  have hg := (Beam.univ (W:=W) hd).heat_good .univ d.hh (log_range_le _)
  simpa [bill,Web.L,word_card,Real.log_pow] using hg

lemma clear : (d.pulse q a b).Clear H (d.head q) :=
  fun _ _ => (Warm.shifted_iff (Nat.add_zero _)).mpr Warm.none

/-- Terminal gain. -/
def net (d : Drum W K T) (loss : ℝ) :=
  - loss - bill W K d.h d.e - (1-∑ j, ω.real (T.D j)) * bill W K d.h d.r

lemma terminal {loss}
    (hx : d.x.Polar s d.h 0 d.l loss)
    (hst : s ⊆ t) (hb : Frost W (t \ s) T.D d.r b) :
    (d.pulse d.l 0 b).Inter t H d.n d.mask (d.p d.l) (d.net loss) := by
  have hg : (d.pulse d.l 0 b).Good t :=
    good (hx.good.mono hst) ⟨Packet.zero,hb.packet.mono Set.sdiff_subset⟩
  apply Burst.Inter.done hg (clear.through (Nat.le_add_right _ _))
  have haveGap : price W.δ (d.x.req d.h d.l) + (∑ j, ω.real (T.D j)) * bill W K d.h d.r ≤
      price W.δ ((d.pulse d.l 0 b).req H d.n) := by
    rw [← hb.worth d.hh]
    apply PriceAPI.decouple W.nonneg (hg.req ..) (hx.good.req ..)
      (Warm.usesCtx (hb.packet.uses_sum.map _)) disjoint_sdiff_self_right
    · intro M hM
      obtain ⟨hp,h⟩ := (pool ..).mp hM.1
      have le : d.l ≤ d.w := by unfold w; omega
      have he := (show Warm M d.h (digits W.p d.w _) from h).through le
      rw [map_sub] at he
      have hz := (Warm.shifted_iff (Nat.add_zero d.l)).mpr
          (Warm.none (m:=M) (H:=d.h) (x:= ∑ j, b j) (p:=W.p))
      exact ⟨hp, by simpa only [sub_sub_cancel] using hz.sub he⟩
    · intro M hM hot
      obtain ⟨-,h⟩ := (pool ..).mp hM.1
      apply (Warm.shifted_iff (i:=d.l) rfl).mp
      apply Warm.through _ (Nat.le_add_right _ d.e)
      rw [diff,map_sub] at h
      have hx' : Warm M d.h (digits W.p d.w d.x.out) := hot (hx.good.uses.map _) d.h
      simpa only [sub_add_cancel] using! h.add hx'
  have bnd := hx.bound
  rw [Burst.gain,bill_zero] at bnd
  rw [Burst.gain,budget]
  rw [show bill W K d.h d.w = bill W K d.h d.l + bill W K d.h d.r + bill W K d.h d.e by
    rw [w,bill_add,bill_add]]
  unfold net
  unfold n at haveGap
  linarith only [bnd,haveGap]

/-- Prepend one letter of a stack. -/
def cons (W : Web) (a u : T.Row K) : T.Row K :=
  fun j => a j + (W.p : Ω → 𝓞 K) * u j

variable {u v : T.Row K}

lemma input (hl : T.Input W (t \ s) a b) (hu : T.Input W s u v) (hst : s ⊆ t) :
    T.Input W t (cons W a u) (cons W b v) :=
  (hl.mono Set.sdiff_subset).add (Rail.Input.mono
    ⟨hu.anchor.map ((W.p : 𝓞 K) * ·),hu.drive.map ((W.p : 𝓞 K) * ·)⟩ hst)

omit [Calibrated W] in
lemma letter (j) :
    digits W.p 1 (cons W a u j) = digits W.p 1 (a j) := by
  have h := word_pow_zero K W.p (le_refl 1)
  rw [pow_one] at h
  have e : (W.p : Ω → Word K W.p 1) = 0 := funext (fun _ => h)
  rw [cons,map_add,map_mul,map_natCast,e,zero_mul,add_zero]

omit [Calibrated W] in
lemma diff_cons :
    d.diff q (cons W b v) = d.diff (q+1) v +
      digits W.p d.w ((W.p : Ω → 𝓞 K)^q * ∑ j, b j) := by
  simp only [diff,cons,pow_succ,Finset.sum_add_distrib,← Finset.mul_sum,← map_add]
  congr 1
  ring

lemma step (hl : T.Layer W (t \ s) a b) (hu : T.Input W s u v) (hst : s ⊆ t)
    (ht : Temp X W H)
    (hx : d.x.Good s)
    {g} (hi : (d.pulse (q+1) u v).Inter s H d.n d.mask (d.p (q+1)) g) :
    (d.pulse q (cons W a u) (cons W b v)).Inter t H d.n d.mask (d.p q)
      (credit X W K H 0 + g) := by
  have ha := input hl.toInput hu hst
  have hg := good (q:=q) (hx.mono hst) ha
  have hn : d.head q < d.n := (d.head_lt q).trans_le hi.le
  refine Game.Scan.start (Burst.Inter.active hn (d.mem q) hg clear
    ((hi.widen hst).start (d.head_lt q)) ?_) (Nat.le_add_right ..)
  intro z hz hc
  rw [add_sub_cancel_right,Burst.gain,Burst.gain,← add_sub_assoc,
    Burst.deal_add,Burst.deal_add,Deal.budget_add,Deal.budget_add,budget,budget]
  apply sub_le_sub_right
  refine (add_le_add (hl.base ht) le_rfl).trans ?_
  have hd : Disjoint (t \ s) (s ∪ tᶜ) :=
    disjoint_sdiff_self_left.union_right (disjoint_compl_right.mono_left Set.sdiff_subset)
  apply PriceAPI.decouple W.nonneg ((hg.merge hz).req ..) (Warm.usesCtx (hl.uses 1))
    ((hi.good.merge hz).req ..) hd
  · rintro M ⟨⟨-,hz'⟩,hw⟩
    have hlw := hw.through hn
    rw [Burst.out_add,map_add] at hlw
    have hw' := (Warm.shifted_iff (j:=1) (i:=d.head q) rfl).mp (hlw.left (hc M hz'))
    have he := hl.toInput.descend (M:=M) ha (show 1 ≤ d.n by omega)
      letter letter ht.pos.le
    apply Rail.warm_dig_clean.mp
    rw [map_sub] at he
    simpa only [sub_sub_cancel] using hw'.sub he
  · rintro M ⟨⟨hm,hz'⟩,hw⟩ hot
    obtain ⟨hx',hd'⟩ := (pool ..).mp hm
    rw [diff_cons] at hd'
    refine ⟨⟨(pool ..).mpr ⟨hx',hd'.left ?_⟩,hz'⟩,?_⟩
    · exact ((hot hl.drive.uses_sum d.h).map ((W.p : 𝓞 K)^q * ·)).map _
    have e := hu.strip (M:=M) ha
      (fun j => by rw [cons,add_sub_cancel_right]; exact hot (hl.anchor j).uses)
      (fun j => by rw [cons,add_sub_cancel_right]; exact hot (hl.drive j).uses)
      ht.pos.le d.n
    have gap : Warm M H ((d.pulse q (cons W a u) (cons W b v)).dig d.n -
        (d.pulse (q+1) u v).dig d.n) := by
      rw [Burst.dig,Burst.dig,pulse,pulse]
      rw [show d.head (q+1) = d.head q + (T.m+1) by unfold head p; ring]
      rw [pow_add,mul_assoc,← map_sub,← mul_sub,map_mul]
      rw [map_pow,map_natCast]
      exact e.map ((W.p : Word K W.p d.n)^(d.head q) * ·)
    rw [Burst.dig_add] at hw ⊢
    rw [add_comm] at hw ⊢
    simpa only [add_sub_assoc,sub_sub_cancel] using hw.sub gap

open Real hiding Angle

private def cap (W : Web) (z : ℝ) (k : ℕ) :=
  exp z * (2 * (W.p : ℝ)^k - 1)

private def Within (a : T.Row K) (r : ℝ) :=
  ∀ j w, SmallAt (a j w) r

omit [Calibrated W] in
private lemma Within.cons {z k} (ha : ∀ j, Fits (a j) z)
    (hu : Within u (cap W z k)) :
    Within (Drum.cons W a u) (cap W z (k+1)) := by
  intro j w
  apply ((ha j w).add ((SmallAt.natCast W.p).mul (hu j w))).mono
  have hp : (2 : ℝ) ≤ (W.p : ℕ) := by exact_mod_cast W.p.prop.two_le
  unfold cap; rw [pow_succ]
  linarith only [mul_le_mul_of_nonneg_left hp (exp_pos z).le]

omit [Calibrated W] in
private lemma Within.fits {z k} (ha : Within a (cap W z k)) (j) :
    Fits (a j) (k * W.L + z + 1) := by
  intro w
  apply (ha j w).mono
  rw [Web.L,exp_add,exp_add,exp_nat_mul,exp_log (Nat.cast_pos.mpr W.p.prop.pos)]
  unfold cap
  have g : 0 ≤ (W.p : ℝ)^k * exp z := by positivity
  linarith only [exp_pos z,mul_le_mul_of_nonneg_left (add_one_le_exp 1) g]

private lemma make (src : Source W K) (ht : Temp X W H)
    {loss} (hx : d.x.Polar s d.h 0 d.l loss)
    (hst : Space s t) {z} (rep : Reps K W.p 1 z) (tail : Reps K W.p d.r z)
    {k} (ek : q+k = d.l) :
    ∃ a b, T.Input W t a b ∧ Within a (cap W z k) ∧ Within b (cap W z k) ∧
      (d.pulse q a b).Inter t H d.n d.mask (d.p q) (k * credit X W K H 0 + d.net loss) := by
  induction k generalizing t q with
  | zero =>
    rw [Nat.add_zero] at ek
    rw [ek,Nat.cast_zero,zero_mul,zero_add,show cap W z 0 = exp z by unfold cap; ring]
    obtain ⟨f,hf,wf⟩ := tail
    obtain ⟨b,hb,wb⟩ := frost T.sep hst.inf f hf wf
    exact ⟨0,b,⟨Packet.zero,hb.packet.mono Set.sdiff_subset⟩,fun _ => Fits.zero, wb,
      terminal hx hst.st hb⟩
  | succ k ih =>
    obtain ⟨s',hs',hs't⟩ := hst.half
    obtain ⟨u,v,hu,wu,wv,hi⟩ := ih hs' (show q+1+k = d.l by omega)
    obtain ⟨a,b,hl,wa,wb⟩ := T.layer src hs't.inf rep
    rw [Nat.cast_succ,add_mul,one_mul,add_comm (_ * _),add_assoc]
    exact ⟨_,_,input hl.toInput hu hs't.st,wu.cons wa,wv.cons wb,
      step hl hu hs't.st ht (hx.good.mono hs'.st) hi⟩

end Drum

open Real hiding Angle

lemma bill_nonneg [Calibrated W] {H} (hH : 0 ≤ H) (n) :
    0 ≤ bill W K H n :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) W.L_pos.le)) (chi.nonneg W.nonneg hH)

private lemma Drum.net_le [Calibrated W] (d : Drum W K T) (loss H) :
    bill W K H d.l - scanCost X W K H d.h d.l d.r d.e loss ≤
      d.l * credit X W K H 0 + d.net loss := by
  have g : 1 - ∑ j, ω.real (T.D j) ≤ X⁻¹ ^ 100 := sub_le_comm.mp T.mass_drive.1
  have f := mul_le_mul_of_nonneg_right g (bill_nonneg (W:=W) (K:=K) d.hh d.r)
  unfold scanCost layerLoss credit net
  rw [sub_zero, bill]
  linarith only [f]

lemma Warm.unsplit {B : Bank} {M : Model B} {h w : ℝ} {y : Ω → 𝓞 K} {n}
    (hy : Warm M h (Pulse.digits W.p n y))
    (fy : Fits y w) (hw : w + 1 ≤ n * W.L) :
    Warm M h y := by
  refine hy.decode (fun a b => (fy a).red_sep (m:=modulus W.p n) (fy b) ?_)
  have g := exp_le_exp.mpr hw
  rw [Web.L,exp_add,exp_nat_mul,exp_log (Nat.cast_pos.mpr W.p.prop.pos)] at g
  change _ < (↑((W.p : ℕ)^n) : ℝ)
  rw [Nat.cast_pow,← mul_two]
  exact (mul_lt_mul_of_pos_left (by linarith [add_one_lt_exp (show (1:ℝ) ≠ 0 by simp)]) (exp_pos _)).trans_le g

lemma Rail.scan [Calibrated W] (T : Rail X)
    {s t : Set ℕ} {H h loss} {x : Burst W K} {l r e : ℕ}
    (src : Source W K) (ht : Temp X W H) (hh : 0 ≤ h)
    (hx : x.Polar s h 0 l loss)
    (hst : Space s t) {z w u : ℝ}
    (rep : Reps K W.p 1 z) (tail : Reps K W.p r z)
    (hw : l * W.L + z + 1 ≤ w)
    (cnt : T.n ≤ exp u) (fx : Fits x.out (w+u))
    (he : w + u + 2 ≤ ((l+r+e : ℕ):ℝ) * W.L)
    (base : ℕ) {j} (hj : j ≤ T.m)
    {n} (hn : n = base + (T.m+1)*l) :
    ∃ (a b : T.Row K) (y : Burst W K),
      T.Input W t a b ∧ (∀ j, Fits (a j) w) ∧ (∀ j, Fits (b j) w) ∧
      y.Inter t H n {d | (d-base)%(T.m+1) = j} base
        (bill W K H l - scanCost X W K H h l r e loss) ∧
      y.out = (W.p : Ω → 𝓞 K)^(base+j) * T.clean W n a b ∧
      ∀ i M, y.deal.ask i M →
        x.deal.ask i M ∧ Warm M h ((∑ j, b j) - x.out) := by
  subst n
  let d : Drum W K T := ⟨base,j,hj,l,r,e,x,h,hh⟩
  obtain ⟨a,b,hab,wa,wb,hi⟩ := d.make src ht hx hst rep tail (Nat.zero_add d.l)
  have fb j := (wb.fits j).mono hw
  have ep : d.p 0 = base := by simp [Drum.p,d]
  rw [ep] at hi
  refine ⟨a,b,d.pulse 0 a b,hab,fun j => (wa.fits j).mono hw,fb,hi.weaken (d.net_le ..),?_,?_⟩
  · change (W.p : Ω → 𝓞 K)^(d.head 0) * _ = _
    rw [Drum.head,ep]; rfl
  · intro i M hm
    have hd : Warm M h (d.diff 0 b) := hm.2
    rw [Drum.diff,pow_zero,one_mul] at hd
    exact ⟨hm.1,hd.unsplit ((Fits.sum (fun j _ => fb j) (by simpa using cnt)).sub fx)
      (show _ ≤ ((l+r+e : ℕ):ℝ)*W.L by linarith)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
