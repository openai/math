/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Book.Basic

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup.Bank

open Growth NSA Tally HX HX.Obj Square Square.Curve Correction
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck} {b : Bank k I}
theorem Apart.hit {S} (h : b.Apart S) {i} (hi : i ∈ S) {j} (hj : j ∈ S)
    {p} (x : k.Hit (b.s i) p) (y : k.Hit (b.s j) p) : i = j := by
  by_contra ne
  have sep := h hi hj ne
  unfold Hit at x y
  unfold Slot.Apart HB.Apart at sep
  generalize k.footprint p = F at *
  standardize with x y sep
  rw [Band.subset_iff] at x y
  exact F.lt.not_ge (sep.elim (fun l => x.2.trans (l.trans y.1)) fun l => y.2.trans (l.trans x.1))

variable {X Y : z.C.Obj} {X' Y' : HPrime → z.H.Obj}
    {a : z.curve.Bundle X X'} {d : z.curve.Bundle Y Y'}
    {f : X ⟶ₕ Y}

def reward (a : z.curve.Bundle X X') (d : z.curve.Bundle Y Y') (f : X ⟶ₕ Y)
    (U : X.Sub) (V : Y.Sub) (k : Setup z) (s : Slot) (p : k.Rix) :=
  if k.Hit s p then a.refund d f U V (k.prime p) else 0

variable (U : X.Sub) (V : Y.Sub)

@[legal] theorem legal_reward (s : Slot) : Legal (reward a d f U V k s) := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := d.legal_hot
  unfold reward
  legal

section

variable {s : Slot} {n : (k.port s).Sensor X'} {m : (k.port s).Sensor Y'}
  {g : (k.port s).Map (k.port s)}
  {M N : (k.screen s).Sub}

theorem compensate (h : Carries a n d m f g)
    (e : (Hom.block g).image M ≤ N) :
    ((k.port s).read a n (f.stop U V)).leak M
      + ((k.port s).read d m (f.pass U V)).leak N
    ≤ ((k.port s).read a n U).leak M
      + ((k.port s).read d m V).leak N + Scale.sum (reward a d f U V k s) := by
  let A := (k.port s).read a n U
  let D := (k.port s).read d m V
  have p : ((k.port s).read d m (f.pass U V)).leak ((Hom.block g).pass A D)
      ≤ Scale.sum (reward a d f U V k s) := by
    have : Legal X' := a.legal_hot
    have : Legal Y' := d.legal_hot
    have : Legal n := h.legal_left
    have : Legal m := h.legal_right
    have : Legal g := h.legal
    rw [h.pass_eq]
    focus_sum
    intro i
    unfold reward
    split
    · exact h.pass_peek U V i
    · rename_i miss
      have dim : ((k.port s).atPrime i).dim = 0 := k.miss_dim miss
      xrtrop only [dim]
  have t := (Hom.block g).leak_stop_pass A M D N
  rw [show (Hom.block g).stop M N = M from inf_eq_left.mpr (Hom.image_le.mp e),
      show (Hom.block g).pass M N = N from sup_eq_right.mpr e] at t
  cash only [Sub.leak_mono_left (h.stop U V) M,p,t,
    ((k.port s).read d m (f.pass U V)).leak_triangle ((Hom.block g).pass A D) N]

end

theorem reward_sum {S} (h : b.Apart S) :
    ∑ i ∈ S, Scale.sum (reward a d f U V k (b.s i))
    ≤ k.corr.credit a d f U V := by
  have : Legal X' := a.legal_hot
  have : Legal Y' := d.legal_hot
  unfold credit
  focus_sum +swap [Scale.sum (I := k.Rix)]
  intro p
  by_cases hit : ∃ i ∈ S, k.Hit (b.s i) p
  · obtain ⟨i,hi,x⟩ := hit
    rw [Finset.sum_eq_single_of_mem i hi]
    · unfold reward; rw [ite_eq_left x]; exact le_rfl
    · exact fun j hj ne => ite_eq_right fun y => ne (h.hit hj hi y x)
  · rw [Finset.sum_eq_zero fun i hi => show reward a d f U V k (b.s i) p = 0 from
      ite_eq_right fun x => hit ⟨_,hi,x⟩]
    exact a.refund_nonneg d f U V _

variable (b)

def fees (a : z.curve.Bundle X X') (n : ∀ i, (k.port (b.s i)).Sensor X')
    (M : b.Masks) (U : X.Sub) (i : I) :=
  ((k.port (b.s i)).read a (n i) U).leak (M i)

def utility (a : z.curve.Bundle X X') (n : ∀ i, (k.port (b.s i)).Sensor X')
    (M : b.Masks) (c : z.G.R) (U : X.Sub) :=
  a.d U + c * U.dim - ∑ i, b.fees a n M U i

variable {b} {S : Finset I} {M N : b.Masks}
    {n : ∀ i, (k.port (b.s i)).Sensor X'} {m : ∀ i, (k.port (b.s i)).Sensor Y'}
    {c e : z.G.R}

theorem fees_eq (h : b.Support S M) :
    (∑ i, b.fees a n M U i) = ∑ i ∈ S, b.fees a n M U i :=
  Eq.symm (Finset.sum_subset (Finset.subset_univ S) (by
    intro i _ hi; rw [fees,h.off hi, Sub.leak_top]))

theorem grade (l : b.Support S M) (r : b.Support S N) (tilt : c ≤ e)
    (morph : ∀ i ∈ S, ∃ g, Carries a (n i) d (m i) f g ∧ (Hom.block g).image (M i) ≤ N i)
    (bill : a.Budget k.J d f 0) (u : z.r.Mod (a.d U)) (v : z.r.Mod (d.d V)) :
    (b.utility a n M c U + b.utility d m N e V).val ≤ₐ[k.J.v]
      (b.utility a n M c (f.stop U V) + b.utility d m N e (f.pass U V)).val := by
  have tax :
      ∑ i ∈ S, b.fees a n M (f.stop U V) i +
        ∑ i ∈ S, b.fees d m N (f.pass U V) i
      ≤ ∑ i ∈ S, b.fees a n M U i +
        ∑ i ∈ S, b.fees d m N V i +
        ∑ i ∈ S, Scale.sum (reward a d f U V k (b.s i)) := by
    focus_sum +ae; intro i hi
    obtain ⟨_,h,g⟩ := morph i hi
    exact compensate U V h g
  have tilt_ok : c*U.dim + e*V.dim ≤ c*(f.stop U V).dim + e*(f.pass U V).dim := by
    cash only [f.dim_stop_pass U V,Sub.dim_mono (f.stop_le U V),tilt]
  unfold utility
  rw [fees_eq _ l, fees_eq _ r, fees_eq _ l, fees_eq _ r]
  xrtrop -triggers (tier := 0) only [tax, reward_sum (a := a) (d := d) (f := f) U V l.apart,
    k.corr.credit_le a d f U V, tilt_ok,
    a.grade_rebate d f U V u v (bill.afford (by trop)), bill]

theorem _root_.OAI.NumberTheory.RankCircuits.SQ.image_id {G : Scale} {κC : HX.Sig G} {C : HX G κC} {W : C.Obj} (M : W.Sub) :
    (Hom.id W).image M = M := by
  simpa only [Hom.pass, sup_bot_eq] using Hom.id_pass M ⊥

theorem pay_sort (h : b.Support S M) (le : M ≤ N) (tilt : c ≤ e)
    {P Q} (p : z.r.Mod (k.sky.d P)) (q : z.r.Mod (k.sky.d Q)) :
    (b.pay M c P + b.pay N e Q).val ≤ₐ[k.J.v]
      (b.pay M c (P ⊓ Q) + b.pay N e (P ⊔ Q)).val := by
  let sns := fun i => k.scope (b.s i)
  rw [← Hom.id_stop,← Hom.id_pass]
  refine grade (n := sns) (m := sns) _ _ h (h.mono le) tilt ?_
    ((k.sky.arrow_id).budget (by trop)) p q
  exact fun i _ => ⟨_,Carries.id _ (k.scope _), by rw [Port.identity,image_id]; exact le i⟩

theorem eval_grade (h : b.Support S M) (c)
    {U} (u : z.r.Mod ((z.sec k.W.v).d U)) {P} (p : z.r.Mod (k.sky.d P)) :
    (b.income M c U + b.pay M c P).val ≤ₐ[k.J.v]
      (b.income M c ((z.ev k.B k.W.v).stop U P) + b.pay M c ((z.ev k.B k.W.v).pass U P)).val :=
  grade (n := fun i => k.lensEye (b.s i) k.W.v) (m := fun i => k.scope (b.s i)) U P h h le_rfl
    (fun _ _ => ⟨_,k.carries_scope _ k.exp_width, by rw [Port.identity,image_id]⟩)
    ((z.slot_ev k.size_B k.exp_width (by change z.u.Mod k.len; trop)
      (by change _ ≤ₐ[z.u.v] k.len; trop)).coarsen (by trop)) u p

end OAI.NumberTheory.RankCircuits.SQ.Setup.Bank
