module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Star
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Ribbon
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-! Price chops in a displayed Wheel film. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

open Epic.Crate Pillar
variable {n : ℕ} {K : Worth.Mask S} {j k t w : ℝ} {f : e.O.Fee}
variable {d : Bool} {u : e.P.O.Fee}

lemma coupon_small (v : e.Valid) (hj : 0 < j) (hf : f ∈ e.O.costs) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 j, ∀ K, SmallFee (e.coupon z.1 K z.2 f) := by
  filter_upwards [v.coupon_nonneg hj hf,tendsto_snd.eventually (le_mem_nhds hj)] with z h p K
  obtain ⟨c,b,a⟩ := v.coupon_bounded p hf z.1
  exact ⟨h K,c,b,a K⟩

lemma toll_small (v : e.Valid) (h : e.P.O.Valid u) : SmallFee (e.toll d u) :=
  ⟨v.toll_nonneg h d,v.toll_bounded h.mem d⟩

lemma link_small (hj : 0 ≤ j) (ht : 0 ≤ t) : SmallFee (Worth.link s K j t) := by
  have n := mul_nonneg hj ht
  exact ⟨fun x => by rw [Worth.link]; split; exact n; exact le_rfl,
    _,n,fun x => by rw [Worth.link]; split; exact le_rfl; exact n⟩

lemma end_small (v : e.Valid) (h : e.P.O.Valid u) (hj : 0 ≤ j) (ht : 0 ≤ t) :
    SmallFee (Worth.endpt e d u K j t) :=
  (toll_small v h).add (link_small hj ht)

lemma coupon_step (hf : SmallFee (e.coupon n K j f)) (hw : 0 ≤ w) :
    SmallFee (e.coupon n K j (addC f w)) ∧
      0 ⊔ eraseFee (e.coupon n K j (addC f w)) w = e.coupon n K j f := by
  constructor
  · apply SmallFee.mk
    · exact hf.nonneg.trans (Eagle.coupon_mono (fun _ => le_add_of_nonneg_right hw) _ _ _)
    obtain ⟨c,n,b⟩ := (hf.add (.const hw)).bound
    refine ⟨c,n,fun x => le_trans ?_ (b x)⟩
    exact le_sup_left.trans (congrFun (Eagle.coupon_shift hf.nonneg hw) x).le
  funext x
  rw [Pi.sup_apply,Pi.zero_apply,eraseFee,← sup_assoc,sup_idem]
  rw [← sub_self w,← sup_sub,sup_comm]
  exact (congrArg (· - w) (congrFun (Eagle.coupon_shift hf.nonneg hw) x)).trans
    (add_sub_cancel_right _ _)

lemma end_step (hu : 0 ≤ e.toll d u) (hj : 0 ≤ j) (jk : j ≤ k) (ht : 0 ≤ t) :
    e.toll d u ⊔ eraseFee (Worth.endpt e d u K k t) ((k-j)*t) =
      Worth.endpt e d u K j t := by
  funext x
  simp only [eraseFee,Worth.endpt,Pi.sup_apply,Pi.add_apply]
  rw [← sup_assoc,sup_eq_left.mpr (show 0 ≤ e.toll d u x from hu x)]
  unfold Worth.link
  split
  · rw [sub_mul,add_sub_assoc,sub_sub_cancel,sup_eq_right]
    exact le_add_of_nonneg_right (mul_nonneg hj ht)
  · rw [add_zero,sup_eq_left]
    exact sub_le_self _ (mul_nonneg (sub_nonneg.mpr jk) ht)

variable [Serre.Available.{0}]
variable (Q : Ministry.Floor r h e) (a : Client M)

abbrev slab := (window Q).dial.roll (voice r L a)

abbrev cut := (window Q).ballad a

abbrev head := BL.base (slab Q a)

/-- Wheel film at this speaker; same data as in `prism`. -/
abbrev lens (d : Bool) (u : e.P.O.Fee) : Film (Worth.Mask S) (slab Q a) where
  M := cut Q a (e.toll d u)
  L K j t := cut Q a (Worth.endpt e d u K j t)

abbrev deadline (n) (K) (j) (f) := cut Q a (e.coupon n K j f)

variable {Q a} {m : ℝ} (v : e.Valid) (z : (window Q).Famous a m)
include z

lemma coupon_ribbon (hf : SmallFee (e.coupon n K j f)) (hw : 0 < w) :
    Ribbon (head Q a) (deadline Q a n K j f) (deadline Q a n K j (addC f w)) w := by
  obtain ⟨h,e⟩ := coupon_step hf hw.le
  refine ⟨hw,z.below h,?_⟩
  have q := z.clip .zero h hw.le
  rw [e,z.ballad_zero] at q
  exact q.symm

lemma free_head (d) : (lens Q a d 0).M = head Q a := z.ballad_zero

omit z in
lemma lens_zero : (lens Q a d u).L K 0 t = (lens Q a d u).M := by
  have e : Worth.link s (Ω ⊓ K) 0 t = 0 := by
    funext x
    rw [Worth.link,zero_mul]
    split <;> rfl
  simp only [Worth.endpt,e,add_zero]

include v

lemma lens_clip (hu : e.P.O.Valid u) (hj : 0 ≤ j) (jk : j ≤ k) (ht : 0 ≤ t) :
    (lens Q a d u).M ⊓ shift ((lens Q a d u).L K k t) ((k-j)*t) =
      (lens Q a d u).L K j t := by
  have q := z.clip (toll_small (d := d) v hu)
    (end_small (K := K) (d := d) v hu (hj.trans jk) ht)
    (mul_nonneg (sub_nonneg.mpr jk) ht)
  rw [end_step (toll_small v hu).nonneg hj jk ht] at q
  exact q.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
