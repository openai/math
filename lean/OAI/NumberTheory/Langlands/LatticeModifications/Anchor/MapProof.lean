module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Episode.Payment
public import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.AnchorBoard
import OAI.NumberTheory.Langlands.LatticeModifications.Quota

/-!
# Anchor recovery given the wind law and roof

`Wind.anchor`, `Wind.recovery`. The hinge lets us read pressure at
this single price up to an arbitrarily small error by stacks from
one card. We transfer to the price-clip up to another small loss,
then apply length delay on each raw stack from width w to any
larger width W.

Both the payment on each array and the actual displacement
length (bill rank) are covered. Note the latter is also the
supremum read by arrays (`Episode.payment_upper`, `Episode.payment_lower`).


-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

namespace Anchor
open Filter
variable {a : S.QuakeShape}


variable {b : Banner l a} {K : Set S.clock.Color} {R : ℝ}

variable [GenericKit.{0}] [Serre.Available.{0}]
  {L : LabelKit} {A : RateAtlas L}
variable {n : Bower l a} {m : Mode n} {f : Fleet A p}
  {M j t : ℝ} {Ω : Plaque S}

open _root_.Topology
variable {c η w : ℝ} {D : Daylight S}

namespace Episode


variable (e : Episode I l a) (T : f.Round I) {β : Type} [Fintype β]

def Full (b : Banner l a) (Ω : Plaque S) (j c t η w : ℝ)
    (u : β → T.Slices e.r e.A) : Prop :=
  T.Valid e.r e.U e.A ∧
  e.Recovers (T.stage S) b Ω j c t η w u ∧
  ∀ (h : T.Valid e.r e.U e.A) (v : Viewport e.U), (∀ i, v.width i = 1) →
    e.HasBill T h v b t Ω j ∧
    rk (e.bill T h v b t Ω j) ≤ e.expect b Ω j t ∧
    ∀ᶠ i in e.U.f, ∀ W > w,
      (1 - w/W) * e.target b Ω j c t η (rk (e.bill T h v b t Ω j)) ≤
        e.stack (T.stage S) u W i / W

omit [GenericKit] [Serre.Available] in
private lemma calc_delay {ct w W d f p x y z a : ℝ}
    (pos : 0 < ct) (lt : w < W) (hw : 0 < w)
    (mono : y ≤ x)
    (fee : ct * d ≤ x-y + (f-p) + ct*a)
    (del : (1-w/W) * ((x-y)/ct) ≤ z) :
    (1-w/W) * max (d - (f-p)/ct - a) 0 ≤ z := by
  have h : 0 ≤ 1 - w/W := sub_nonneg.mpr
    ((div_lt_one (hw.trans lt)).mpr lt).le
  apply le_trans _ del
  refine mul_le_mul_of_nonneg_left
    (max_le ?_ (div_nonneg (sub_nonneg.mpr mono) pos.le)) h
  rw [le_div_iff₀ pos, sub_mul, sub_mul, div_mul_cancel₀ _ pos.ne']
  linarith

variable (u : β → T.Slices e.r e.A)

omit [Serre.Available] in
lemma guarantee (ct : 0 < c*t) (hw : 0 < w)
    (i : I) (pay : ℝ)
    (fee : c*t * (e.sigma * area Ω * e.fore b (j-c)) ≤
      e.stack (T.stage S) u w i - e.stack (T.stage S) u (w-c*t) i +
        (e.expect b Ω j t - pay) + c*t*(e.sigma * η))
    (W : ℝ) (lt : w < W) :
    (1-w/W) * e.target b Ω j c t η pay ≤ e.stack (T.stage S) u W i / W := by
  let entries := fun j => u j i
  let d := e.unit (T.stage S) i
  have pos : 0 < d := (e.c T).unit_pos i
  have cost h : e.stack (T.stage S) u h i = Anchor.stack Finset.univ entries h / d := rfl
  refine calc_delay ct lt hw ?_ fee ?_
  · rw [cost,cost]
    exact div_le_div_of_nonneg_right
      (Anchor.stack_mono _ _ (sub_lt_self w ct).le) pos.le
  · rw [cost,cost,cost,← sub_div, div_right_comm _ d, div_right_comm _ d, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (Anchor.stack_delay _ _ ct lt (hw.trans lt)) pos.le


lemma full (hc : 0 < c) (cj : c < j) (lt : j < b.j) (ht : 0 < t)
    (hw : 0 < w) (hη : 0 < η) [e.U.CI]
    (h : T.Valid e.r e.U e.A)
    (s : e.Cap b (T.stage S) h)
    (approx : ∀ v : Viewport e.U, (∀ i, v.width i = 1) →
      e.HasBill T h v b t Ω j ∧
      gap (e.bill T h v b t Ω j) (e.pile T v w u) ≤ e.sigma * (c*t*η/3))
    (rate : ∀ (v : Viewport e.U) i, ∃ r, ((e.c T).sound v).Rate (u i) r) :
    e.Full T b Ω j c t η w u := by
  have ct := mul_pos hc ht
  have pos : 0 < e.sigma * (c*t*η/3) := mul_pos e.sigma_pos (by positivity)
  have hj : j ∈ Set.Ioo 0 b.j := ⟨hc.trans cj,lt⟩
  have raw (v : Viewport e.U) (hv : ∀ i, v.width i = 1) :
      ∀ᶠ i in e.U.f, ∀ pay ≤ rk (e.bill T h v b t Ω j) + e.sigma * (c*t*η/3),
      ∀ W > w, (1-w/W) * e.target b Ω j c t η pay ≤ e.stack (T.stage S) u W i / W := by
    obtain ⟨g,err⟩ := approx v hv
    let x := clip (e.pile T v w u) ⊥ (c*t)
    have lim : Tendsto (fun i => e.stack (T.stage S) u w i -
        e.stack (T.stage S) u (w-c*t) i) e.U.f (𝓝 x) :=
      (e.c T).tendsto_increment Finset.univ hv (rate v) w ct.le
    filter_upwards [lim.eventually (lt_mem_nhds (sub_lt_self x pos))] with i hi
    intro pay bound
    refine e.guarantee T u ct hw i pay ?_
    have clip : clip (e.bill T h v b t Ω j) ⊥ (c*t) ≤ e.sigma * (c*t*η/3) + x :=
      (clip_triangle ..).trans (add_le_add ((clip_le ..).trans err) le_rfl)
    linarith only [s.increment hv hj ht g hc cj,clip,bound,hi]
  refine ⟨h,?_,?_⟩
  · let v := Viewport.one e.U
    have hv : ∀ i, v.width i = 1 := fun _ => rfl
    have g := (approx v hv).1
    intro k B ε hε
    filter_upwards [payment_upper hv g k B
        (lt_add_of_le_of_pos (s.paid_le hv hj ht g) hε),
      payment_upper hv g k B (lt_add_of_pos_right _ pos),
      raw v hv] with i bd bd' r
    intro L good
    exact ⟨(bd L good).le,r _ (bd' L good).le⟩
  intro _ v hv
  have g := (approx v hv).1
  exact ⟨g,s.paid_le hv hj ht g,
    (raw v hv).mono fun _ k => k _ (le_add_of_nonneg_right pos.le)⟩

end Episode


variable [VelocityKit.{0}] [HaveLocale] [BT.AptAPI.{0}]

theorem Wind.anchor (law : Wind f l) (hf : f.Rigorous) (roof : Roof f l D)
    (G : Finset (Subgroup l.J)) (hG : ∀ K ∈ G, IsCompact (K : Set l.J))
    (hb : b.Law K R) (hn : n.Supports b)
    (m : Mode n) (Ω : Plaque S) (M : ℝ)
    (hc : 0 < c) (cj : c < j) (lt : j < b.j) (ht : 0 < t) (hη : 0 < η) :
    ∃ w > c*t, ∃ k : Card b m Ω, k.Spacious G ∧
      ∀ {I} (e : Episode I l a) (h : e.Valid b K),
        e.Thru b K R D → e.total ≤ M →
        b.Timed m k.H e.U e.r.v →
        ∀ {ι} [Fintype ι] {s : ι → b.Stall e.r.v}, k.Play e.U s →
        ∀ (T : f.Round I) [∀ i, Subsingleton (Eval (T.C i))]
          (P : e.press T b), P.Offers e.U →
          e.Full T b Ω j c t η w (fun i => P.sale h.partition (k.plaint s i)) := by
  have op : b.Open K := ⟨hb.ne,hb.ordinary,hb.native,hb.compact.1⟩
  obtain ⟨r⟩ := law.rope hf op hn m M (hc.trans cj) lt ht Ω
  obtain ⟨k,rm,g⟩ := r.approximate G hG hf hn.root op ⟨hc.trans cj,lt⟩ ht
    (show 0 < c*t*η/3 by positivity)
  have hw := (mul_lt_mul_of_pos_right cj ht).trans r.thick
  refine ⟨r.w,hw,k,rm,?_⟩
  intro I e h thru total tim ι _ s play T _ P issues
  have := h.ci
  have book : e.Booked b K M := ⟨h.ci,h.valid,h.partition,h.same,h.color,total⟩
  have hT : T.Valid e.r e.U e.A :=
    book.valid.capsule_valid (fun i => hf.rankLaw (T.has i)) _ _
  have cap := roof hb e h thru T hT
  exact e.full T _ hc cj lt ht ((mul_pos hc ht).trans hw) hη hT cap
    (fun _ hv => g e book tim hv play T hT cap issues)
    (fun v i => ⟨_,e.sale_rate T hf issues h.partition (play.good i).toValid v⟩)

theorem Wind.recovery (law : Wind f l) (hf : f.Rigorous) (roof : Roof f l D) :
    Recovery f l D := by
  intro a b K R hb n hn m Ω G hG M _ _ _ _ hc cj lt ht hη
  obtain ⟨w,hw,k,rm,g⟩ := law.anchor hf roof G hG hb hn m Ω M hc cj lt ht hη
  refine ⟨w,hw,k,rm,?_⟩
  intro I e h thru total tim ι _ s play T _ P issues
  exact (g e h thru total tim play T P issues).2.1

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
