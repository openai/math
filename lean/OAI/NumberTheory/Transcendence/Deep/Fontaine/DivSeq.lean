module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Principal
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Principal divided-power characters and envelopes

We model truncated, completed envelopes uniformly at finite
or infinite length L, killed by p^N (N also allowed infinite).
`DivSeq` is the base map and divided powers of one element.
A `Target` is a suitable bounded, complete such object.
A `Model` is characterized by generation and a leading coefficient
condition. We show models are initial.

In the universality proof, we use a degree boundary chosen
divisible by a large power of p, enabling triangular elimination
(`seam`) even at infinite length.
-/

@[expose] public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

variable {A D E F : Type*} [CommRing A] [CommRing D] [CommRing E] [CommRing F]

structure DivSeq (z : A) (D : Type*) [CommRing D] where
  base : A →+* D
  g : ℕ → D
  zero : g 0 = 1
  one : g 1 = base z
  mul (i j : ℕ) : g i * g j = (i+j).choose i * g (i+j)

namespace DivSeq

variable {z : A} (d : DivSeq z D)

lemma step (i : ℕ) : d.base z * d.g i = ((i+1 : ℕ) : D) * d.g (i+1) := by
  rw [← d.one,d.mul,Nat.choose_one_right,Nat.add_comm 1]

lemma factorial (i : ℕ) : (i.factorial : D) * d.g i = d.base z ^ i := by
  induction i with
  | zero => simp [d.zero]
  | succ i ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,mul_comm _ (i.factorial : D),mul_assoc,
      ← d.step,mul_left_comm,ih,pow_succ']

def term (i : ℕ) (a : A) : D := d.base a * d.g i

lemma term_base (a : A) : d.term 0 a = d.base a := by simp [term,d.zero]

lemma term_one (i : ℕ) : d.term i 1 = d.g i := by simp [term]

lemma term_zero (i : ℕ) : d.term i 0 = 0 := by simp [term]

lemma term_add (i : ℕ) (a b : A) : d.term i (a+b) = d.term i a + d.term i b := by
  simp [term,add_mul]

lemma term_sub (i : ℕ) (a b : A) : d.term i (a-b) = d.term i a - d.term i b := by
  simp [term,sub_mul]

lemma term_neg (i : ℕ) (a : A) : d.term i (-a) = -d.term i a := by simp [term]

lemma term_step (i : ℕ) (a : A) :
    d.term i (z*a) = d.term (i+1) (((i+1 : ℕ) : A)*a) := by
  simp only [term,map_mul,map_natCast]
  rw [mul_comm _ (d.base a),mul_assoc,d.step,← mul_assoc,mul_comm (d.base a)]

lemma term_mul (i j : ℕ) (a b : A) :
    d.term i a * d.term j b = d.term (i+j) (a*b*(i+j).choose i) := by
  simp only [term,map_mul,map_natCast]
  rw [mul_mul_mul_comm,d.mul,← mul_assoc]

-- Convenient additive span, using intervals with prescribed lower index.

@[no_expose] def band (i : ℕ) (k : ℕ∞) : AddSubgroup D :=
  AddSubgroup.closure {x | ∃ j, i ≤ j ∧ (j : ℕ∞) < k ∧ ∃ a, d.term j a = x}

abbrev tail (i : ℕ) := d.band i ⊤

lemma term_band {i j : ℕ} {k : ℕ∞} (h : i ≤ j) (h' : (j : ℕ∞) < k) (a) :
    d.term j a ∈ d.band i k :=
  AddSubgroup.subset_closure ⟨j,h,h',a,rfl⟩

lemma term_tail (i : ℕ) (a) : d.term i a ∈ d.tail i :=
  d.term_band le_rfl (by simp) _

lemma band_mono {i j : ℕ} {k l : ℕ∞} (h : i ≤ j) (h' : k ≤ l) :
    d.band j k ≤ d.band i l := by
  apply AddSubgroup.closure_mono
  rintro _ ⟨m,hm,hm',a,rfl⟩
  exact ⟨m,h.trans hm,hm'.trans_le h',a,rfl⟩

lemma tail_anti : Antitone d.tail :=
  fun _ _ h => d.band_mono h le_rfl

lemma base_tail (a) : d.base a ∈ d.tail 0 := by
  rw [← d.term_base]; exact d.term_tail _ _

lemma g_tail (i) : d.g i ∈ d.tail i := by
  rw [← d.term_one]; exact d.term_tail _ _

private lemma band_rec {i : ℕ} {k : ℕ∞} {P : D → Prop}
    {x} (hx : x ∈ d.band i k) (zero : P 0)
    (term : ∀ j, i ≤ j → (j : ℕ∞) < k → ∀ a, P (d.term j a))
    (add : ∀ x y, x ∈ d.band i k → y ∈ d.band i k → P x → P y → P (x+y)) : P x := by
  suffices P x ∧ P (-x) from this.1
  induction hx using AddSubgroup.closure_induction with
  | zero => exact ⟨zero, by rwa [neg_zero]⟩
  | mem x hx =>
    obtain ⟨j,hj,hk,a,rfl⟩ := hx
    rw [← d.term_neg]
    exact ⟨term _ hj hk _,term _ hj hk _⟩
  | add x y hx hy ix iy =>
    rw [neg_add]
    exact ⟨add _ _ hx hy ix.1 iy.1, add _ _ (neg_mem hx) (neg_mem hy) ix.2 iy.2⟩
  | neg x _ ix => exact ⟨ix.2, by rw [neg_neg]; exact ix.1⟩

lemma band_induction {i : ℕ} {k : ℕ∞} {P : (x : D) → x ∈ d.band i k → Prop}
    (zero : P 0 (zero_mem _))
    (term : ∀ (j) (h : i ≤ j) (h' : (j : ℕ∞) < k) (a),
      P (d.term j a) (d.term_band h h' a))
    (add : ∀ x y hx hy, P x hx → P y hy → P (x+y) (add_mem hx hy))
    {x} (hx : x ∈ d.band i k) : P x hx := by
  exact d.band_rec (P := fun x => ∀ hx, P x hx) hx (fun _ => zero)
    (fun j h h' a _ => term j h h' a)
    (fun x y hx hy ix iy _ => add x y hx hy (ix hx) (iy hy)) hx

lemma band_zero {i : ℕ} {k : ℕ∞} (h : k ≤ i) {x} (hx : x ∈ d.band i k) :
    x = 0 := by
  induction hx using d.band_induction with
  | zero => rfl
  | term j hj hk => exact ((h.trans (ENat.natCast_le_natCast.mpr hj)).not_gt hk).elim
  | add _ _ _ _ hx hy => rw [hx,hy,add_zero]

lemma band_step {i : ℕ} {k : ℕ∞} {x} (hx : x ∈ d.band i k) :
    ∃ a, x - d.term i a ∈ d.band (i+1) k := by
  induction hx using d.band_induction with
  | zero => exact ⟨0, by rw [d.term_zero,sub_self]; exact zero_mem _⟩
  | term j hj hk a =>
    rcases eq_or_lt_of_le hj with rfl | h
    · exact ⟨a, by rw [sub_self]; exact zero_mem _⟩
    · exact ⟨0, by rw [d.term_zero,sub_zero]; exact d.term_band h hk a⟩
  | add _ _ _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨a+b, by rw [d.term_add,add_sub_add_comm]; exact add_mem ha hb⟩

lemma bound {i : ℕ} {x} (hx : x ∈ d.tail i) :
    ∃ k : ℕ, x ∈ d.band i k := by
  induction hx using d.band_induction with
  | zero => exact ⟨0,zero_mem _⟩
  | term j hj _ a => exact ⟨j+1,d.term_band hj (by exact_mod_cast Nat.lt_succ_self j) a⟩
  | add _ _ _ _ ix iy =>
    obtain ⟨a,ha⟩ := ix
    obtain ⟨b,hb⟩ := iy
    exact ⟨max a b,
      add_mem (d.band_mono le_rfl (ENat.natCast_le_natCast.mpr (le_max_left _ _)) ha)
        (d.band_mono le_rfl (ENat.natCast_le_natCast.mpr (le_max_right _ _)) hb)⟩

lemma mul_tail {i j : ℕ} {x y} (hx : x ∈ d.tail i) (hy : y ∈ d.tail j) :
    x*y ∈ d.tail (i+j) := by
  induction hx using d.band_induction with
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ hx hx' => rw [add_mul]; exact add_mem hx hx'
  | term k hk _ a =>
    induction hy using d.band_induction with
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ hy hy' => rw [mul_add]; exact add_mem hy hy'
    | term l hl _ b =>
      rw [term_mul]
      exact d.tail_anti (Nat.add_le_add hk hl) (d.term_tail _ _)

def map (f : D →+* E) : DivSeq z E where
  base := f.comp d.base
  g i := f (d.g i)
  zero := by rw [d.zero,map_one]
  one := by rw [d.one]; rfl
  mul i j := by rw [← map_mul,d.mul,map_mul,map_natCast]

def prod (e : DivSeq z E) : DivSeq z (D × E) where
  base := d.base.prod e.base
  g i := (d.g i,e.g i)
  zero := by rw [d.zero,e.zero]; rfl
  one := by rw [d.one,e.one]; rfl
  mul i j := Prod.ext (d.mul _ _) (e.mul _ _)

structure Sends (e : DivSeq z E) (f : D →+* E) : Prop where
  base (a) : f (d.base a) = e.base a
  g (i) : f (d.g i) = e.g i

lemma sendsMap (f : D →+* E) : d.Sends (d.map f) f :=
  ⟨fun _ => rfl,fun _ => rfl⟩

lemma sendsFst (e : DivSeq z E) : (d.prod e).Sends d (RingHom.fst ..) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

lemma sendsSnd (e : DivSeq z E) : (d.prod e).Sends e (RingHom.snd ..) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

@[no_expose] def near (p i n : ℕ) : AddSubgroup D :=
  d.tail i ⊔ (Ideal.span {(p : D)^n}).toAddSubgroup

@[no_expose] def closed (p i : ℕ) : AddSubgroup D :=
  ⨅ n, d.near p i n

variable {p i j n : ℕ}

lemma mem_closed {x} : x ∈ d.closed p i ↔ ∀ n, x ∈ d.near p i n :=
  AddSubgroup.mem_iInf

lemma mem_near {x} :
    x ∈ d.near p i n ↔ ∃ y ∈ d.tail i, (p : D)^n ∣ x-y := by
  rw [near,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by rw [add_sub_cancel_left]; exact Ideal.mem_span_singleton.mp hz⟩
  · rintro ⟨y,hy,h⟩
    exact ⟨y,hy,x-y,Ideal.mem_span_singleton.mpr h,add_sub_cancel _ _⟩

lemma tail_near (p i n) : d.tail i ≤ d.near p i n :=
  le_sup_left

lemma dvd_near {x} (i) (hx : (p : D)^n ∣ x) : x ∈ d.near p i n :=
  d.mem_near.mpr ⟨0,zero_mem _,by rwa [sub_zero]⟩

lemma near_of {x y} (hy : y ∈ d.near p i n) (h : (p : D)^n ∣ x-y) :
    x ∈ d.near p i n := by
  rw [← sub_add_cancel x y]
  exact add_mem (d.dvd_near i h) hy

lemma near_mono {m} (p) (h : i ≤ j) (h' : m ≤ n) :
    d.near p j n ≤ d.near p i m := by
  intro x hx
  obtain ⟨y,hy,e⟩ := d.mem_near.mp hx
  exact d.mem_near.mpr ⟨y,d.tail_anti h hy,(pow_dvd_pow _ h').trans e⟩

lemma near_mul {x y} (hx : x ∈ d.near p i n) (hy : y ∈ d.near p j n) :
    x*y ∈ d.near p (i+j) n := by
  obtain ⟨a,ha,h⟩ := d.mem_near.mp hx
  obtain ⟨b,hb,k⟩ := d.mem_near.mp hy
  exact d.mem_near.mpr ⟨_,d.mul_tail ha hb,AdicOf.mul_dvd h k⟩

lemma near_one (p n) : (1 : D) ∈ d.near p 0 n := by
  rw [← d.zero]; exact d.tail_near _ _ _ (d.g_tail _)

lemma term_congr {a b} (h : (p : A)^n ∣ a-b) (i) :
    (p : D)^n ∣ d.term i a - d.term i b := by
  rw [← term_sub,term]
  have := map_dvd d.base h
  rw [map_pow,map_natCast] at this
  exact dvd_mul_of_dvd_left this _

lemma term_near {a} (i) (h : ∃ b, (p : A)^n ∣ a - z*b) :
    d.term i a ∈ d.near p (i+1) n := by
  obtain ⟨b,h⟩ := h
  exact d.mem_near.mpr ⟨d.term i (z*b), by rw [term_step]; exact d.term_tail _ _,
    d.term_congr h i⟩

lemma near_step {x} (hx : x ∈ d.near p i n) :
    ∃ a, x - d.term i a ∈ d.near p (i+1) n := by
  obtain ⟨y,hy,h⟩ := d.mem_near.mp hx
  obtain ⟨a,ha⟩ := d.band_step hy
  exact ⟨a,d.mem_near.mpr ⟨_,ha,by simpa⟩⟩

lemma tail_closed (p i) : d.tail i ≤ d.closed p i :=
  le_iInf (d.tail_near p i)

lemma closed_near (p i n) : d.closed p i ≤ d.near p i n :=
  iInf_le _ n

lemma closed_anti (p) : Antitone (d.closed p) :=
  fun _ _ h => iInf_mono fun _ => d.near_mono p h le_rfl

lemma closed_mul {x y} (hx : x ∈ d.closed p i) (hy : y ∈ d.closed p j) :
    x*y ∈ d.closed p (i+j) :=
  d.mem_closed.mpr fun n => d.near_mul (d.mem_closed.mp hx n) (d.mem_closed.mp hy n)

lemma map_pdvd (f : D →+* E) {x} (h : (p : D)^n ∣ x) :
    (p : E)^n ∣ f x := by
  simpa only [_root_.map_pow,map_natCast] using map_dvd f h

lemma map_congr (f : D →+* E) {x y} (h : (p : D)^n ∣ x-y) :
    (p : E)^n ∣ f x - f y := by
  rw [← map_sub]; exact map_pdvd f h

namespace Sends

variable {d} {e : DivSeq z E} {f : D →+* E}

lemma term (h : d.Sends e f) (i a) : f (d.term i a) = e.term i a := by
  rw [DivSeq.term,map_mul,h.base,h.g]; rfl

lemma comp {e' : DivSeq z F} {g : E →+* F}
    (h : e.Sends e' g) (k : d.Sends e f) : d.Sends e' (g.comp f) where
  base a := by rw [RingHom.comp_apply,k.base,h.base]
  g i := by rw [RingHom.comp_apply,k.g,h.g]

lemma tail (h : d.Sends e f) {x} (hx : x ∈ d.tail i) :
    f x ∈ e.tail i := by
  induction hx using d.band_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | term _ hj _ _ => rw [h.term]; exact e.tail_anti hj (e.term_tail _ _)

lemma near (h : d.Sends e f) {x} (hx : x ∈ d.near p i n) :
    f x ∈ e.near p i n := by
  obtain ⟨y,hy,k⟩ := d.mem_near.mp hx
  exact e.mem_near.mpr ⟨_,h.tail hy,map_congr f k⟩

lemma closed (h : d.Sends e f) {x} (hx : x ∈ d.closed p i) :
    f x ∈ e.closed p i :=
  e.mem_closed.mpr fun n => h.near (d.mem_closed.mp hx n)

lemma lift_tail (h : d.Sends e f) {x} (hx : x ∈ e.tail i) :
    ∃ y ∈ d.tail i, f y = x := by
  induction hx using e.band_induction with
  | zero => exact ⟨0,zero_mem _,map_zero _⟩
  | term _ hj _ _ => exact ⟨_,d.tail_anti hj (d.term_tail _ _),h.term _ _⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact ⟨_,add_mem hx hy,map_add _ _ _⟩

lemma approx (h : d.Sends e f) {x} (hx : x ∈ e.near p i n) :
    ∃ y ∈ d.tail i, (p : E)^n ∣ x - f y := by
  obtain ⟨y,hy,k⟩ := e.mem_near.mp hx
  obtain ⟨a,ha,rfl⟩ := h.lift_tail hy
  exact ⟨_,ha,k⟩

end Sends

/-! Truncated envelopes -/

structure Target (p : ℕ) (L N : ℕ∞) : Prop where
  whole : Whole (p : D)
  vanish : ∀ {i : ℕ}, L ≤ i → d.g i = 0
  killed : ∀ {n : ℕ}, N ≤ n → (p : D)^n = 0

structure Model (p : ℕ) (L N : ℕ∞) : Prop extends d.Target p L N where
  pos : 0 < p
  complete : Whole (p : A)
  strict : PA.Strict (p : A) z
  dense (x) : x ∈ d.closed p 0
  lead : ∀ {i n : ℕ} {a : A}, (i : ℕ∞) < L → (n : ℕ∞) ≤ N →
    d.term i a ∈ d.near p (i+1) n → ∃ b, (p : A)^n ∣ a - z*b

variable {d} {L N : ℕ∞}

namespace Target

lemma weaken (h : d.Target p L N) {L' N'} (hl : L ≤ L') (hn : N ≤ N') :
    d.Target p L' N' :=
  ⟨h.whole,fun hi => h.vanish (hl.trans hi),fun hi => h.killed (hn.trans hi)⟩

lemma term_vanish (h : d.Target p L N) (hi : L ≤ i) (a) : d.term i a = 0 := by
  rw [term,h.vanish hi,mul_zero]

lemma tail_vanish (h : d.Target p L N) (hi : L ≤ i) {x} (hx : x ∈ d.tail i) :
    x = 0 := by
  induction hx using d.band_induction with
  | zero => rfl
  | term _ hj _ _ => exact h.term_vanish (hi.trans (ENat.natCast_le_natCast.mpr hj)) _
  | add _ _ _ _ hx hy => rw [hx,hy,add_zero]

lemma near_vanish (h : d.Target p L N) (hi : L ≤ i) {x} (hx : x ∈ d.near p i n) :
    (p : D)^n ∣ x := by
  obtain ⟨y,hy,k⟩ := d.mem_near.mp hx
  rwa [h.tail_vanish hi hy,sub_zero] at k

lemma closed_vanish (h : d.Target p L N) (hi : L ≤ i) {x} (hx : x ∈ d.closed p i) :
    x = 0 :=
  h.whole.sep fun n => h.near_vanish hi (d.mem_closed.mp hx n)

lemma tail_eq_near (h : d.Target p L N) (hn : N ≤ n) (i) :
    d.tail i = d.near p i n := by
  refine le_antisymm (d.tail_near ..) (fun x hx => ?_)
  obtain ⟨y,hy,k⟩ := d.mem_near.mp hx
  rw [h.killed hn,zero_dvd_iff,sub_eq_zero] at k
  exact k ▸ hy

lemma tail_eq_closed (h : d.Target p L N) (hn : N ≤ n) (i) :
    d.tail i = d.closed p i :=
  le_antisymm (d.tail_closed ..) (by rw [h.tail_eq_near hn]; exact d.closed_near ..)

lemma cap (h : d.Target p L N) (n : ℕ) :
    ∃ m ≤ n, (m : ℕ∞) ≤ N ∧ (p : D)^m = (p : D)^n := by
  rcases le_total (n : ℕ∞) N with le | le
  · exact ⟨n,le_rfl,le,rfl⟩
  cases N using ENat.recTopCoe with
  | top => simp at le
  | coe m =>
    exact ⟨m,ENat.natCast_le_natCast.mp le,le_rfl,(h.killed le_rfl).trans (h.killed le).symm⟩

end Target

private lemma band_shift {k : ℕ} (hi : i < k) (hk : p^n ∣ k)
    (d : DivSeq z D) (b : A) :
    ∃ y ∈ d.band (i+1) k, (p : D)^n ∣ d.term i (z*b) - y := by
  rw [term_step]
  rcases eq_or_lt_of_le (show i+1 ≤ k from hi) with h|h
  · refine ⟨0,zero_mem _,?_⟩
    have ha : (p : D)^n ∣ (k : D) := by
      simpa only [Nat.cast_pow] using (Nat.cast_dvd_cast (α := D) hk)
    rw [sub_zero,h,term,map_mul,map_natCast]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ha _) _
  · exact ⟨_,d.term_band le_rfl (ENat.natCast_lt_natCast.mpr h) (((i+1 : ℕ) : A)*b),by simp⟩

namespace Model

variable {e : DivSeq z E}

/-- Triangular elimination to a boundary divisible by p^n.
A relation through that boundary holds universally mod p^n. -/
lemma seam (h : d.Model p L N) {f : E →+* D}
    (hf : e.Sends d f)
    (vanish : ∀ (i : ℕ), L ≤ i → e.g i = 0)
    (hn : (n : ℕ∞) ≤ N)
    {k : ℕ} (hi : i ≤ k) (hk : p^n ∣ k)
    {x} (hx : x ∈ e.band i k) (hx' : f x ∈ d.near p k n) :
    (p : E)^n ∣ x := by
  induction hi using Nat.decreasingInduction generalizing x with
  | self => rw [e.band_zero le_rfl hx]; exact dvd_zero _
  | of_succ i hi ih =>
    obtain ⟨a,ha⟩ := e.band_step hx
    rcases le_or_gt L i with hv | hl
    · rw [term,vanish _ hv,mul_zero,sub_zero] at ha
      exact ih ha hx'
    have hfa := d.tail_near p (i+1) n (hf.tail (e.band_mono le_rfl le_top ha))
    rw [map_sub,hf.term] at hfa
    obtain ⟨b,hb⟩ := h.lead hl hn (show d.term i a ∈ _ from by
      simpa using sub_mem (d.near_mono p (show i+1 ≤ k from hi) le_rfl hx') hfa)
    obtain ⟨y,hy,hy'⟩ := band_shift hi hk e b
    have cong : (p : E)^n ∣ x - (x - e.term i a + y) := by
      rw [← sub_sub,sub_sub_cancel]
      exact PA.tri (e.term_congr hb i) hy'
    have hd := ih (add_mem ha hy) (d.near_of hx' (PA.rev (map_congr f cong)))
    simpa using dvd_add cong hd

lemma through_tail (h : d.Model p L N) {f : E →+* D}
    (hf : e.Sends d f)
    (vanish : ∀ (i : ℕ), L ≤ i → e.g i = 0)
    (hn : (n : ℕ∞) ≤ N)
    {x} (hx : x ∈ e.tail 0) (hx' : ∀ k, f x ∈ d.near p k n) :
    (p : E)^n ∣ x := by
  obtain ⟨m,hm⟩ := e.bound hx
  have le : m ≤ m*p^n := Nat.le_mul_of_pos_right m (pow_pos h.pos _)
  exact h.seam hf vanish hn (Nat.zero_le _) (dvd_mul_left _ _)
    (e.band_mono le_rfl (ENat.natCast_le_natCast.mpr le) hm) (hx' _)

lemma sep_near (h : d.Model p L N) {x} (hx : ∀ i, x ∈ d.near p i n) :
    (p : D)^n ∣ x := by
  obtain ⟨m,le,hn,eq⟩ := h.cap n
  have hx' (i) := d.near_mono p le_rfl le (hx i)
  obtain ⟨y,hy,c⟩ := d.mem_near.mp (hx' 0)
  have self : d.Sends d (RingHom.id _) := ⟨fun _ => rfl,fun _ => rfl⟩
  have := h.through_tail self (fun _ => h.vanish) hn hy (fun i => d.near_of (hx' i) (PA.rev c))
  rw [← eq]
  simpa using dvd_add c this

lemma sep (h : d.Model p L N) {x} (hx : ∀ i, x ∈ d.closed p i) : x = 0 :=
  h.whole.sep fun n => h.sep_near fun i => d.mem_closed.mp (hx i) n

private lemma prod_through (h : d.Model p L N) (k : e.Target p L N)
    {x} (hx : x ∈ (d.prod e).tail 0) (hx' : (p : D)^n ∣ x.1) :
    (p : E)^n ∣ x.2 := by
  obtain ⟨m,le,hn,eq⟩ := k.cap n
  have hd := h.through_tail (d.sendsFst e)
    (fun i hi => Prod.ext (h.vanish hi) (k.vanish hi)) hn hx
    (fun i => d.dvd_near i ((pow_dvd_pow _ le).trans hx'))
  rw [← eq]
  exact map_pdvd (RingHom.snd ..) hd

private lemma prod_congr (x y : D × E)
    (h : (p : D)^n ∣ x.1-y.1) (k : (p : E)^n ∣ x.2-y.2) :
    (p : D × E)^n ∣ x-y := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨(a,b), Prod.ext ?_ ?_⟩
  · simpa
  · simpa

private lemma lift_graph (h : d.Model p L N) (k : e.Target p L N)
    (x : D) :
    ∃ y : E, (x,y) ∈ (d.prod e).closed p 0 := by
  have hx (n) : ∃ a ∈ (d.prod e).tail 0, (p : D)^n ∣ x - a.1 :=
    (d.sendsFst e).approx (d.mem_closed.mp (h.dense x) n)
  choose a ha hc using hx
  obtain ⟨y,hy⟩ := k.whole.complete (fun n => (a n).2) fun n =>
    prod_through h k (sub_mem (ha _) (ha _))
      (PA.tri (PA.rev ((pow_dvd_pow _ (Nat.le_succ n)).trans (hc _))) (hc n))
  exact ⟨y,(d.prod e).mem_closed.mpr fun n =>
    (d.prod e).mem_near.mpr ⟨_,ha n,prod_congr _ _ (hc n) (hy n)⟩⟩

private lemma uniq_graph (h : d.Model p L N) (k : e.Target p L N)
    {x y y'} (hy : (x,y) ∈ (d.prod e).closed p 0) (hy' : (x,y') ∈ (d.prod e).closed p 0) :
    y = y' := by
  apply k.whole.eq
  intro n
  obtain ⟨a,ha,c⟩ := (d.prod e).mem_near.mp
    ((d.prod e).mem_closed.mp (sub_mem hy hy') n)
  have hd : (p : D)^n ∣ a.1 := by
    have hc : (p : D)^n ∣ x-x-a.1 := map_pdvd (RingHom.fst ..) c
    simpa using hc
  have he : (p : E)^n ∣ y-y'-a.2 := map_pdvd (RingHom.snd ..) c
  simpa using dvd_add he (prod_through h k ha hd)

/-- The universal property. -/
lemma exists_lift (h : d.Model p L N) (k : e.Target p L N) :
    ∃ f, d.Sends e f := by
  choose f hf using lift_graph h k
  have b a : f (d.base a) = e.base a :=
    uniq_graph h k (hf _) ((d.prod e).tail_closed _ _ ((d.prod e).base_tail a))
  let g : D →+* E :=
    { toFun := f
      map_one' := by simpa using b 1
      map_zero' := by simpa using b 0
      map_add' := fun x y => uniq_graph h k (hf _) (show (x,f x) + (y,f y) ∈ _ from add_mem (hf x) (hf y))
      map_mul' := fun x y => uniq_graph h k (hf _) (by
        have hm := (d.prod e).closed_mul (hf x) (hf y)
        rw [zero_add] at hm
        exact hm) }
  exact ⟨g,b, fun i => uniq_graph h k (hf _) ((d.prod e).tail_closed _ _
    ((d.prod e).tail_anti (Nat.zero_le i) ((d.prod e).g_tail i)))⟩

lemma ext (h : d.Model p L N) (k : Whole (p : E)) {f g : D →+* E}
    (hb : ∀ a, f (d.base a) = g (d.base a)) (hg : ∀ i, f (d.g i) = g (d.g i)) (x) :
    f x = g x := by
  apply k.eq
  intro n
  obtain ⟨y,hy,c⟩ := d.mem_near.mp (d.mem_closed.mp (h.dense x) n)
  have e : f y = g y := by
    clear c
    induction hy using d.band_induction with
    | zero => simp
    | term i _ _ a => rw [term,map_mul,map_mul,hb,hg]
    | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
  exact PA.tri (map_congr f c) (by rw [e]; exact map_congr g (PA.rev c))

lemma unique (h : d.Model p L N) (k : Whole (p : E)) {f g : D →+* E}
    (hf : d.Sends e f) (hg : d.Sends e g) (x) : f x = g x :=
  h.ext k (by intro; rw [hf.base,hg.base]) (by intro; rw [hf.g,hg.g]) x

/-! Exactness properties -/

lemma near_zero (h : d.Model p L N) (x) (n) : x ∈ d.near p 0 n :=
  d.mem_closed.mp (h.dense x) n

lemma closed_left (h : d.Model p L N) (a) {x} (hx : x ∈ d.closed p i) :
    a*x ∈ d.closed p i := by
  have := d.closed_mul (h.dense a) hx
  rwa [zero_add] at this

lemma near_left (h : d.Model p L N) (a) {x} (hx : x ∈ d.near p i n) :
    a*x ∈ d.near p i n := by
  have := d.near_mul (h.near_zero a n) hx
  rwa [zero_add] at this

lemma shift_near (d : DivSeq z D) (k) {x} (hx : x ∈ d.near p i n) :
    (p : D)^k * x ∈ d.near p i (k+n) := by
  obtain ⟨y,hy,h⟩ := d.mem_near.mp hx
  refine d.mem_near.mpr ⟨(p : D)^k * y,?_,?_⟩
  · rw [← Nat.cast_pow, ← nsmul_eq_mul]
    exact nsmul_mem hy _
  · rw [pow_add, ← mul_sub]
    exact mul_dvd_mul_left _ h

lemma sat_near (h : d.Model p L N) {k : ℕ} {x} (hn : (↑(k+n) : ℕ∞) ≤ N)
    (hx : (p : D)^k * x ∈ d.near p i (k+n)) : x ∈ d.near p i n := by
  induction i with
  | zero => exact h.near_zero x n
  | succ i ih =>
    obtain ⟨a,ha⟩ := d.near_step (ih (d.near_mono _ (Nat.le_succ i) le_rfl hx))
    rcases le_or_gt L i with le | lt
    · rwa [h.term_vanish le,sub_zero] at ha
    have hx' := sub_mem hx (shift_near d k ha)
    rw [mul_sub,sub_sub_cancel] at hx'
    have tm : d.term i ((p : A)^k * a) ∈ d.near p (i+1) (k+n) := by
      rw [term,map_mul,map_pow,map_natCast,mul_assoc]
      exact hx'
    obtain ⟨b,c,e⟩ := h.lead lt hn tm
    rw [pow_add,mul_assoc, sub_eq_iff_eq_add', ← sub_eq_iff_eq_add, ← mul_sub] at e
    obtain ⟨b,rfl⟩ := (h.strict.pow k).strict b ⟨_, e.symm⟩
    rw [mul_left_comm z] at e
    have ea := sub_eq_iff_eq_add.mp ((h.strict.pow k).regular.left e)
    have c' : (p : A)^n ∣ a - z*b := ⟨c, sub_eq_iff_eq_add'.mpr ea⟩
    simpa using add_mem ha (d.term_near i ⟨b,c'⟩)

lemma sat_closed (h : d.Model p L ⊤) {x} (k)
    (hx : (p : D)^k * x ∈ d.closed p i) : x ∈ d.closed p i :=
  d.mem_closed.mpr fun n => h.sat_near le_top (d.mem_closed.mp hx (k+n))

lemma regular (h : d.Model p L ⊤) : IsRegular (p : D) := by
  have left : IsLeftRegular (p : D) := by
    intro x y e
    change (p : D) * x = (p : D) * y at e
    exact sub_eq_zero.mp (h.sep fun i =>
      h.sat_closed 1 (by rw [pow_one,mul_sub,e,sub_self]; exact zero_mem _))
  exact ⟨left,fun _ _ e => left ((mul_comm ..).trans (e.trans (mul_comm ..)))⟩

lemma lead_closed (h : d.Model p L ⊤) (hi : (i : ℕ∞) < L) (a) :
    d.term i a ∈ d.closed p (i+1) ↔ z ∣ a := by
  constructor
  · intro hx
    exact h.strict.closed h.complete fun n => h.lead hi le_top (d.mem_closed.mp hx n)
  · rintro ⟨b,rfl⟩
    rw [term_step]
    exact d.tail_closed _ _ (d.term_tail _ _)

lemma closed_step (h : d.Model p L N) {x} (hx : x ∈ d.closed p i) :
    ∃ a, x - d.term i a ∈ d.closed p (i+1) := by
  rcases le_or_gt L i with le | lt
  · exact ⟨0, by rw [h.closed_vanish le hx,d.term_zero,sub_zero]; exact zero_mem _⟩
  cases N using ENat.recTopCoe with
  | coe n =>
    rw [← h.tail_eq_closed le_rfl] at hx ⊢
    exact d.band_step hx
  | top =>
    choose a ha using fun n => d.near_step (d.mem_closed.mp hx n)
    have lead n : d.term i (a (n+1)-a n) ∈ d.near p (i+1) n := by
      rw [term_sub]
      simpa using sub_mem (ha n)
        (d.near_mono _ le_rfl (Nat.le_succ n) (ha (n+1)))
    choose b hb using fun n => h.lead lt le_top (lead n)
    let c (n : ℕ) := ∑ j ∈ Finset.range n, b j
    obtain ⟨w,hw⟩ := h.complete.complete (fun n => a n - z*c n) fun n => by
      simpa only [c,Finset.sum_range_succ,mul_add,
        sub_sub_sub_comm (a (n+1)) _ (a n),add_sub_cancel_left] using hb n
    refine ⟨w,d.mem_closed.mpr fun n => ?_⟩
    have tm := d.term_near i (a := w - a n) (n := n) (p := p)
      ⟨-c n, by rw [mul_neg,sub_sub,← sub_eq_add_neg]; exact hw n⟩
    rw [term_sub] at tm
    simpa using sub_mem (ha n) tm

variable {L' N' : ℕ∞} {f : D →+* E}

lemma reflect_near (h : d.Model p L N) (k : e.Model p L' N')
    (hf : d.Sends e f)
    (hi : (i : ℕ∞) ≤ L') (hn : (n : ℕ∞) ≤ N')
    {x} (hx : f x ∈ e.near p i n) :
    x ∈ d.near p i n := by
  induction i with
  | zero => exact h.near_zero x n
  | succ i ih =>
    have lt : (i : ℕ∞) < L' := lt_of_lt_of_le
      (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self i)) hi
    obtain ⟨a,ha⟩ := d.near_step (ih lt.le (e.near_mono _ (Nat.le_succ i) le_rfl hx))
    have := sub_mem hx (hf.near ha)
    rw [map_sub,hf.term,sub_sub_cancel] at this
    simpa using add_mem ha (d.term_near i (k.lead lt hn this))

lemma surj (h : d.Model p L N) (k : e.Model p L' N')
    (hf : d.Sends e f) : Function.Surjective f := by
  apply h.whole.surj
  · rw [map_natCast]; exact k.whole
  · intro y
    obtain ⟨x,_,hc⟩ := hf.approx (k.near_zero y 1)
    exact ⟨x,by rwa [map_natCast,← pow_one (p:E)]⟩

lemma lift_closed (h : d.Model p L N) (k : e.Model p L' N')
    (hf : d.Sends e f) {y} (hy : y ∈ e.closed p i) :
    ∃ x ∈ d.closed p i, f x = y := by
  rcases le_or_gt L' i with le | lt
  · exact ⟨0,zero_mem _,by rw [map_zero,k.closed_vanish le hy]⟩
  cases N' using ENat.recTopCoe with
  | top =>
    obtain ⟨x,rfl⟩ := h.surj k hf y
    exact ⟨x,d.mem_closed.mpr fun n =>
      h.reflect_near k hf lt.le le_top (e.mem_closed.mp hy n),rfl⟩
  | coe n =>
    rw [← k.tail_eq_closed le_rfl] at hy
    obtain ⟨x,hx,rfl⟩ := hf.lift_tail hy
    exact ⟨x,d.tail_closed _ _ hx,rfl⟩

lemma ker_len (h : d.Model p L N) (k : e.Model p (i : ℕ∞) N)
    (hf : d.Sends e f) (x) :
    f x = 0 ↔ x ∈ d.closed p i := by
  refine ⟨fun hx => ?_,fun hx => k.closed_vanish le_rfl (hf.closed hx)⟩
  cases N using ENat.recTopCoe with
  | top =>
    exact d.mem_closed.mpr fun n => h.reflect_near k hf le_rfl le_top (hx ▸ zero_mem _)
  | coe n =>
    rw [← h.tail_eq_closed le_rfl,h.tail_eq_near le_rfl]
    exact h.reflect_near k hf le_rfl le_rfl (hx ▸ zero_mem _)

lemma reflect_dvd (h : d.Model p L N) (k : e.Model p L N')
    (hf : d.Sends e f) (hn : (n : ℕ∞) ≤ N')
    {x} (hx : (p : E)^n ∣ f x) :
    (p : D)^n ∣ x := by
  cases L using ENat.recTopCoe with
  | top =>
    exact h.sep_near (fun i => h.reflect_near k hf le_top hn (e.dvd_near i hx))
  | coe i =>
    exact h.near_vanish le_rfl (h.reflect_near k hf le_rfl hn (e.dvd_near i hx))

lemma ker_exp (h : d.Model p L N) (k : e.Model p L (n : ℕ∞))
    (hf : d.Sends e f) (x) :
    f x = 0 ↔ (p : D)^n ∣ x := by
  constructor
  · intro hx
    exact h.reflect_dvd k hf le_rfl (hx ▸ dvd_zero _)
  · intro hx
    have := map_pdvd f hx
    rwa [k.killed le_rfl,zero_dvd_iff] at this

end Model
end DivSeq
end
end OAI.NumberTheory.Transcendence.Deep
