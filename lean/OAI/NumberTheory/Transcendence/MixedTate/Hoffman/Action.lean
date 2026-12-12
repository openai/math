module

public import OAI.NumberTheory.Transcendence.MixedTate.Hoffman.Actor
import Mathlib.Tactic.NoncommRing

/-!
# Filtered series estimates and the commutator calculus

We work with Δ(s) = h(s) − 1, also after change of coefficients
(particularly, reduction mod 2). At the end of this file we have the
filtration IA on the kernel of the character and its additive symbol
maps. We also prepare a technically stronger commutator estimate:
the action on generators may be particularly good for a filtration
where we discard some words. Then in this filtration we can not
only bound Δ of a commutator but compare it to the naive algebra
bracket. This will be useful in characteristic 2 after killing YY.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Hoffman

open OAI.NumberTheory.Transcendence.Curves Series
open OAI.NumberTheory.Transcendence.MixedTate.Hoffman
namespace Actor

variable {A : Words ℂ Bool} {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
variable (a : Actor A Γ)
variable {m n d e : ℕ} {s t : Γ}

variable {R : Type*} [CommRing R]

abbrev NC (R : Type*) := Words R Bool
abbrev Change (R : Type*) [CommRing R] := NC R →ₐ[R] NC R

section filtration

/-- Specifies the words tested and a notion of weight. -/
structure Probe where
  sees : List Bool → Prop
  factor {u v} : sees (u ++ v) → sees u ∧ sees v
  rank : List Bool → ℕ
  rank_add (u v) : rank (u ++ v) = rank u + rank v

def High (P : Probe) (n : ℕ) (f : NC R) : Prop :=
  ∀ w, P.sees w → P.rank w < n → f w = 0

variable {P : Probe} {f g : NC R}

namespace High

theorem mono (hf : High P n f) (hm : m ≤ n) : High P m f :=
  fun _ hw hl => hf _ hw (hl.trans_le hm)

@[simp] theorem bot : High P 0 f := fun _ _ hl => (Nat.not_lt_zero _ hl).elim

@[simp] theorem zero : High P n (0 : NC R) := fun _ _ _ => zero_apply _

theorem add (hf : High P n f) (hg : High P n g) : High P n (f+g) :=
  fun _ hw hl => by rw [Series.add_apply,hf _ hw hl,hg _ hw hl,add_zero]

theorem sub (hf : High P n f) (hg : High P n g) : High P n (f-g) :=
  fun _ hw hl => by rw [Series.sub_apply,hf _ hw hl,hg _ hw hl,sub_zero]

theorem mul (hf : High P m f) (hg : High P n g) : High P (m+n) (f*g) := by
  intro w hw hl
  rw [Series.mul_apply _ _ Bound.top_allows]
  refine Finset.sum_eq_zero fun ⟨u,v⟩ huv => ?_
  obtain rfl := mem_splits.mp huv
  rw [P.rank_add] at hl
  obtain ⟨hu,hv⟩ := P.factor hw
  by_cases h : P.rank (u,v).1 < m
  · rw [hf _ hu h, zero_mul]
  rw [hg _ hv (by omega),mul_zero]

theorem left (hf : High P n f) (g) : High P n (g*f) :=
  (bot.mul hf).mono (by omega)

theorem right (hf : High P n f) (g) : High P n (f*g) := hf.mul bot

theorem cancel {g : NC R} (hg : aug g = 1) (h : High P n (g*f)) :
    High P n f := by
  simpa [← mul_assoc,Ring.inverse_mul_cancel _ (isUnit_of_aug_one hg)] using
    h.left (Ring.inverse g)

end High

def allWords : Probe where
  sees _ := True
  factor := fun _ => ⟨trivial,trivial⟩
  rank := List.length
  rank_add _ _ := List.length_append

theorem high_iff : High allWords n f ↔ f.OrderGE n :=
  ⟨fun h _ => h _ trivial, fun h _ _ => h _⟩

/-- Rank here is ordinary length. -/
def SeesLength (P : Probe) : Prop := P.rank = List.length

theorem sees_all : SeesLength allWords := rfl

theorem SeesLength.high (hp : SeesLength P) (h : f.OrderGE n) :
    High P n f := by intro w _; rw [hp]; exact h w

def Aug (F : Change R) := ∀ i, aug (F (X i)) = 0

theorem aug_id : Aug (AlgHom.id R (NC R)) := fun _ => aug_X _

theorem Aug.eq {F : Change R} (h : Aug F) :
    F = Series.subst (fun i => F (X i)) h :=
  alg_ext_aug (fun i => (Series.subst_X (fun j => F (X j)) h i).symm) h

private theorem Aug.coeff {F : Change R} (h : Aug F) (f : NC R) (w : List Bool) :
    F f w = ∑ v : Word Bool w.length, f v • F (W v) w := by
  erw [h.eq, subst_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  exact congrArg (fun s : NC R => s w) (Series.subst_W (fun i => F (X i)) h v.val).symm

/-- Difference estimate for changes, by testing words. -/
theorem difference {F G : Change R} (hF : Aug F) (hG : Aug G) (b : ℕ)
    (hg : ∀ i, High P b (G (X i)))
    (h : ∀ i, High P (d+b) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n*b) (F f - G f) := by
  have ord (i) : High P b (F (X i)) := by
    simpa using ((h i).mono (by omega : b ≤ _)).add (hg i)
  have ordW (v : List Bool) : High P (v.length*b) (G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm,W_cons,map_mul]
      exact (hg i).mul ih
  have step (v : List Bool) :
      High P (d+v.length*b) (F (W v) - G (W v)) := by
    induction v with
    | nil => simp
    | cons i v ih =>
      rw [List.length_cons,Nat.succ_mul,W_cons,map_mul,map_mul,show _ - _ =
        F (X i)*(F (W v)-G (W v)) + (F (X i)-G (X i))*G (W v) from ?_]
      · exact (((ord i).mul ih).mono (by omega)).add (((h i).mul (ordW v)).mono (by omega))
      noncomm_ring
  intro w hw hl
  rw [Series.sub_apply,hF.coeff,hG.coeff,← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← smul_sub, ← Series.sub_apply]
  by_cases hv : v.val.length < n
  · rw [hf _ hv,zero_smul]
  rw [step _ _ hw (hl.trans_le (by gcongr; omega)),smul_zero]

theorem difference_length (hp : SeesLength P) {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P (d+1) (F (X i) - G (X i)))
    (hf : f.OrderGE n) :
    High P (d+n) (F f - G f) := by
  simpa using difference hF hG 1 (fun i => hp.high (orderGE_one.mpr (hG i))) h hf

theorem difference_const {F G : Change R} (hF : Aug F) (hG : Aug G)
    (h : ∀ i, High P d (F (X i) - G (X i))) (f) :
    High P d (F f - G f) :=
  difference hF hG 0 (fun _ => High.bot) h (orderGE_zero f)

/-- Read off one more order. -/
theorem next (hf : f.OrderGE n) (h : ∀ w : List Bool, w.length = n → f w = 0) :
    f.OrderGE (n+1) := by
  intro w hw
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with hl|hl
  · exact hf w hl
  exact h w hl

theorem agree (h : (f-g).OrderGE n) {w : List Bool} (hw : w.length < n) :
    f w = g w := by simpa [sub_eq_zero] using h w hw

theorem extend_order (h : (f-g).OrderGE n) (hg : g.OrderGE n) :
    f.OrderGE n := by simpa using h.add hg

theorem extend_order' (h : (f-g).OrderGE n) (hf : f.OrderGE n) :
    g.OrderGE n := by simpa using hf.sub h

end filtration

section change

variable (ρ : ℤ_[2] →+* R)

def Δ (s : Γ) : NC R := Series.map ρ (a.h s) - 1

abbrev delta (s : Γ) : NC ℤ_[2] := a.Δ (.id _) s

@[simp] theorem aug_Δ (s) : aug (a.Δ ρ s) = 0 := by simp [Δ,a.aug_h]

theorem order_one (s) : (a.Δ ρ s).OrderGE 1 := orderGE_one.mpr (a.aug_Δ ..)

theorem map_h (s) : Series.map ρ (a.h s) = 1 + a.Δ ρ s := by simp [Δ]

@[simp] theorem Δ_one : a.Δ ρ 1 = 0 := by simp [Δ,a.h_one]

@[simp] theorem Δ_c : a.Δ ρ a.c = 0 := by simp [Δ,a.h_c]

@[simp] theorem map_delta (s) : Series.map ρ (a.delta s) = a.Δ ρ s := by
  simp [delta,Δ]

theorem Δ_apply (s w) : a.Δ ρ s w = ρ (a.delta s w) := by
  rw [← map_delta, map_apply]

def act (s : Γ) : Change R :=
  Series.subst (fun i => Series.map ρ (a.φ s (X i))) (by simp [a.aug_φ])

theorem augAct (s) : Aug (a.act ρ s) := by intro i; simp [act,a.aug_φ]

theorem map_φ (s f) : Series.map ρ (a.φ s f) = a.act ρ s (Series.map ρ f) := by
  have h : Aug (a.φ s) := by intro i; rw [a.aug_φ,aug_X]
  erw [h.eq,map_subst]; rfl

theorem cocycle (s t) :
    1 + a.Δ ρ (s*t) = (1 + a.Δ ρ s) * a.act ρ s (1 + a.Δ ρ t) := by
  simp only [← map_h,a.h_mul,map_mul,map_φ]

theorem extend_right (s t) :
    a.Δ ρ (s*t) - a.Δ ρ s = (1 + a.Δ ρ s) * a.act ρ s (a.Δ ρ t) := by
  have h := a.cocycle ρ s t
  rw [map_add,map_one,mul_add,mul_one,add_assoc,add_right_inj] at h
  rw [h]; abel

theorem act_c (i) : (1 + X i) * a.act ρ a.c (1 + X i) = 1 := by
  have h := congrArg (Series.map ρ) (a.φ_c i)
  rw [map_mul,map_φ,map_add,map_one,map_X] at h
  exact h

/-- Controlled action on inertia. -/
def Inertia (s : Γ) (P : Bool → NC R) : Prop :=
  a.act ρ s (1 + X false) = P false ∧
  (1 + a.Δ ρ s) * a.act ρ s (1 + X true) = P true * (1 + a.Δ ρ s)

theorem inertia_one (h : a.χ s = 1) :
    a.Inertia ρ s (fun i => 1 + X i) := by
  obtain ⟨hx,hy⟩ := a.φ_ker h
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩

theorem inertia_g : a.Inertia ρ a.g (fun i => (1 + X i)^5) := by
  obtain ⟨hx,hy⟩ := a.φ_g
  apply_fun Series.map ρ at hx hy
  simp only [map_mul,map_pow,map_φ,map_h,map_add (Series.map ρ),map_one,map_X] at hx hy
  exact ⟨hx,hy⟩

variable {a ρ} {P : Probe}

theorem conjugate {u p q v : NC R} (hu : aug u = 1)
    (eq : u * (1+v) = p * u)
    (hp : High P n (p-(1+q)))
    (hc : High P n (q*(u-1)-(u-1)*q)) :
    High P n (v-q) := by
  refine High.cancel hu ?_
  rw [show u*(v-q) = u*(1+v)-u-u*q from by noncomm_ring,eq,
    show p*u-u-u*q = (p-(1+q))*u + (q*(u-1)-(u-1)*q) from by noncomm_ring]
  exact (hp.right _).add hc

theorem Inertia.approx {p q : Bool → NC R} (h : a.Inertia ρ s p)
    (hp : ∀ i, High P n (p i - (1 + q i)))
    (hc : High P n (q true * a.Δ ρ s - a.Δ ρ s * q true)) (i) :
    High P n (a.act ρ s (X i) - q i) := by
  cases i with
  | false => simpa [← h.1] using hp false
  | true =>
    have eq := h.2
    rw [map_add,map_one] at eq
    exact conjugate (by simp) eq (hp true) (by simpa)

variable (a ρ) in
def Near (s : Γ) (P : Probe) (d : ℕ) : Prop :=
  ∀ i, High P (d+1) (a.act ρ s (X i) - X i)

theorem commY_high (hs : (a.Δ ρ s).OrderGE d) :
    High allWords (d+1) (X true * a.Δ ρ s - a.Δ ρ s * X true) := by
  rw [high_iff]
  refine OrderGE.sub ?_ (hs.mul (orderGE_X _))
  rw [Nat.add_comm]
  exact (orderGE_X _).mul hs

theorem near (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) :
    a.Near ρ s allWords d :=
  (a.inertia_one ρ h).approx (q := X) (by simp) (commY_high hs)

theorem Near.err (h : a.Near ρ s P d) (hp : SeesLength P) (ht : (a.Δ ρ t).OrderGE e) :
    High P (d+e) (a.Δ ρ (s*t) - a.Δ ρ s - a.Δ ρ t - a.Δ ρ s * a.Δ ρ t) := by
  have high : High P (d+e) (a.act ρ s (a.Δ ρ t) - a.Δ ρ t) :=
    difference_length hp (a.augAct ρ s) aug_id h ht
  rw [extend_right,sub_sub,← one_add_mul,← mul_sub]
  exact high.left _

theorem translate (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (ht : (a.Δ ρ t).OrderGE e) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+e) := by
  rw [sub_right_comm]
  exact extend_order (high_iff.mp ((near h hs).err sees_all ht)) (hs.mul ht)

theorem translate_top (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d)
    (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t - a.Δ ρ s).OrderGE (d+1) :=
  translate h hs (a.order_one ρ t)

theorem translate_order (h : a.χ s = 1) (hs : (a.Δ ρ s).OrderGE d) (t) :
    (a.Δ ρ (s*t) - a.Δ ρ t).OrderGE d :=
  extend_order ((translate_top h hs t).mono (by omega)) hs

theorem χ_div (h : a.χ s = a.χ t) : a.χ (s/t) = 1 := by
  rw [div_eq_mul_inv,map_mul,h,←map_mul,mul_inv_cancel,map_one]

theorem reflect (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ s - a.Δ ρ t).OrderGE d) :
    (a.Δ ρ (s/t)).OrderGE d := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hl := translate_top (χ_div h) (ih (hd.mono (by omega))) t
    rw [div_mul_cancel] at hl
    exact extend_order' hl hd

theorem reflect_top (h : a.χ s = a.χ t)
    (hd : (a.Δ ρ (s/t)).OrderGE d) :
    (a.Δ ρ s - a.Δ ρ t - a.Δ ρ (s/t)).OrderGE (d+1) := by
  simpa using translate_top (χ_div h) hd t

theorem χ_swap (a : Actor A Γ) (s t) : a.χ (s*t) = a.χ (t*s) := by
  simp [mul_comm]

end change

section commutator

/-- Group commutator, in the orientation used here. -/
def comm (s t : Γ) : Γ := (s*t)/(t*s)

@[simp] theorem χ_comm (s t) : a.χ (comm s t) = 1 := χ_div (a.χ_swap s t)

variable {a} {ρ : ℤ_[2] →+* R}

theorem swap_est {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e) {k : ℕ}
    (ns : a.Near ρ s P (d+k)) (nt : a.Near ρ t P (e+k)) :
    High P (d+e+k)
      (a.Δ ρ (s*t) - a.Δ ρ (t*s) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := ns.err hp ht
  have h' := nt.err hp hs
  rw [show d+k+e=d+e+k by omega] at h
  rw [show e+k+d=d+e+k by omega] at h'
  convert h.sub h' using 1; abel

theorem comm_order
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (ns : a.Near ρ s allWords d) (nt : a.Near ρ t allWords e) :
    (a.Δ ρ (comm s t)).OrderGE (d+e) := by
  apply reflect (a.χ_swap ..)
  apply extend_order (high_iff.mp (swap_est sees_all hs ht (k:=0) ns nt))
  exact (hs.mul ht).sub ((ht.mul hs).mono (by omega))

theorem comm_approx {P : Probe} (hp : SeesLength P)
    (hs : (a.Δ ρ s).OrderGE d) (ht : (a.Δ ρ t).OrderGE e)
    (hc : (a.Δ ρ (comm s t)).OrderGE (d+e))
    (ns : a.Near ρ s P (d+1)) (nt : a.Near ρ t P (e+1)) :
    High P (d+e+1) (a.Δ ρ (comm s t) - (a.Δ ρ s * a.Δ ρ t - a.Δ ρ t * a.Δ ρ s)) := by
  have h := hp.high (reflect_top (a.χ_swap s t) hc)
  simpa [comm] using (swap_est hp hs ht ns nt).sub h

end commutator

/-- Filtration on the kernel. -/
structure IA (d : ℕ) (s : Γ) : Prop where
  ker : a.χ s = 1
  ord : (a.delta s).OrderGE d

@[simp] theorem ia_one : a.IA d 1 := ⟨by simp, by simp [delta]⟩

theorem continuous_delta (w : List Bool) : Continuous (fun s => a.delta s w) := by
  simp only [delta,Δ,map_id,Series.sub_apply]
  exact (a.continuous_h w).sub continuous_const

theorem compact_ia (d) : IsCompact {s | a.IA d s} := by
  let := a.compact
  rw [show {s | a.IA d s} =
    {s | a.χ s = 1} ∩ ⋂ (w : List Bool) (_ : w.length < d), {s | a.delta s w = 0} from ?_]
  · exact ((isClosed_eq a.continuous_χ continuous_const).inter
      (isClosed_iInter fun w => isClosed_iInter fun _ =>
        isClosed_eq (a.continuous_delta w) continuous_const)).isCompact
  · ext
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter]
    exact ⟨fun h => ⟨h.ker,h.ord⟩, fun h => ⟨h.1,h.2⟩⟩

namespace IA
variable {a}

theorem map (hs : a.IA d s) (ρ : ℤ_[2] →+* R) :
    (a.Δ ρ s).OrderGE d := by
  rw [← map_delta]; exact hs.ord.map ρ

theorem mono (hs : a.IA d s) (he : e ≤ d) : a.IA e s :=
  ⟨hs.ker, hs.ord.mono he⟩

theorem mul (hs : a.IA d s) (ht : a.IA d t) : a.IA d (s*t) :=
  ⟨by simp [hs.ker,ht.ker], extend_order (translate_order hs.ker hs.ord t) ht.ord⟩

theorem pow (hs : a.IA d s) (k : ℕ) : a.IA d (s^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; exact ih.mul hs

theorem mul_apply (hs : a.IA d s) (t) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s*t) w = a.delta t w + a.delta s w := by
  rw [add_comm, ← sub_eq_iff_eq_add, ← Series.sub_apply]
  exact agree (translate_top hs.ker hs.ord t) (by omega)

theorem pow_apply (hs : a.IA d s) (k : ℕ) {w : List Bool} (hw : w.length ≤ d) :
    a.delta (s^k) w = k * a.delta s w := by
  induction k with
  | zero => simp [delta]
  | succ k ih =>
    rw [pow_succ', hs.mul_apply _ hw, ih,Nat.cast_succ,add_mul,one_mul]

theorem comm_normal (hs : a.IA d s) (t) : a.IA d (comm s t) := by
  have h : (a.delta (t*s) - a.delta t).OrderGE d := by
    rw [extend_right]
    exact (hs.ord.alg _ (a.augAct _ t)).mul_left _
  exact ⟨a.χ_comm .., reflect (a.χ_swap ..) (by
    simpa using (translate_order hs.ker hs.ord t).sub h)⟩

theorem comm_add (hs : a.IA d s) (ht : a.IA e t) : a.IA (d+e) (comm s t) :=
  ⟨a.χ_comm .., comm_order hs.ord ht.ord (near hs.ker hs.ord) (near ht.ker ht.ord)⟩

end IA

section scale

/-- Scale both letters. -/
def scale (r : R) : Change R :=
  Series.subst (fun i => r • X i) (by simp)

@[simp] theorem scale_X (r : R) (i) : scale r (X i) = r • X i := subst_X ..

theorem augScale (r : R) : Aug (scale r) := by intro; simp

theorem scale_W (r : R) (w : List Bool) :
    scale r (W w) = r ^ w.length • W w := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [W_cons,map_mul,scale_X,ih,smul_mul_assoc,mul_smul_comm,List.length_cons,
      pow_succ',mul_smul]

theorem scale_apply (r : R) (f) (w : List Bool) :
    scale r f w = r ^ w.length * f w := by
  rw [(augScale r).coeff,Finset.sum_eq_single_of_mem (⟨w,le_refl _⟩ : Word _ w.length) (by simp)]
  · simp [scale_W,mul_comm]
  · intro v _ hv
    have : v.val ≠ w := fun h => hv (BWord.ext h)
    simp [scale_W,this]

theorem leading_scale {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f : NC R} (hf : f.OrderGE d) :
    (F f - scale r f).OrderGE (d+1) := by
  rw [← high_iff,Nat.add_comm]
  exact difference_length sees_all hF (augScale r) (fun i => by rw [scale_X,high_iff]; exact hx i) hf

theorem leading_apply {F : Change R} (hF : Aug F) (r : R)
    (hx : ∀ i, (F (X i) - r • X i).OrderGE 2)
    {f g : NC R} (hf : f.OrderGE d) (hg : aug g = 1)
    {w : List Bool} (hw : w.length ≤ d) :
    (g * F f) w = r ^ w.length * f w := by
  have high := ((orderGE_one.mpr (by simp [hg] : aug (g-1) = 0)).mul (hf.alg F hF))
  rw [sub_mul,one_mul] at high
  rw [agree high (by omega), agree (leading_scale hF r hx hf) (by omega),scale_apply]

theorem one_plus_power {f : NC R} (hf : f.OrderGE 1) (k : ℕ) :
    ((1 + f)^k - (1 + (k:R) • f)).OrderGE 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_smul,one_smul]
    convert! (ih.mul_right (1+f)).add ((hf.smul (k:R)).mul hf) using 1
    noncomm_ring

theorem act_g_leading (ρ : ℤ_[2] →+* R) (i) :
    (a.act ρ a.g (X i) - (5:R) • X i).OrderGE 2 := by
  rw [← high_iff]
  refine (a.inertia_g ρ).approx (q := fun i => (5:R) • X i) (fun j => ?_) ?_ i
  · rw [high_iff]; simpa using one_plus_power (R:=R) (orderGE_X j) 5
  · rw [smul_mul_assoc,mul_smul_comm,← smul_sub,high_iff]
    exact (high_iff.mp (commY_high (a.order_one ρ a.g))).smul _

/-- Weight separation step: a twisted commutator raises the IA level. -/
theorem IA.raise {a : Actor A Γ} (hs : a.IA d s) :
    a.IA (d+1) ((a.g*s) / (s^(5^d) * a.g)) := by
  let t := s^(5^d)
  have ht : a.IA d t := hs.pow _
  have h : a.χ (a.g*s) = a.χ (t*a.g) := by simp [hs.ker,ht.ker]
  refine ⟨χ_div h, reflect h ?_⟩
  intro w hw
  rw [Series.sub_apply,ht.mul_apply _ (by omega), ← sub_sub, ← Series.sub_apply,
    extend_right, leading_apply (a.augAct _ _) 5 (a.act_g_leading _) hs.ord (by simp) (by omega),
    hs.pow_apply (5^d) (by omega)]
  rcases (Nat.lt_succ_iff.mp hw).lt_or_eq with h|h
  · simp [hs.ord w h]
  · simp [h]

end scale

end Actor

end OAI.NumberTheory.Transcendence.MixedTate.Hoffman
