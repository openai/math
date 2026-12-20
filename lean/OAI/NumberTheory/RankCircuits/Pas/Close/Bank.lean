/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Close.Repulse

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096

namespace Pas.Bank

variable {G : Scale} {S : NSA.Obj.{0}}

@[internal] def Arena (S : NSA.Obj.{0}) : NSA.Obj :=
  ★(Σ m : ℕ, Port S (Fin m))

@[internal] def count (x : Arena S) : ℕˢ := ★(x.1)
@[internal] def shaft (x : Arena S) : HP S (HFin (count x)) := ★(x.2)

@[internal] def put {m} (x : HP S (HFin m)) : Arena S := ★(⟨m,x⟩)


open Classical

private lemma trail {α : Type} (r : α → α → Prop) (d : α → ℕ)
    (down : ∀ a b, r a b → d b < d a)
    (uniq : ∀ a b c, r a b → r a c → b = c)
    (m) (a : α) (h : d a ≤ m) :
    ∃ f : Fin (m+1) → α, (∃ i, f i = a) ∧
      ∀ i b, r (f i) b → ∃ j, f j = b := by
  induction m generalizing a with
  | zero =>
    exact ⟨fun _ => a, ⟨0,rfl⟩,fun i b hb => False.elim (by have := down a b hb; omega)⟩
  | succ m ih =>
    by_cases k : ∃ b, r a b
    · obtain ⟨b,u⟩ := k
      obtain ⟨f,⟨i,e⟩,k⟩ := ih b (by have := down a b u; omega)
      refine ⟨Fin.cons a f, ⟨0,rfl⟩,fun j => ?_⟩
      refine Fin.cases (fun b' u' => ⟨i.succ, by simpa [e] using uniq a b b' u u'⟩) ?_ j
      intro j c v
      obtain ⟨l,g⟩ := k j c (by simpa using v)
      exact ⟨l.succ, by simpa⟩
    exact ⟨fun _ => a, ⟨0,rfl⟩,fun i b hb => False.elim (k ⟨b,hb⟩)⟩

open Compression
@[internal] def nextAx (x y : Arena S) : Prop :=
  ∃ n > 0, ∃ z : HP S (HFin (2*n)), x = put z ∧ y = put (smallAxis z)

lemma unpack {m} (x : HP S (HFin m)) {c : Arena S} (h : c = put x)
    (w : (m : ℕˢ) → HP S (HFin m) → G.R) :
    w (count c) (shaft c) = w m x := by
  have e : m = count c := by standardize with h; subst c; rfl
  subst m
  rw [show shaft c = x by standardize with h; cases c; simpa using h]

lemma pick (w : (m : ℕˢ) → HP S (HFin m) → G.R) (l : Legal w)
    {m₀} [Testable (HFin (m₀+1))] (x₀ : HP S (HFin m₀)) :
    ∃ m x, w m₀ x₀ ≤ w m x ∧ ∀ n y, nextAx (put x) (put y) → w n y ≤ w m x := by
  obtain ⟨f,⟨i,e⟩,k⟩ : ∃ f : HFin (m₀+1) ⟶ᵢ Arena S, (∃ i, f i = put x₀) ∧
      ∀ i b, nextAx (f i) b → ∃ j, f j = b := by
    standardize
    refine trail (fun (a b : Σ m : ℕ, Port S (Fin m)) =>
      ∃ n > 0, ∃ z : Port S (Fin (2*n)), a = ⟨_,z⟩ ∧ b = ⟨n,z.sub (Port.half n)⟩)
      Sigma.fst ?_ ?_ m₀ ⟨_,x₀⟩ le_rfl
    · rintro a b ⟨n,p,x,rfl,rfl⟩
      dsimp; omega
    · rintro a b c ⟨n,p,x,rfl,rfl⟩ ⟨m,q,y,eq,rfl⟩
      have : n=m := by
        have := congrArg Sigma.fst eq
        dsimp at this; omega
      subst m
      have : x=y := by simpa using eq
      subst y; rfl

  have : Nonempty (HFin (m₀+1)) := ⟨i⟩
  obtain ⟨a,h⟩ := (show Legal (fun j => w (count (f j)) (shaft (f j))) by legal).exists_max
  refine ⟨_,shaft (f a), (unpack x₀ e w).ge.trans (h i),fun n y p => ?_⟩
  rw [show put (shaft (f a)) = f a by standardize; rfl] at p
  obtain ⟨j,g⟩ := k a _ p
  exact (unpack y g w).ge.trans (h j)

lemma capped {a b : G.R} (ha : 0 ≤ a) (h : Soft a (3/4*b))
    (pow : b^4 ≤ 2*a^4) : a ≺ 1 := by
  have k : b ≤ 5/4*a := le_of_pow_le_pow_left₀ (by positivity) (by positivity)
    (pow.trans (by rw [mul_pow]; gcongr; norm_num))
  obtain ⟨u,x,y⟩ := h
  have d : 1/32*a ≤ u*a - 3/4*b := by
    have : 31/32 ≤ u := by trop
    linarith [mul_le_mul_of_nonneg_right this ha]
  trop only [d,ha,y]


@[internal] def viable (m : ℕˢ) := TwoSize m ∧ Range m

@[legal] lemma legal_viable : Legal viable := by
  legal_intro I x hx
  obtain ⟨x,rfl⟩ := hx.internal
  rw [plot_prop]; unfold IsPredicate
  standardize
  exact ⟨_,fun _ => Iff.rfl⟩

lemma split {m} (h : viable m)
    (big : 2*((Q 10000000)^(18:ℕ) * pencilWidth) ≤ (m:ℝˢ)) :
    ∃ n, m = 2*n ∧ viable n := by
  have k : 1 < (m:ℝˢ) := by trop only [h.2]
  obtain ⟨n,rfl,d⟩ : ∃ n, m = 2*n ∧ TwoSize n := by
    obtain ⟨b,e⟩ := h.1
    standardize with k e
    subst m
    cases b with
    | zero => simp at k
    | succ b => exact ⟨2^b, pow_succ' .., b,rfl⟩
  have l := h.2.limit
  push_cast at big l
  exact ⟨n,rfl,d,(mul_le_mul_iff_right₀ (by norm_num)).mp big,by trop⟩


variable {z : Archive}
local notation "Ω" => z.main.G

variable (f : (m : ℕˢ) → HP S (HFin m) → z.main.G.R)

def pot (m : ℕˢ) (x : HP S (HFin m)) :=
  if h : viable m then
    (Ω).res' ((m:ℝˢ) / volLong) (by trop only [h.2]) * (f m x)^4
  else 0

local notation "W(" m ")" => z.main.G.res (((m:ℕˢ):ℝˢ)/volLong)

lemma pot_eq {m} (hm : viable m) (x) :
    pot f m x = W(m) * (f m x)^4 := by rw [pot,dite_eq_left hm]; rfl


lemma pot_step {n : ℕˢ} (hm : viable (2*n)) (hn : viable n)
    (x y) (ha : 0 ≤ f (2*n) x)
    (s : Soft (f (2*n) x) (3/4 * f n y))
    (p : pot f n y ≤ pot f (2*n) x) :
    pot f (2*n) x ≺ 1 := by
  have eq : W(2*n) = W(n) * 2 := by
    push_cast
    rw [mul_div_assoc]
    rw [Scale.res_mul (by trop only) (by trop only [hn.2]),mul_comm]
    norm_num
  rw [pot_eq f hn,pot_eq f hm,eq,mul_assoc] at p
  have w : 0 < W(n) := by rtrop only [hn.2]
  have k := capped ha s ((mul_le_mul_iff_right₀ w).mp p)
  rw [pot_eq f hm]
  rtrop only [hm.2,k]



lemma clear (l : Legal f)
    (nn : ∀ m x, 0 ≤ f m x)
    (bound : ∀ m x, f m x ≼ₐ[(Ω).res (Q 1300)] 1)
    (step : ∀ n, viable (2*n) → viable n → ∀ x, Soft (f (2*n) x) (3/4 * f n (smallAxis x)))
    {m : ℕˢ} (hm : viable m) (high : (volLong:ℝˢ) ≼ m) (x) :
    f m x ≺ 1 := by
  have : Testable (HFin (m+1)) := by rw [testable_iff_card,hcard_hFin]; push_cast; trop only [hm.2]
  obtain ⟨i,u,a,b⟩ := pick (pot f) (by unfold pot; legal) x
  have w : pot f i u ≺ 1 := by
    by_cases h : viable i
    · by_cases big : 2*((Q 10000000)^(18:ℕ) * pencilWidth) ≤ (i:ℝˢ)
      · obtain ⟨n,rfl,v⟩ := split h big
        exact pot_step f h v u _ (nn ..) (step n h v u) (b n _ ⟨n,v.1.pos,u,rfl,rfl⟩)
      rw [pot_eq f h]
      rtrop only [big,h.2,bound i u]
    rw [pot,dite_eq_right h]; trop only
  rw [pot_eq f hm] at a
  rtrop only [a,w,hm.2,high]
