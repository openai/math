module

public import OAI.NumberTheory.Langlands.Law.Grow
import OAI.NumberTheory.Langlands.Law.Coboundary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Packing

Given a monotone supermodular valuation varying with input letters, choose
an automorphism g which nearly flattens that valuation:
`d(W) ≤ avg * |W| + gap(W,gW) + ε`, robustly under future extensions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Law

open scoped Ac
open Slots Finset

variable {K : Ac.{0}} [Tensor K] [Abel K] [Measured K]
variable {p : Bench K → Prop} {P Q R : Bench K} {X U : P.H}

abbrev Letters (α : Type) {H : Ac} (X : H) := α → Mor X X

variable {α : Type}

abbrev BExt.act (b : BExt P Q) (x : Letters α X) : Letters α (b X) :=
  fun i => b.map (x i)

structure Bid (K : Ac.{0}) [Tensor K] [Abel K] [Measured K] (α : Type) where
  d : ∀ {P : Bench K} {X : P.H}, Letters α X → Sb X → ℝ
  bot {P : Bench K} {X} (x : Letters α (X : P.H)) : d x ⊥ = 0
  mono {P : Bench K} {X} (x : Letters α (X : P.H)) : Monotone (d x)
  lip {P : Bench K} {X} (x : Letters α (X : P.H)) {V W} :
    V ≤ W → d x W - d x V ≤ rk W - rk V
  sup {P : Bench K} {X} (x : Letters α (X : P.H)) (V W) :
    d x V + d x W ≤ d x (V ⊔ W) + d x (V ⊓ W)
  map {P Q : Bench K} {X : P.H} (b : BExt P Q) (x : Letters α X) (V) :
    d (b.act x) (b.sub V) = d x V


namespace Bid

variable (B : Bid K α) (x : Letters α X)

theorem upper (V : Sb X) : B.d x V ≤ rk V := by
  simpa [B.bot,Sb.rk_bot] using B.lip x (show ⊥ ≤ V from bot_le)

theorem nonneg (V : Sb X) : 0 ≤ B.d x V := B.bot x ▸ B.mono x bot_le

private theorem maximize (hp : p P) (V : Sb X) {n t : ℝ} (hn : 0 ≤ n) (ht : 0 ≤ t)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (W : Sb (b X)), b.sub V ≤ W ∧
      ∀ R, p R → ∀ (c : BExt P R) (Z : Sb (c X)), c.sub V ≤ Z →
        n * B.d (c.act x) Z - t * rk Z ≤ n * B.d (b.act x) W - t * rk W + ε := by
  let S : Set ℝ := {y | ∃ Q, p Q ∧ ∃ (b : BExt P Q) (W : Sb (b X)), b.sub V ≤ W ∧
    y = n * B.d (b.act x) W - t * rk W}
  have ne : S.Nonempty := ⟨_, P,hp,.id P,_,le_rfl,rfl⟩
  have bd : BddAbove S := by
    refine ⟨n * len P.H X, ?_⟩
    rintro _ ⟨Q,_,b,W,_,rfl⟩
    apply le_trans (sub_le_self _ (mul_nonneg ht ((len Q.H).nonneg _)))
    rw [← b.len_eq, ← Sb.rk_top]
    exact mul_le_mul_of_nonneg_left ((B.upper _ _).trans (rk_mono le_top)) hn
  obtain ⟨_,⟨Q,hq,b,W,le,rfl⟩,e⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) he)
  exact ⟨Q,hq,b,W,le,fun R hr c Z hz =>
    (le_csSup bd ⟨R,hr,c,Z,hz,rfl⟩).trans ((sub_lt_iff_lt_add.mp e).le)⟩

variable {ι : Type} [Fintype ι]

private theorem bidStep (club : Club p) (many : Plenty K) (hp : p P)
    {u : ι → Mor U X} {S} (hu : Together u S)
    (pos : 0 < len P.H U) (eq : Fintype.card ι * len P.H U = len P.H X)
    {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (v : ι → Mor (b U) (b X)) (T : Finset ι),
      Together v T ∧ S ⊆ T ∧ (∀ i ∈ S, v i = b.map (u i)) ∧
      ∀ R, p R → ∀ (c : BExt P R) (Z : Sb (c X)), c.sub (span u S) ≤ Z →
        n * B.d (c.act x) Z - t * rk Z ≤
          n * B.d (b.act x) (span v T) - t * rk (span v T) + 2*n*len P.H U := by
  obtain ⟨Q,q,b,W,g,h⟩ := B.maximize x hp (span u S) hn.le ht _ (mul_pos hn pos)
  rw [← Slots.map u b.exact] at g
  obtain ⟨R,r,c,T,v,hS,hv,tv,hW,d⟩ := club.grow many q (hu.map b.scales)
    (by rwa [b.len_eq]) (by rwa [b.len_eq,b.len_eq]) g
  rw [b.len_eq, ← c.rk_sub W] at d
  refine ⟨R,r,b.seq c,v,T,tv,hS,hv,?_⟩
  intro R' r' k Z hz
  have hh := h R' r' k Z hz
  rw [← B.map c (b.act x) W, ← c.rk_sub] at hh
  have g := B.lip (c.act (b.act x)) hW
  change _ ≤ n * B.d (c.act (b.act x)) (span v T) - t * rk (span v T) + _
  linear_combination hh + n * g + n * d.le + t * rk_mono hW

omit [Fintype ι] in
private structure Quote (p : Bench K → Prop) (n : ℝ) (m : ℕ) (e : ℝ)
    (L : ℕ → Sb X) (V : Sb X) : Prop where
  lower : (∑ k ∈ range m, rk (L k)) + (n - m - 1) * rk V ≤ n * B.d x V + m * e
  upper : ∀ Q, p Q → ∀ (b : BExt P Q) (Z : Sb (b X)),
    n * B.d (b.act x) Z ≤ (∑ k ∈ range m, rk (Z ⊓ b.sub (L k))) + (n-m)*rk Z + m*e

variable {B x} {n e : ℝ} {m : ℕ} {L : ℕ → Sb X} {V : Sb X}

private theorem Quote.map (h : B.Quote x p n m e L V)
    (b : BExt P Q) :
    B.Quote (b.act x) p n m e (fun k => b.sub (L k)) (b.sub V) where
  lower := by simp only [b.rk_sub, B.map]; exact h.lower
  upper R r c Z := by
    have g := h.upper R r (b.seq c) Z
    simp only [b.seq_sub] at g
    exact g

private theorem advance (h : B.Quote x p n m e L V) (hp : p P) (hn : 0 < n)
    (W : Sb X) (max : ∀ Q, p Q → ∀ (b : BExt P Q) (Z : Sb (b X)), b.sub V ≤ Z →
        n * B.d (b.act x) Z - (n-m-1)*rk Z ≤
          n * B.d x W - (n-m-1)*rk W + e)
    (le : V ≤ W) :
    B.Quote x p n (m+1) e (fun | 0 => W | i+1 => L i) W := by
  constructor
  · have g := max P hp (.id P) V (BExt.id_sub V).le
    change n * B.d x V - (n-m-1)*rk V ≤ _ at g
    rw [sum_range_succ']
    push_cast
    linear_combination h.lower + g
  · intro Q q b Z
    have g := max Q q b (Z ⊔ b.sub W)
      ((b.toAF.sub_mono le).trans le_sup_right)
    rw [← B.map b x W, ← b.rk_sub W] at g
    have k := h.upper Q q b (Z ⊓ b.sub W)
    have s := B.sup (b.act x) Z (b.sub W)
    have r := rk_sup_add_rk_inf Z (b.sub W)
    have i := sum_le_sum (s := range m) fun k _ => rk_mono (show
      (Z ⊓ b.sub W) ⊓ b.sub (L k) ≤ Z ⊓ b.sub (L k) from inf_le_inf inf_le_left le_rfl)
    rw [sum_range_succ']
    push_cast
    linear_combination k + n * s + g + (n-m-1) * r + i

omit [Fintype ι] in
private theorem mapLevels {u : ι → Mor U X}
    {S : Finset ι} {F : ℕ → Finset ι} (hF : ∀ k, F k ⊆ S)
    (h : B.Quote x p n m e (fun k => span u (F k)) (span u S))
    (b : BExt P Q) (v : ι → Mor (b U) (b X)) (hv : ∀ i ∈ S, v i = b.map (u i)) :
    B.Quote (b.act x) p n m e (fun k => span v (F k)) (b.sub (span u S)) := by
  have r k : span v (F k) = b.sub (span u (F k)) := by
    rw [← Slots.map u b.exact]; exact Slots.congr _ (fun i hi => hv i (hF k hi))
  simp_rw [r]; exact h.map _

variable (B x)

private theorem build (club : Club p) (many : Plenty K) (hp : p P)
    (pos : 0 < len P.H U) (eq : Fintype.card ι * len P.H U = len P.H X)
    (hn : 0 < n) (hm : (m : ℝ) ≤ n) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (u : ι → Mor (b U) (b X)) (S : Finset ι) (F : ℕ → Finset ι),
      Together u S ∧ (∀ k, F k ⊆ S) ∧
      B.Quote (b.act x) p n m (2*n*len P.H U) (fun k => span u (F k)) (span u S) := by
  induction m with
  | zero =>
    refine ⟨P,hp,.id P,fun _ => 0,∅,fun _ => ∅, together_empty _,fun _ => subset_rfl,?_,?_⟩
    · simp [Sb.rk_bot,B.bot]
    · intro Q _ b Z
      rw [range_zero,sum_empty, Nat.cast_zero,sub_zero,zero_add,zero_mul,add_zero]
      exact mul_le_mul_of_nonneg_left (B.upper _ _) hn.le
  | succ m ih =>
    push_cast at hm
    obtain ⟨Q,q,b,u,S,F,hu,hF,h⟩ := ih (by linarith)
    obtain ⟨R,r,c,v,T,tv,hs,hv,g⟩ := B.bidStep (b.act x) club many q hu
      (by rwa [b.len_eq]) (by rwa [b.len_eq,b.len_eq]) hn (t := n-m-1) (by linarith)
    rw [b.len_eq] at g
    refine ⟨R,r,b.seq c,v,T,(fun | 0 => T | k+1 => F k),tv,
      fun | 0 => subset_rfl | k+1 => (hF k).trans hs, ?_⟩
    have s := advance (mapLevels hF h c v hv) r hn (span v T)
      (fun D hd d Z hz => g D hd (c.seq d) Z (by rwa [c.seq_sub]))
      (by rw [← Slots.map u c.exact, ← Slots.congr v hv]; exact Slots.mono v hs)
    have e : (fun k => span v ((fun | 0 => T | k+1 => F k) k)) =
        (fun | 0 => span v T | k+1 => span v (F k)) := by funext k; cases k <;> rfl
    rw [← e] at s
    exact s

private theorem filled (club : Club p) (many : Plenty K) (hp : p P)
    (pos : 0 < len P.H U) (eq : Fintype.card ι * len P.H U = len P.H X)
    (hn : 0 < m) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (u : ι → Mor (b U) (b X)) (F : ℕ → Finset ι)
      (V : Sb (b X)), Together u univ ∧
      B.Quote (b.act x) p m m (2*m*len P.H U) (fun k => span u (F k)) V := by
  obtain ⟨Q,q,b,u,S,F,hu,hF,h⟩ :=
    B.build x club many hp pos eq (m := m) (by positivity) le_rfl
  obtain ⟨R,r,c,T,v,_,hv,tv,_,g⟩ := club.grow many q hu
    (by rwa [b.len_eq]) (by rwa [b.len_eq,b.len_eq]) le_top
  have e : T = univ := by
    rw [Sb.rk_top,b.len_eq, ← eq,tv,c.len_eq,b.len_eq] at g
    by_contra n
    have k : (#T : ℝ) + 1 ≤ Fintype.card ι := by
      exact_mod_cast (show #T + 1 ≤ Fintype.card ι from by
        simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _,n⟩))
    exact g.not_ge (by rw [← add_one_mul]; gcongr)
  rw [e] at tv
  exact ⟨R,r,b.seq c,v,F,_,tv,mapLevels hF h c v hv⟩

variable {B x} {u : ι → Mor U X} {F : ℕ → Finset ι}

private theorem maxCount (h : B.Quote x p m m e (fun k => span u (F k)) V)
    (hu : Together u univ) (pos : 0 < len P.H U)
    (eq : Fintype.card ι * len P.H U = len P.H X)
    (err : m * e ≤ len P.H X)
    {w : ℝ} (hw : B.d x ⊤ = w*len P.H X) (q : ℕ) (hq : m*w+2 ≤ (q : ℝ)) :
    ∑ k ∈ range m, #(F k) ≤ Fintype.card ι * q := by
  have a := h.lower
  simp_rw [show ∀ k, rk (span u (F k)) = _ from fun k =>
    hu.sub (subset_univ (F k))] at a
  have k : rk V ≤ len P.H X := (rk_mono le_top).trans (Sb.rk_top X).le
  have v := B.mono x (show V ≤ ⊤ from le_top)
  rw [hw] at v
  apply (Nat.cast_le (α := ℝ)).mp
  apply le_of_mul_le_mul_right _ pos
  rw [Nat.cast_sum,sum_mul, Nat.cast_mul,mul_comm _ (q : ℝ), mul_assoc, eq]
  have := (len P.H).nonneg X
  linear_combination a + k + (m : ℝ)*v + err + len P.H X*hq

private theorem loss (G : Mor X X) (hg : G.Monic) (Z S : Sb X) :
    rk (Z ⊓ G.push S) ≤ rk (Z ⊓ S) + gap Z (G.push Z) := by
  rw [← show rk (G.push (Z ⊓ S)) = rk (Z ⊓ S) from (len P.H).sb_push_monic hg _, hg.push_inf]
  have h := gap_mono_left (show Z ⊓ G.push S ≤ Z from inf_le_left) (G.push Z)
  unfold gap at h ⊢
  have i := rk_mono (show (Z ⊓ G.push S) ⊓ G.push Z ≤ G.push Z ⊓ G.push S from
    le_inf inf_le_right (inf_le_left.trans inf_le_right))
  linear_combination h + i

/-- Uniformly in extensions, the bid is bounded up to ε by w plus
defect against fixed g. -/
def Packed (B : Bid K α) (p : Bench K → Prop) (x : Letters α X)
    (w ε : ℝ) (g : Mor X X) : Prop :=
  ∀ Q, p Q → ∀ (b : BExt P Q) (Z : Sb (b X)),
    B.d (b.act x) Z ≤ w * rk Z + gap Z ((b.map g).push Z) + ε

theorem Packed.map {w ε : ℝ} {g : Mor X X} (h : B.Packed p x w ε g)
    (b : BExt P Q) : B.Packed p (b.act x) w ε (b.map g) :=
  fun R r c Z => h R r (b.seq c) Z

private theorem choose (h : B.Quote x p m m e (fun k => span u (F k)) V)
    (hu : Together u univ) (pos : 0 < len P.H U)
    (eq : Fintype.card ι * len P.H U = len P.H X)
    (hm : (0 : ℝ) < m) (err : m * e ≤ len P.H X)
    {w ε : ℝ} (hw : B.d x ⊤ = w*len P.H X) (hn : 0 ≤ w)
    (hε : 4 * len P.H X ≤ ε * m) :
    ∃ g : IsoA X X, B.Packed p x w ε g.hom := by
  classical
  let q := ⌈(m : ℝ)*w+2⌉₊
  have hq : (q : ℝ) ≤ (m : ℝ)*w+2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  obtain ⟨σ,c⟩ := cobound_cuts F m q (maxCount h hu pos eq err hw _ (Nat.le_ceil _))
  obtain ⟨g,hg⟩ := hu.permutation eq σ
  refine ⟨g,fun Q hp b Z => ?_⟩
  have hh := h.upper Q hp b Z
  let v i := b.map (u i)
  have hv : Together v univ := hu.map b.scales
  have top := hv.top (by rwa [b.len_eq,b.len_eq])
  have mem (S) : b.sub (span u S) = span v S := (Slots.map u b.exact S).symm
  simp only [sub_self,zero_mul,add_zero,mem] at hh
  have defect (S : Finset ι) : rk (Z ⊓ span v (S.image σ)) ≤
      rk (Z ⊓ span v S) + gap Z ((b.map g.hom).push Z) := by
    rw [← Slots.push v σ (b.map g.hom)]
    · exact loss _ (b.exact.map_monic g.hom_monic) ..
    · intro i; unfold v; rw [← b.toAF.map_seq, hg]
  have k := c (fun S => rk (Z ⊓ span v S))
    (fun _ _ h => rk_mono (inf_le_inf_left _ (Slots.mono v h)))
    (by simp [Sb.rk_bot]) (hv.supermod Z) _ defect
  rw [top,inf_top_eq] at k
  have upper : rk Z ≤ len P.H X := (rk_mono le_top).trans (by rw [Sb.rk_top,b.len_eq])
  have qlt := mul_le_mul_of_nonneg_right hq (show 0 ≤ rk Z from (len Q.H).nonneg _)
  apply le_of_mul_le_mul_left _ hm
  linear_combination hh + k + qlt + err + 3 * upper + hε

variable (B x)

/-- Packing lemma. -/
theorem pack (club : Club p) (many : Plenty K) (hp : p P)
    {w : ℝ} (hw : B.d x ⊤ = w*len P.H X) (hn : 0 ≤ w)
    (ε : ℝ) (he : 0 < ε) :
    ∃ Q, p Q ∧ ∃ (b : BExt P Q) (g : IsoA (b X) (b X)),
      B.Packed p (b.act x) w ε g.hom := by
  rcases (len P.H).nonneg X |>.eq_or_lt with hz | hx
  · suffices h : B.Packed p x w ε (aid X) from ⟨P,hp,.id P,.refl X,h⟩
    intro Q _ b Z
    have h0 := B.map b x ⊤
    rw [b.toAF.sub_top, hw, ← hz, mul_zero] at h0
    exact ((B.mono _ le_top).trans h0.le).trans (add_nonneg (add_nonneg
      (mul_nonneg hn ((len Q.H).nonneg _)) (gap_nonneg ..)) he.le)
  obtain ⟨m,hm⟩ := exists_nat_gt (4 * len P.H X / ε)
  have pos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have mpos : 0 < m := by exact_mod_cast pos
  let J := Fin (m * (2*m))
  have jpos : (0 : ℝ) < Fintype.card J := by rw [Fintype.card_fin]; positivity
  obtain ⟨U,wU⟩ := many.bench hx _ (div_nonneg hx.le jpos.le)
  have eq : Fintype.card J * len P.H U = len P.H X := by rw [wU,mul_div_cancel₀ _ jpos.ne']
  have upos : 0 < len P.H U := wU ▸ div_pos hx jpos
  obtain ⟨Q,hq,b,u,F,V,hu,g⟩ := B.filled x club many hp upos eq mpos
  refine ⟨Q,hq,b, choose g hu (by rwa [b.len_eq]) (by rwa [b.len_eq,b.len_eq]) pos ?_ ?_ hn ?_⟩
  · rw [b.len_eq, ← eq,Fintype.card_fin]
    push_cast
    rw [← mul_assoc]
  · rw [← b.toAF.sub_top, B.map,b.len_eq,hw]
  · rw [b.len_eq]
    exact ((div_lt_iff₀' he).mp hm).le

end Bid
end OAI.NumberTheory.Langlands.Law
