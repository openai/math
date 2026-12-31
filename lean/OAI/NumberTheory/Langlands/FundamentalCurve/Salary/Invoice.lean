module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Salary.Twist
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Table
import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile
import Mathlib.Tactic.LinearCombination

/-!
# Invoice additivity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Salary

open Down Spindle ED
open scoped Ac

variable {G : Ac} [Abel G] [Measured G] {J : Type} (S : Atelier G J) {X Y : G}

/-- A triple of mass, price, call. The strike is understood. -/
abbrev Bill := ℝ × ℝ × ℝ

/-- Invoice for an interval. -/
def bill (j : J) (u : ℝ) (x : S.M X) (K H : Sb X) : Bill :=
  (rk H - rk K, S.d j x H - S.d j x K, win (S.d j x) K H u)

lemma bill_self (j : J) (u : ℝ) (x : S.M X) (K) : bill S j u x K K = 0 := by
  have h : (fun Z : Set.Icc K K ↦ gain (S.d j x) u K Z) = fun _ ↦ 0 := by
    funext Z
    rw [Z.2.2.antisymm Z.2.1]; simp [gain]
  unfold bill win
  rw [h]
  simp

variable [S.Tame] (j : J) (u : ℝ)

lemma bill_plus (x : S.M X) (y : S.M Y) {K H : Sb X} {A B : Sb Y}
    (e : K ≤ H) (f : A ≤ B) :
    bill S j u (S.plus x y) (K.prod A) (H.prod B) =
      bill S j u x K H + bill S j u y A B := by
  unfold bill
  simp only [Sb.rk_eq, Length.sb_prod, S.d_plus, S.win_plus _ _ _ e f]
  rw [add_sub_add_comm, add_sub_add_comm (S.d ..)]
  rfl

variable {S}

lemma bill_part {x : S.M X} {y : S.M Y} {q : Sq X Y} (p : S.Part x y q)
    {K H} (e : K ≤ H) :
    bill S j u x (q.pull K) (q.pull H) = bill S j u y K H := by
  simp [bill, Atelier.rk_pull, p.pull, p.win_pull _ _ e]

lemma bill_sub {x : S.M X} {y : S.M Y} {f : Mor X Y} (s : S.Sub S.tr x y f)
    {K H} (e : K ≤ H) :
    bill S j u y (f.push K) (f.push H) = bill S j u x K H := by
  simpa only [Sq.mono_pull] using bill_part j u s.part e

lemma bill_tray {ι : Type} [Fintype ι] {x : S.M X} {y : S.M Y}
    {p : Pack X Y ι} (h : S.Tray x p y) :
    bill S j u y ⊥ ⊤ = Fintype.card ι • bill S j u x ⊥ ⊤ := by
  have col (c : Col) : bill S j u (S.col c x) ⊥ ⊤ =
      Fintype.card c.pos • bill S j u x ⊥ ⊤ := by
    induction c with
    | zero =>
      have : (⊤ : Sb (0 : G)) = ⊥ :=
        (len_faithful G).sb_eq_zero.mp (by simp)
      change bill S j u S.nil ⊥ ⊤ = Fintype.card Empty • _
      rw [this, bill_self, Fintype.card_empty, zero_smul]
    | one =>
      change bill S j u x .. = Fintype.card Unit • _
      simp
    | plus c d hc hd =>
      change bill S j u (S.plus (S.col c x) (S.col d x)) ⊥ ⊤ =
        Fintype.card (c.pos ⊕ d.pos) • _
      rw [Fintype.card_sum, add_smul, ← hc, ← hd, ← bill_plus _ _ _ _ _ bot_le bot_le]
      simp
  obtain ⟨c, ⟨e⟩⟩ := Col.exists_pos ι
  have i := ((S.col_tray c x).re e).iso h (S.iso_refl ..)
  have a := bill_sub j u i.sub (show (⊥ : Sb _) ≤ ⊤ from bot_le)
  rw [Mor.push_bot, Mor.push_top, IsoA.hom_epic _ |>.range, col] at a
  rwa [Fintype.card_congr e]

section
variable [Division] {d : Type} [Fintype d] {A : Diagram d G} {T : S.Table A}

lemma bill_sale {x : S.M X} {K H W n} (h : T.Sale W n x K H)
    (t : Toll G) :
    bill (twist S t) j u x K H = n • bill (twist S t) j u (T.m W) ⊥ ⊤ := by
  obtain ⟨ι, _, Y, y, p, rfl, h, q, k, rfl, rfl⟩ := h
  have i : (twist S t).Tray (T.m W) p y :=
    ⟨fun a ↦ twist_sound t (h.inc a), fun a ↦ twist_sound t (h.proj a)⟩
  exact (bill_part j u (twist_part t k) (show (⊥ : Sb _) ≤ ⊤ from bot_le)).trans
    (bill_tray j u i)

end

omit [Measured G] in
private lemma push_desc {Z : G} (f : Mor X Z) (g : Mor Y Z) (A : Sb X) (B : Sb Y) :
    (bip.desc f g).push (A.prod B) = f.push A ⊔ g.push B := by
  apply eq_of_forall_ge_iff
  intro U
  simp [Mor.push_le_iff, Sb.prod_le, ← Mor.seq_pull]

lemma bill_sum (t : Toll G)
    {ι : Type} [Fintype ι] {A : ι → G} {x : ∀ i, S.M (A i)} {y : S.M Y}
    {f : ∀ i, Mor (A i) Y} (sound : ∀ i, S.Sound (x i) y (f i))
    (hr : Finset.univ.sup (fun i ↦ (f i).range) = ⊤)
    (hl : ∑ i, len G (A i) = len G Y)
    (hd : ∑ i, S.d S.tr (x i) ⊤ = S.d S.tr y ⊤)
    {K H : ∀ i, Sb (A i)} (le : ∀ i, K i ≤ H i) :
    bill (twist S t) j u y
      (Finset.univ.sup fun i ↦ (f i).push (K i))
      (Finset.univ.sup fun i ↦ (f i).push (H i))
    = ∑ i, bill (twist S t) j u (x i) (K i) (H i) := by
  classical
  have build (s : Finset ι) : ∃ (Z : G) (z : S.M Z) (g : Mor Z Y) (P Q : Sb Z),
      S.Sound z y g ∧ P ≤ Q ∧
      len G Z = ∑ i ∈ s, len G (A i) ∧
      S.d S.tr z ⊤ = ∑ i ∈ s, S.d S.tr (x i) ⊤ ∧
      g.range = s.sup (fun i ↦ (f i).range) ∧
      g.push P = s.sup (fun i ↦ (f i).push (K i)) ∧
      g.push Q = s.sup (fun i ↦ (f i).push (H i)) ∧
      bill (twist S t) j u z P Q = ∑ i ∈ s, bill (twist S t) j u (x i) (K i) (H i) := by
    induction s using Finset.induction_on with
    | empty =>
      have e : (⊤ : Sb (0 : G)) = ⊥ := (len_faithful G).sb_eq_zero.mp (by simp)
      exact ⟨_, S.nil, 0, ⊥, ⊥, S.good_zero .., by simp [e, S.d_bot, bill_self]⟩
    | @insert i s hi ih =>
      obtain ⟨Z,z,g,P,Q,a,b,c,d,r,p,q,v⟩ := ih
      refine ⟨_, S.plus (x i) z, _, _, _, (sound i).desc a, Sb.prod_mono (le i) b, ?_⟩
      erw [bill_plus (twist S t) j u (x i) z (le i) b]
      simp [bip.range_desc, push_desc, S.plus_top, hi,c,d,r,p,q,v]
  obtain ⟨Z,z,g,P,Q,a,b,c,d,r,p,q,v⟩ := build Finset.univ
  have m : S.Sub S.tr z y g :=
    ⟨a,(len_faithful G).monic_of_rk (by rw [Length.rk,r,hr,c,hl,Length.sb_top]),
      by rw [r,hr,d,hd]⟩
  rw [← p, ← q, ← v]
  exact bill_sub _ _ (twist_sub t m) b

end OAI.NumberTheory.Langlands.FundamentalCurve.Salary
