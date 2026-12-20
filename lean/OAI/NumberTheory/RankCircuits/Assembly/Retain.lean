module

public import OAI.NumberTheory.RankCircuits.Assembly.Null
public import OAI.NumberTheory.RankCircuits.Flags.MeanValue

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param St Arena

variable {g : Scale} {A A' : Arena g} {V : A.Obj} {U : A'.Obj}

theorem tail_change_error (X Y : V.Pt) (Z W : U.Pt) {a b e : g.R} (hab : a ≤ b)
    (h : ∀ t, a ≤ t → t ≤ b → X.owe Y t ≤ Z.owe W t + e) :
    X.tail Y b ^ 2 - X.tail Y a ^ 2 ≤ Z.tail W b ^ 2 - Z.tail W a ^ 2 + 2*e*(b-a) := by
  have l := Scale.mean_value_sq hab (fun t => X.tail Y t ^ 2 - Z.tail W t ^ 2 - 2*e*t)
    (by legal) V.mass (by
      intro p q hp pq hq
      have := mul_le_mul_of_nonneg_left (h p hp (pq.trans hq)) (sub_nonneg.mpr pq)
      cash [X.tail_sq_upper Y p q,Z.tail_sq_lower W p q])
  cash

theorem tail_zero_le (X Y : V.Pt) (Z W : U.Pt) (u : X.UITail Y)
    (h : ∀ t, t ≤ 0 → t ≼ 1 → X.owe Y t ≤ₐ[2] Z.owe W t) :
    X.tail Y 0 ^ 2 ≤ₐ[2] Z.tail W 0 ^ 2 := by
  by_contra l
  let r := min 1 ((X.tail Y 0 ^ 2 - Z.tail W 0 ^ 2)/4)
  have p : 0 < r := by unfold r; trop
  have q : 1 ≼ r := by unfold r; trop
  obtain ⟨a,ha,fa,k⟩ := u.cut p q
  have b := tail_change_error X Y Z W (neg_nonpos.mpr ha) (e:=r/(a+1))
    (fun t lt rt => by trop [h t rt (by trop)])
  have g : r ≤ 1 := min_le_left ..
  have d : 2*(r/(a+1))*(0 - -a) ≤ 2*r := by cash -zeta
  have t : X.tail Y (-a) ^ 2 ≤ r := by cash -zeta
  have j : r ≤ (X.tail Y 0 ^ 2 - Z.tail W 0 ^ 2)/4 := min_le_right ..
  cash -zeta

variable {F : Type*}

/-- Midpoint rebate profile. The bar coefficient may be infinite. -/
structure Rebates (B : Bench V F) (red : V.Pt → U.Pt) (bar : g.R) : Prop where
  pos : 0 < bar
  deep : 1 ≼ bar
  owe (X Y t) : (red X).owe (red Y) t ≤ X.owe Y t
  mid (f j) : B.test f → B.test j → B.cost f ≼ 1 → B.cost j ≼ 1 →
    ∀ t, t ≼ 1 → ∃ z, B.test z ∧ B.pt z = (B.pt f).seg (B.pt j) (1/2) ∧
    2*B.cost z + bar*((B.pt f).owe (B.pt j) t - (red (B.pt f)).owe (red (B.pt j)) t)
      ≤ₐ[2] B.cost f + B.cost j

namespace Rebates

variable {r : ℝ} {W : Param → V.Pt} {B : Bench V F} {red : V.Pt → U.Pt} {bar : g.R}

lemma d₁ (b : Rebates B red bar) (X Y) : (red X).d₁ (red Y) ≤ X.d₁ Y :=
  add_le_add (b.owe ..) (b.owe ..)

lemma short (b : Rebates B red bar) (s : Short r W) : Short r (red ∘ W) := by
  intro p q
  apply AlmostLE.trans _ (s p q)
  exact .of_le (Pt.d_le_of_owe_le _ _ _ _ (fun _ _ => b.owe ..) (fun _ _ => b.owe ..))


lemma preserve (b : Rebates B red bar) (s : Low r W B) (p q : Param)
    (h : ∀ t, J r (p.chord q t) = J r p) (t : g.R) (ft : t ≼ 1) :
    (W p).owe (W q) t =ₐ[2] (red (W p)).owe (red (W q)) t := by
  let loss (X Y : V.Pt) := X.owe Y t - (red X).owe (red Y) t
  have key : loss (W p) (W q) / (10+2/bar) ≺ 1 := by
    apply tiny_of_le_real
    intro e he
    obtain ⟨f,j,hf,hj,df,dj,ff,fj,jam⟩ := s.jam p q h he
    obtain ⟨z,hz,m,k⟩ := b.mid f j hf hj ff fj t ft
    have l := jam z hz m
    shadow_part g.R at he
    change _ ≤ₐ[2] g.ofReal e at df dj
    have u : bar * loss (B.pt f) (B.pt j) ≤ 2*g.ofReal e := by unfold loss; trop
    have v : loss (B.pt f) (B.pt j) ≤ 2/bar * g.ofReal e := by cash -zeta [b.pos]
    have c : loss (W p) (W q) ≤ loss (B.pt f) (B.pt j) + 10*g.ofReal e := by
      unfold loss
      trop [(B.pt f).abs_owe_sub (B.pt j) (W p) (W q) t,
        (red (B.pt f)).abs_owe_sub (red (B.pt j)) (red (W p)) (red (W q)) t,
        b.d₁ (B.pt f) (W p), b.d₁ (B.pt j) (W q)]
    have n : 0 ≤ loss (W p) (W q) := sub_nonneg.mpr (b.owe ..)
    change _ ≤ g.ofReal e
    cash -zeta only [b.pos,c,v,n]
  unfold loss at key
  trop [b.pos,b.deep]

/-- Retention of isometric chamber sheets under specializing. -/
theorem retain (b : Rebates B red bar) (hr : 0 < r) (s : Low r W B)
    (u : ∀ p q, (W p).UI (W q)) (k : Slip (red ∘ W)) :
    Sheet r (red ∘ W) := by
  let v := b.short s.sheet.short
  apply v.null hr k
  intro p q h
  rw [← v.eq_iff hr, ← sq_ρ hr]
  apply le_antisymm
  · cash [v.le p q,v.nonneg p q]
  have h' (t) : J r (q.chord p t) = J r q := by
    simpa using show J r ((p.chord q 1).chord (p.chord q 0) t) = J r (p.chord q 1) from
      by rw [chord_chord,h,h]
  shadow_part g.R [s.sheet p q, v.finite p q]
  have d {A : Arena g} {V : A.Obj} (X Y : V.Pt) :
      X.d Y ^ 2 = X.tail Y 0 ^ 2 + Y.tail X 0 ^ 2 := by flat X Y; cash
  rw [d,d]
  exact (tail_zero_le _ _ _ _ (u p q).pos (fun t _ f => (b.preserve s p q h t f).le)).add
    (tail_zero_le _ _ _ _ (u p q).neg (fun t _ f => (b.preserve s q p h' t f).le))
