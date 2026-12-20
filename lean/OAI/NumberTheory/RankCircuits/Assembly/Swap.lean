module

public import OAI.NumberTheory.RankCircuits.Assembly.Grab
public import OAI.NumberTheory.RankCircuits.Assembly.Reach

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

namespace Bench

open Param St

variable {g : Scale} {A : Arena g} {V : A.Obj} {F : Type*}

/-- Destination witness with room to trade. -/
def Seeds (B : Bench V F) (room : F → Prop) (Y : V.Pt) : Prop :=
  ∀ e : ℝ, 0 < e → ∃ z k, room z ∧ Capped (B.cost z) e ∧
    0 < k ∧ Capped (((B.pt z).grab Y (g.ofReal k)).d Y) e

/-- Forward gauge profile. k is desired (real) exchange radius.
Use the approximate graph to carry f over toward z, grabbing at radius k. -/
def Trade (B : Bench V F) (room : F → Prop) (X Y : V.Pt) : Prop :=
  ∀ (k e : ℝ), 0 < k → 0 < e →
    ∃ u : V.Pt → V.Pt, Capped ((u X).gap Y (2*g.ofReal k)) e ∧
    (∀ P Q, (u P).d (u Q) = P.d Q) ∧
    ∀ f z, B.test f → room z → ∃ w, B.test w ∧
      B.cost w ≤ₐ[2] B.cost f + B.cost z + g.ofReal e ∧
      Capped ((B.pt w).d ((B.pt z).grab (u (B.pt f)) (g.ofReal k))) e

variable {B : Bench V F} {room : F → Prop} {X Y : V.Pt}

theorem trade_step (P Q T : V.Pt) {k e : ℝ} (hk : 0 < k) (he : 0 < e)
    (gap : Capped (P.gap Q (2*g.ofReal k)) (e^2/(2*k))) :
    Capped ((T.grab P (g.ofReal k)).d (T.grab Q (g.ofReal k))) e := by
  have kk : 0 ≤ g.ofReal k := by shadow_part g.R at hk; exact hk.le
  let x := (T.grab P (g.ofReal k)).d (T.grab Q (g.ofReal k))
  have g' := gap.mul ((show HasSt (2:g.R) 2 from HasSt.ofNat 2).mul (.ofReal g k)) (by cash)
  have h : Capped (x^2) (e^2) :=
    (g'.mono (by cash)).down (.of_le (P.d_grab_gap Q T _ kk))
  have s := has_sts (by trop : x ≼ 1)
  exact (Capped.st s).mono (by cash [h.back (s.pow 2)])

private theorem chain {P Q R : V.Pt} {a b : ℝ}
    (p : Capped (P.d Q) a) (q : Capped (Q.d R) b) : Capped (P.d R) (a+b) :=
  (p.add q).down (.of_le (P.d_triangle Q R))

theorem Trade.reach (t : B.Trade room X Y) (y : B.Seeds room Y) {D H : ℝ}
    (x : B.Reach X D H) : B.Reach Y D H := by
  intro r hr
  let e := r/4
  have he : 0 < e := by cash unfold [e]
  obtain ⟨z,k,hz,cz,hk,j⟩ := y e he
  obtain ⟨f,hf,d,cf⟩ := x e he
  obtain ⟨u,p,iso,a⟩ := t k (min e (e^2/(2*k))) hk (by cash)
  obtain ⟨w,hw,cw,l⟩ := a f z hf hz
  refine ⟨w,hw,?_,?_⟩
  · rw [← iso] at d
    have b := d.down (.of_le ((u (B.pt f)).d_grab (u X) (B.pt z) (g.ofReal k)))
    exact (chain (chain l b) (chain (trade_step _ _ _ hk he (p.mono (min_le_right ..))) j)).mono
      (by cash unfold [e])
  · exact (((cf.add cz).add (Capped.refl _)).down cw).mono (by cash unfold [e])


theorem rescue (u : X.UI Y) {e : ℝ} (he : 0 < e) (T : V.Pt) (h : Capped (T.d X) (e/8)) :
    ∃ k > (0:ℝ), Capped ((T.grab Y (g.ofReal k)).d Y) e := by
  change _ ≤ₐ[2] g.ofReal _ at h
  rw [St.cast_div] at h
  have e8 : g.ofReal 8 = 8 := St.cast_ofNat _ _
  rw [e8] at h
  shadow_part g.R at he
  have i : T.d X ≤ g.ofReal e / 4 := by trop
  have r : 0 < g.ofReal e / 4 := by cash
  obtain ⟨a,ha,fa,ta⟩ := u.pos.cut r (by trop)
  obtain ⟨b,hb,fb,tb⟩ := u.neg.cut r (by trop)
  obtain ⟨k,hk⟩ := bdd_by_real (by trop : 1+a+b ≼ 1)
  change _ ≤ g.ofReal k at hk
  have pk : 0 < g.ofReal k := by cash
  refine ⟨k,?_,AlmostLE.of_le ?_⟩
  · shadow_part g.R; exact pk
  change _ ≤ g.ofReal e
  have p : T.tail Y (-g.ofReal k) ≤ g.ofReal e / 2 := by
    have l : X.tail Y (-g.ofReal k) ≤ _ := X.tail_mono Y X Y le_rfl le_rfl (by cash : _ ≤ -a)
    cash [T.abs_tail_sub Y X Y (-g.ofReal k), Y.d_self]
  have q : Y.tail T (-g.ofReal k) ≤ g.ofReal e / 2 := by
    have l : Y.tail X (-g.ofReal k) ≤ _ := Y.tail_mono X Y X le_rfl le_rfl (by cash : _ ≤ -b)
    cash [Y.abs_tail_sub T Y X (-g.ofReal k), Y.d_self]
  cash [T.miss_grab Y _ pk.le]

theorem seeds {W : Param → V.Pt} {r a : ℝ} (ui : ∀ p q, (W p).UI (W q))
    (recov : ∀ p : Param, p.θ = a → { B with test := room }.Recovery (W p) (J r p))
    (q) : B.Seeds room (W q) := by
  intro e he
  obtain ⟨p,hp,low⟩ := exists_cheap r a (by cash : 0 < e/2)
  obtain ⟨z,hz,d,c⟩ := recov p hp (e/8) (by cash)
  rw [zero_add] at d
  obtain ⟨k,hk,kd⟩ := rescue (ui p q) he _ d
  exact ⟨z,k,hz,c.mono (by cash),hk,kd⟩

theorem relay {W : ℝ → Param → V.Pt} {r : ℝ} (ui : ∀ a p q, (W a p).UI (W a q))
    (recov : ∀ p : Param, { B with test := room }.Recovery (W p.θ p) (J r p))
    (t : ∀ a q, B.Trade room (W 0 q) (W a q) ∧ B.Trade room (W a q) (W 0 q))
    (a q D H) : B.Reach (W 0 q) D H ↔ B.Reach (W a q) D H := by
  have s (b) : B.Seeds room (W b q) :=
    seeds (a:=b) (r:=r) (ui b) (by rintro p rfl; exact recov p) q
  exact ⟨(t a q).1.reach (s a),(t a q).2.reach (s 0)⟩
