module

public import OAI.NumberTheory.RankCircuits.Assembly.Reach

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param St

variable {g : Scale} {A : Arena g} {V : A.Obj} {F : Type*}

namespace Bench

variable (B : Bench V F)

def Deal (X : V.Pt) (d c : ℝ) :=
  ∃ f, B.test f ∧ Capped ((B.pt f).d₁ X) d ∧ Capped (B.cost f) c

def bids (X : V.Pt) (radius : ℝ) : Set ℝ :=
  {c | ∃ d < radius, B.Deal X d c}

/-- Convex test class, convex cost. -/
def Spreads :=
  ∀ f h, B.test f → B.test h → ∀ t ∈ Set.Icc (0:ℝ) 1,
    ∃ j, B.test j ∧ B.pt j = (B.pt f).seg (B.pt h) (g.ofReal t) ∧
      B.cost j ≤ₐ[2] (g.ofReal (1-t)) * B.cost f + g.ofReal t * B.cost h

variable {B} {X Y Z : V.Pt} {d c : ℝ}

lemma Floor.deal (h : B.Floor) (k : B.Deal X d c) : 0 ≤ c := by
  obtain ⟨f,hf,_,hc⟩ := k
  exact (hc.down (h _ hf)).nonneg

lemma Deal.nonneg (h : B.Deal X d c) : 0 ≤ d := by
  obtain ⟨f,_,k,_⟩ := h
  exact (k.down (by trop)).nonneg

lemma Deal.mono (h : B.Deal X d c) {d' c' : ℝ} (hd : d ≤ d') (hc : c ≤ c') :
    B.Deal X d' c' := by
  obtain ⟨f,hf,k,l⟩ := h
  exact ⟨f,hf,k.mono hd,l.mono hc⟩

lemma Floor.bounded (h : B.Floor) (X radius) : BddBelow (B.bids X radius) :=
  ⟨0,by rintro c ⟨_,_,k⟩; exact h.deal k⟩

end Bench

/-- Local witnesses for a low chamber. Reference sheet point p₀.
Error at each q controlled with adjustable gauge tolerance R and trade radius k. -/
structure Low (r : ℝ) (W : Param → V.Pt) (B : Bench V F) : Prop where
  m : V.mass ≼ 1
  sheet : Sheet r W
  floor : B.Floor
  spread : B.Spreads
  witness : ∃ (p₀ : Param) (C : ℝ → ℝ), ∀ q k R, 0 < k → 0 < R →
    B.Deal (W q)
      (R + ρ r p₀ q ^ 2 / k)
      (C (J r q) * (1+k/R))

namespace Low

variable {r : ℝ} {W : Param → V.Pt} {B : Bench V F}

lemma bids (s : Low r W B) (q) {e : ℝ} (he : 0 < e) :
    (B.bids (W q) e).Nonempty := by
  obtain ⟨p,C,h⟩ := s.witness
  exact ⟨_,_,by cash, h q ((2*ρ r p q ^2 + 1)/e) (e/2) (by cash) (by cash)⟩

lemma near (s : Low r W B) {p q} {X Y : V.Pt} {d e t : ℝ}
    (x : Capped (X.d₁ (W p)) d) (y : Capped (Y.d₁ (W q)) e)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Capped ((X.seg Y (g.ofReal t)).d₁ (W (p.chord q t))) ((1-t)*d + t*e) := by
  let Z := (W p).seg (W q) (g.ofReal t)
  let P := W (p.chord q t)
  have a : Z.d P ≺ 1 := s.sheet.chord _ _ ht ht'
  apply ((x.scale (sub_nonneg.mpr ht')).add (y.scale ht)).down
  change _ ≤ₐ[2] g.ofReal (1-t) * _ + g.ofReal t * _
  rw [cast_sub,cast_one]
  shadow_part g.R at ht
  shadow_part g.R at ht'
  have b : Z.d₁ P ≺ 1 := by trop [Z.d₁_le_d P, s.m, Scale.R.sqrt_props V.mass]
  apply AlmostLE.trans _ (.of_le (X.d₁_seg (W p) Y (W q) ht ht'))
  change (X.seg Y (g.ofReal t)).d₁ P ≤ₐ[2] (X.seg Y (g.ofReal t)).d₁ Z
  trop [(X.seg Y (g.ofReal t)).d₁_triangle Z P]

lemma chord (s : Low r W B) {p q} {d e c a t : ℝ}
    (x : B.Deal (W p) d c) (y : B.Deal (W q) e a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    B.Deal (W (p.chord q t)) ((1-t)*d + t*e) ((1-t)*c + t*a) := by
  obtain ⟨f,hf,df,cf⟩ := x
  obtain ⟨j,hj,dj,cj⟩ := y
  obtain ⟨z,hz,k,l⟩ := s.spread f j hf hj t ⟨ht,ht'⟩
  exact ⟨z,hz,by rw [k]; exact s.near df dj ht ht',
    ((cf.scale (sub_nonneg.mpr ht')).add (cj.scale ht)).down l⟩

private lemma tri (s : Low r W B) (p q a) : ρ r p a ≤ ρ r p q + ρ r q a := by
  shadow_part g.R [s.sheet p a,s.sheet p q,s.sheet q a]
  exact .of_le ((W p).d_triangle (W q) (W a))

private lemma far (s : Low r W B) (p q : Param)
    (h : ∀ t, J r (p.chord q t) = J r p) :
    ∃ a b : ℝ, ∀ n ≥ (1:ℝ),
      B.Deal (W (p.chord q (n^3))) (a*n^2) (b*n^2) := by
  obtain ⟨p₀,C,w⟩ := s.witness
  let K := ρ r p₀ p + ρ r p q
  refine ⟨1+K^2, 2*|C (J r p)|, fun n hn => ?_⟩
  apply (w _ (n^4) (n^2) (by cash) (by cash)).mono
  · have d : ρ r p₀ (p.chord q (n^3)) ≤ n^3*K := by
      apply (s.tri _ p _).trans
      have l := ρ_chord r p q 0 (n^3)
      rw [chord_zero,sub_zero,abs_of_pos (by cash)] at l
      rw [l]
      cash [one_le_pow₀ (n:=3) hn, ρ_nonneg r p₀ p, n^3*ρ r p₀ p] unfold [K]
    have j := pow_le_pow_left₀ (ρ_nonneg ..) d 2
    cash
  · rw [h, show n^4/n^2 = n^2 by cash]
    cash [one_le_pow₀ (n:=2) hn, |C (J r p)| *(1+n^2)]

lemma relay (s : Low r W B) (p q : Param) (h : ∀ t, J r (p.chord q t) = J r p)
    {c e : ℝ} (hp : c ∈ B.bids (W p) e) {δ : ℝ} (hδ : 0 < δ) :
    c+δ ∈ B.bids (W q) e := by
  obtain ⟨a,b,u⟩ := s.far p q h
  obtain ⟨d,hd,k⟩ := hp
  obtain ⟨n,hn,ha,hb⟩ : ∃ n ≥ (1:ℝ), a/n < e-d ∧ b/n < δ := by
    obtain ⟨n,hn⟩ := exists_gt (max 1 (max (a/(e-d)) (b/δ)))
    exact ⟨n,by cash,by cash,by cash⟩
  have m := s.chord k (u n hn) (t:=(n^3)⁻¹) (by cash) (by cash [one_le_pow₀ (n:=3) hn])
  have j := chord_chord p q 0 (n^3) ((n^3)⁻¹)
  rw [chord_zero,mul_zero,zero_add,inv_mul_cancel₀ (by cash),chord_one] at j
  have alg (d a : ℝ) (hd : 0 ≤ d) : (1-(n^3)⁻¹)*d + (n^3)⁻¹*(a*n^2) ≤ d+a/n := by
    rw [show (n^3)⁻¹*(a*n^2) = a/n by field_simp]
    cash
  rw [j] at m
  exact ⟨d+a/n,by cash,m.mono (alg _ _ k.nonneg) ((alg _ _ (s.floor.deal k)).trans (by cash))⟩

/-- On each generating null chord, for any tolerance, there are endpoint test
flags close to the centers in d₁ such that midpoint rebate must be small.
No attainment or completion. The cost upper bounds are individually finite,
but may diverge as tolerance goes to zero. -/
theorem jam (s : Low r W B) (p q : Param) (h : ∀ t, J r (p.chord q t) = J r p)
    {e : ℝ} (he : 0 < e) :
    ∃ f j, B.test f ∧ B.test j ∧
      Capped ((B.pt f).d₁ (W p)) e ∧ Capped ((B.pt j).d₁ (W q)) e ∧
      B.cost f ≼ 1 ∧ B.cost j ≼ 1 ∧
      ∀ z, B.test z → B.pt z = (B.pt f).seg (B.pt j) (1/2) →
        B.cost f + B.cost j ≤ 2*B.cost z + g.ofReal e := by
  let m := p.chord q (1/2)
  let S := B.bids (W m) e
  obtain ⟨c,hc,l⟩ := exists_lt_of_csInf_lt
    (s.bids m he) (show sInf S < sInf S + e/8 by cash)
  have k (u) : c+e/8 ∈ B.bids (W (p.chord q u)) e :=
    s.relay m _ (by intro; unfold m; rw [chord_chord,h,h]) hc (by cash)
  have kp := k 0
  have kq := k 1
  rw [chord_zero] at kp
  rw [chord_one] at kq
  obtain ⟨a,ha,f,hf,df,cf⟩ := kp
  obtain ⟨b,hb,j,hj,dj,cj⟩ := kq
  have ff : B.cost f ≼ 1 := by trop [s.floor f hf]
  have fj : B.cost j ≼ 1 := by trop [s.floor j hj]
  refine ⟨_,_,hf,hj,df.mono ha.le,dj.mono hb.le,ff,fj, ?_⟩
  intro z hz mid
  by_contra! save
  have fz : B.cost z ≼ 1 := by trop [s.floor z hz]
  have near := s.near df dj (t:=1/2) (by cash) (by cash)
  have j2 : g.ofReal 2 = 2 := cast_ofNat ..
  rw [cast_div,cast_one,j2,←mid] at near
  have deal : sts (B.cost z) ∈ S := ⟨_,by cash,z,hz,near,.st (has_sts fz)⟩
  have lim : sInf S ≤ sts (B.cost z) := csInf_le (s.floor.bounded ..) deal
  have h' : 2*sts (B.cost z)+e ≤ sts (B.cost f) + sts (B.cost j) := by
    shadow_part g.R [fz,ff,fj]
    exact .of_le save.le
  cash [cf.back (has_sts ff), cj.back (has_sts fj)]
