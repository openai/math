module

public import OAI.NumberTheory.RankCircuits.Assembly.Exhaust
public import OAI.NumberTheory.RankCircuits.Assembly.Angular
public import OAI.NumberTheory.RankCircuits.Assembly.Capped
public import OAI.NumberTheory.RankCircuits.Flags.UI

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param St

variable {g : Scale} {A : Arena g} {V : A.Obj}
variable {r : ℝ} {W : Param → V.Pt}

/-- Standard part contraction. -/
def Short (r : ℝ) (W : Param → V.Pt) : Prop :=
  ∀ p q, (W p).d (W q) ≤ₐ[2] g.ofReal (ρ r p q)

/-- Exact standard part distances. -/
def Sheet (r : ℝ) (W : Param → V.Pt) : Prop :=
  ∀ p q, HasSt ((W p).d (W q)) (ρ r p q)

/-- Shear invariance through standard part. -/
def Slip (W : Param → V.Pt) : Prop :=
  ∀ p q k, (W (p.shear k)).d (W (q.shear k)) =ₐ[2] (W p).d (W q)

theorem Sheet.short (s : Sheet r W) : Short r W :=
  fun p q => AlmostEq.le (s p q)

theorem Sheet.slip (s : Sheet r W) : Slip W := by
  intro p q k
  apply ((s _ _).eq (s _ _)).mp
  simp

namespace Short

theorem finite (s : Short r W) (p q) : (W p).d (W q) ≼ 1 := by trop [s p q]

theorem le (s : Short r W) (p q) : sts ((W p).d (W q)) ≤ ρ r p q := by
  shadow_part g.R [s.finite p q]
  exact s p q

theorem nonneg (s : Short r W) (p q) : 0 ≤ sts ((W p).d (W q)) := by
  shadow_part g.R [s.finite p q]
  trop

theorem eq_iff (s : Short r W) (hr : 0 < r) (p q) :
    sts ((W p).d (W q)) ^ 2 = dsq r p q ↔ HasSt ((W p).d (W q)) (ρ r p q) := by
  rw [← sq_ρ hr, sq_eq_sq₀ (s.nonneg p q) (ρ_nonneg ..)]
  shadow_part g.R [s.finite p q]
  rfl

theorem shadow (s : Short r W) (hr : 0 < r) (h : Slip W) :
    Shadow r (fun p q => sts ((W p).d (W q))) where
  hr := hr
  nonneg := s.nonneg
  symm p q := by rw [(W p).d_comm]
  tri p q t := by
    shadow_part g.R [s.finite p q,s.finite q t,s.finite p t]
    trop [(W p).d_triangle (W q) (W t)]
  le p q := by rw [← sq_ρ hr]; cash [s.nonneg p q,s.le p q]
  shift p q k := by
    shadow_part g.R [s.finite (p.shear k) (q.shear k),s.finite p q]
    exact h p q k
  quad p q a b := by
    shadow_part g.R [s.finite p q,s.finite a b,s.finite p a,s.finite p b,s.finite q a,s.finite q b]
    refine .of_le ?_
    cash [(W p).d_quad (W a) (W b) (W q),(W a).d_comm (W q),(W b).d_comm (W q),
      sq_nonneg ((W p).d (W a) - (W q).d (W b))]

theorem null (s : Short r W) (hr : 0 < r) (h : Slip W)
    (e : ∀ p q : Param, (∀ t, J r (p.chord q t) = J r p) →
      HasSt ((W p).d (W q)) (ρ r p q)) : Sheet r W := by
  intro p q
  rw [← s.eq_iff hr]
  exact (s.shadow hr h).exhaust_null (fun _ _ k => (s.eq_iff hr ..).mpr (e _ _ k)) p q

theorem cone (s : Short r W) (hr : 0 < r) (h : Slip W)
    (l : ∀ p q, J r p * exp (-√(b r) * sts ((W p).d (W q))) ≤ J r q)
    (e : ∀ p q : Param, p.θ = q.θ → HasSt ((W p).d (W q)) (ρ r p q)) :
    Sheet r W := by
  intro p q
  rw [← s.eq_iff hr]
  exact (s.shadow hr h).exhaust_cone l (fun _ _ k => (s.eq_iff hr ..).mpr (e _ _ k)) p q

theorem uitail (s : Short r W) (e : ∀ p q : Param, p.θ = q.θ → (W p).UITail (W q))
    (p q) : (W p).UITail (W q) := by
  intro b hb hb'
  apply tiny_of_le_real
  intro a ha
  obtain ⟨t,ht,h⟩ := detour r p (q.θ-p.θ) ha
  let u := t.shear (q.θ-p.θ)
  have hu : u.θ = q.θ := by simp [u,shear]; cash
  have k := (W p).tail_triangle (W t) (W q) (-(b/2)) (-(b/2))

  rw [show -(b/2)+-(b/2)=-b by ring] at k
  have j := (W t).tail_triangle (W u) (W q) 0 (-(b/2))
  rw [zero_add] at j
  have l := lt_of_le_of_lt (s.le t u) h
  shadow_part g.R [s.finite t u] at l
  change _ ≤ g.ofReal a
  have p₀ : 0 ≤ b/2 := by trop
  have p₁ : 1 ≺ b/2 := by trop
  trop [e p t ht p₀ p₁, e u q hu p₀ p₁, (W t).tail_le_d (W u)]

theorem ui (s : Short r W) (e : ∀ p q : Param, p.θ = q.θ → (W p).UI (W q))
    (p q) : (W p).UI (W q) :=
  ⟨s.uitail (fun _ _ h => (e _ _ h).pos) p q, s.uitail (fun _ _ h => (e _ _ h).pos) q p⟩


theorem finite_tail (s : Short r W) (m : V.mass ≼ 1) (p q) (u : ℝ) :
    (W p).tail (W q) (g.ofReal u) ≼ 1 := by
  have h : (W p).tail (W q) (g.ofReal u)^2 ≤
      2 * ((W p).d (W q)^2 + g.ofReal u ^2 * V.mass) := by
    flat (W p) (W q)
    rename_i x y
    cash [sq_nonneg (x-y-g.ofReal u)]
  trop [s.finite p q]

end Short

def TailSlip (W : Param → V.Pt) : Prop :=
  ∀ p q k (u : ℝ), (W (p.shear k)).tail (W (q.shear k)) (g.ofReal u) =ₐ[2]
    (W p).tail (W q) (g.ofReal u)

namespace Sheet

theorem chord (s : Sheet r W) (p q) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ((W p).seg (W q) (g.ofReal t)).d (W (p.chord q t)) ≺ 1 := by
  have e : (1-t) * ρ r p (p.chord q t)^2 + t * ρ r q (p.chord q t)^2
      - t*(1-t)*ρ r p q^2 = 0 := by
    have a := ρ_chord r p q 0 t
    have b := ρ_chord r p q 1 t
    rw [chord_zero] at a; rw [chord_one] at b
    rw [a,b,mul_pow,mul_pow,sq_abs,sq_abs]
    ring
  shadow_part g.R [s p (p.chord q t), s q (p.chord q t), s p q] at e
  shadow_part g.R at ht
  shadow_part g.R at ht'
  trop [(W p).d_seg_sq (W q) (W (p.chord q t)) ht ht']

private theorem seg_tail (X Y : V.Pt) {t : g.R} (ht : 0 ≤ t) (ht' : t ≤ 1) (u : g.R) :
    X.tail (X.seg Y t) (t*u) = t * X.tail Y u := by
  suffices X.tail (X.seg Y t) (t*u) ^ 2 = t^2 * X.tail Y u^2 by cash
  flat X Y
  rw [← mul_pow]; congr 1; cash

theorem profile (s : Sheet r W) (h : TailSlip W) (m : V.mass ≼ 1) :
    Profile r (fun p q u => sts ((W p).tail (W q) (g.ofReal u))) where
  shear p q k u := by
    shadow_part g.R [s.short.finite_tail m (p.shear k) (q.shear k) u,s.short.finite_tail m p q u]
    exact h p q k u
  lip p q a b u := by
    shadow_part g.R [s.short.finite_tail m p q u,s.short.finite_tail m a b u,s p a,s q b]
    exact .of_le ((W p).abs_tail_sub _ _ _ _)
  stretch p q t ht u := by
    let b := p.chord q t
    have e : p.chord b t⁻¹ = q := by
      have := chord_chord p q 0 t (t⁻¹)
      rwa [chord_zero, show (1-t⁻¹)*0 + t⁻¹*t = 1 by cash,chord_one] at this
    change sts ((W p).tail (W b) _) = _
    shadow_part g.R [s.short.finite_tail m p b (t*u),s.short.finite_tail m p q u]
    rw [St.cast_mul]
    have d := s.chord p b (t:=t⁻¹) (by cash) (by cash)
    rw [e, St.cast_inv] at d
    shadow_part g.R at ht
    have f := seg_tail (W p) (W b) (t:=(g.ofReal t)⁻¹)
      (by cash) (by cash) (g.ofReal t*g.ofReal u)
    rw [show (g.ofReal t)⁻¹ * (g.ofReal t*g.ofReal u) = g.ofReal u by cash] at f
    have k := (W p).abs_tail_sub ((W p).seg (W b) (g.ofReal t)⁻¹) (W p) (W q) (g.ofReal u)
    rw [Arena.Pt.d_self] at k
    have l : (W p).tail (W b) (g.ofReal t*g.ofReal u) = g.ofReal t *
        (W p).tail ((W p).seg (W b) (g.ofReal t)⁻¹) (g.ofReal u) := by rw [f]; cash
    rw [l]
    exact AlmostEq.mul_left (by trop) (by trop)

theorem shear_law (s : Sheet r W) (h : TailSlip W) (m : V.mass ≼ 1) {k : ℝ} (hk : k ≠ 0)
    (p : Param) :
    ∃ w > (0:ℝ), dsq r p (p.shear k) = 2*w^2 ∧
    ∀ u : ℝ, (W p).tail (W (p.shear k)) (g.ofReal (w*u)) =ₐ[2]
      g.ofReal w * (W (y 0)).tail (W diagTest) (g.ofReal u) := by
  obtain ⟨w,hw,e,j⟩ := (s.profile h m).angular (p:=p) (q:=p.shear k)
    (by simp [shear]; exact hk) rfl (by simp [shear,row,SPD.logdet_hv])
  refine ⟨w,hw,e,fun u => ?_⟩
  have := j u
  shadow_part g.R [s.short.finite_tail m p (p.shear k) (w*u),s.short.finite_tail m (y 0) diagTest u] at this
  exact this

end Sheet

theorem TailSlip.slip (h : TailSlip W) (s : Short r W) : Slip W := by
  intro p q k
  have a := h p q k 0
  have b := h q p k 0
  rw [St.cast_zero] at a b
  have e (X Y : V.Pt) : X.d Y ^ 2 = X.tail Y 0 ^ 2 + Y.tail X 0 ^ 2 := by
    flat X Y; cash
  have f : (W (p.shear k)).d (W (q.shear k)) ^ 2 =ₐ[2] (W p).d (W q) ^ 2 := by
    rw [e,e]
    have n := s.finite p q
    have u := e (W p) (W q)
    exact (a.pow (by trop) 2).add (b.pow (by trop) 2)
  apply ((has_sts (s.finite _ _)).eq (has_sts (s.finite _ _))).mp
  apply (sq_eq_sq₀ (s.nonneg _ _) (s.nonneg _ _)).mp
  shadow_part g.R [s.finite (p.shear k) (q.shear k),s.finite p q]
  exact f
