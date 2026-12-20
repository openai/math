module

public import OAI.NumberTheory.RankCircuits.Assembly.Sheet
public import OAI.NumberTheory.RankCircuits.Assembly.Cone

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open NSA Growth
open scoped Topology

open Param St

variable {g : Scale} {A : Arena g}

structure Bench (V : A.Obj) (F : Type*) where
  pt : F → V.Pt
  test : F → Prop
  cost : F → g.R

variable {V : A.Obj} {F : Type*}

namespace Bench

variable (B : Bench V F)

/-- Affordability via tests. E.g. raw flags in a fixed box.
`D` is distance allowance and `H` price allowance. -/
def Reach (X : V.Pt) (D H : ℝ) :=
  ∀ e : ℝ, 0 < e → ∃ f, B.test f ∧ Capped ((B.pt f).d X) (D+e) ∧ Capped (B.cost f) (H+e)

def Recovery (X : V.Pt) (H : ℝ) := B.Reach X 0 H

def Floor := ∀ f, B.test f → 0 ≤ₐ[2] B.cost f

/-- Benchmark prox lower bound, cost + weight * squared distance. -/
def Moreau (X : V.Pt) (weight bound : ℝ) :=
  ∀ f, B.test f →
  g.ofReal bound ≤ₐ[2] B.cost f + g.ofReal weight * (B.pt f).d X ^ 2

variable {B} {X Y : V.Pt} {D H : ℝ}

theorem Reach.of_test {f} (h : B.test f) (d : Capped ((B.pt f).d X) D)
    (c : Capped (B.cost f) H) :
    B.Reach X D H :=
  fun _ he => ⟨_,h,d.mono (by cash),c.mono (by cash)⟩

theorem Reach.nonneg (h : B.Reach X D H) : 0 ≤ D := by
  apply le_of_forall_pos_le_add
  intro e he
  obtain ⟨_,_,d,_⟩ := h e he
  exact (d.down (by trop)).nonneg

theorem Reach.trans (h : B.Reach X D H) {R : ℝ} (r : Capped (X.d Y) R) :
    B.Reach Y (D+R) H := by
  intro e he
  obtain ⟨f,hf,d,c⟩ := h e he
  refine ⟨f,hf,?_,c⟩
  rw [add_right_comm]
  exact (d.add r).down (.of_le ((B.pt f).d_triangle X Y))

theorem Moreau.lower {w m : ℝ} (h : B.Moreau X w m) (hw : 0 ≤ w) (k : B.Reach X D H) :
    m ≤ H + w * D^2 := by
  have a (e : ℝ) (he : 0 < e) : m ≤ H + e + w * (D+e)^2 := by
    obtain ⟨f,hf,d,c⟩ := k e he
    have s := has_sts (by trop : (B.pt f).d X ≼ 1)
    have n : 0 ≤ sts ((B.pt f).d X) := by shadow_part g.R [s]; trop
    have r := (c.add ((Capped.st (s.pow 2)).scale hw)).down (h f hf)
    exact (r.mono (by cash [d.back s])).back (.ofReal _ _)
  have c : Continuous (fun e => H+e+w*(D+e)^2) := by fun_prop
  have := ge_of_tendsto (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0))
    (eventually_mem_nhdsWithin.mono (fun _ he => a _ he))
  simpa

theorem Floor.moreau {w m : ℝ} (h : B.Floor) (hw : 0 < w)
    (k : ∀ D H, B.Reach X D H → m ≤ H + w * D^2) : B.Moreau X w m := by
  intro f hf
  by_contra c
  shadow_part g.R at hw
  have n := h f hf
  have s := has_sts (by trop : (B.pt f).d X ≼ 1)
  have t := has_sts (by trop : B.cost f ≼ 1)
  have := k _ _ (.of_test hf (.st s) (.st t))
  shadow_part g.R [s,t] at this
  exact c this

theorem Recovery.reach (h : B.Recovery X H) (r : Capped (X.d Y) D) :
    B.Reach Y D H := by simpa using Reach.trans h r

theorem Recovery.mono (h : B.Recovery X H) {S : ℝ} (hs : H ≤ S) : B.Recovery X S := by
  intro e he
  obtain ⟨f,hf,d,c⟩ := h e he
  exact ⟨f,hf,d,c.mono (by cash)⟩

theorem Recovery.refine (h : B.Recovery X H)
    {test : F → Prop} (hs : ∀ f, B.test f → test f) :
    { B with test }.Recovery X H := by
  intro e he
  obtain ⟨f,hf,d,c⟩ := h e he
  exact ⟨f,hs _ hf,d,c⟩

end Bench

/-- Thin calibration premises in one chamber. `W a` uses a gauge,
with `a=0` for pure synthetic and `a=p.θ` for own-frame at p. -/
structure Rig (r : ℝ) (W : ℝ → Param → V.Pt) (B : Bench V F) : Prop where
  hr : 0 < r
  floor : B.Floor
  short : ∀ a, Short r (W a)
  /-- Lane tangency Moreau test at own-frame points. -/
  ray (p : Param) (h : p.θ ≠ 0) (t : ℝ) (ht : 0 < t) :
    B.Moreau (W p.θ (step r p t)) (L r p / (2*t)) (L r p * (1+b r*t/2))
  recover (p : Param) : B.Recovery (W p.θ p) (J r p)
  /-- Reach invariant from approximate gauges on a thin slot. -/
  link (a : ℝ) (q : Param) (D H : ℝ) : B.Reach (W 0 q) D H ↔ B.Reach (W a q) D H

namespace Rig

variable {r : ℝ} {W : ℝ → Param → V.Pt} {B : Bench V F}

theorem cone (s : Rig r W B) {a D H : ℝ} {q : Param} (h : B.Reach (W a q) D H) :
    J r q * exp (-√(b r) * D) ≤ H := by
  by_contra! hh
  obtain ⟨p,hp,hl,t,ht,k⟩ := shoot s.hr q h.nonneg hh
  have h' := (s.link p.θ q D H).mp ((s.link _ _ _ _).mpr h)
  have u : Capped _ _ := s.short p.θ q (step r p t)
  have hb := b_pos s.hr
  have hn := L_nonneg s.hr p
  have m := (s.ray p hp t ht).lower (by cash) (h'.trans u)
  have l : (D + ρ r q (step r p t))^2 < b r * t^2 := by
    rw [← sq_sqrt hb.le, ← mul_pow]
    exact pow_lt_pow_left₀ k (add_nonneg h.nonneg (ρ_nonneg ..)) (by decide)
  cash [L r p / (2*t) * (b r*t^2)]

theorem recovery (s : Rig r W B) (a : ℝ) (q : Param) : B.Recovery (W a q) (J r q) :=
  (s.link ..).mp ((s.link ..).mpr (s.recover q))

theorem sheet (s : Rig r W B) (a : ℝ) (h : Slip (W a))
    (e : ∀ p q : Param, p.θ = q.θ → HasSt ((W a p).d (W a q)) (ρ r p q)) :
    Sheet r (W a) := by
  refine (s.short a).cone s.hr h ?_ e
  intro p q
  apply s.cone (a:=a)
  rw [(W a p).d_comm]
  exact (s.recovery a q).reach (.st (has_sts ((s.short a).finite q p)))

/-- Thin prox lower for export via VB. -/
theorem moreau (s : Rig r W B) (a : ℝ) {m : ℝ} (hm : 0 < m) (v : ℝ) :
    B.Moreau (W a (x r m v)) (m/2) (r + m/2 * (b r * (r/m)^2)) := by
  apply s.floor.moreau (by cash)
  intro D H h
  rw [← dsq_xy s.hr m v]
  exact (horizontal s.hr hm v D).trans (by gcongr; exact s.cone h)
