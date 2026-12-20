module

public import OAI.NumberTheory.RankCircuits.XL.EC.Spinnaker
public import OAI.NumberTheory.RankCircuits.XL.EC.NorthStar
public import OAI.NumberTheory.RankCircuits.XL.EC.Vane
public import OAI.NumberTheory.RankCircuits.XL.Sys.Jump
public import OAI.NumberTheory.RankCircuits.XL.Reef.Jetty
public import OAI.NumberTheory.RankCircuits.XL.Gal.Twist
public import OAI.NumberTheory.RankCircuits.XL.Classic.Concert
public import OAI.NumberTheory.RankCircuits.XL.Classic.Reverie
public import OAI.NumberTheory.RankCircuits.XL.Classic.Completion
public import OAI.NumberTheory.RankCircuits.XL.Classic.Flower
public import OAI.NumberTheory.RankCircuits.XL.Classic.Twist
public import OAI.NumberTheory.RankCircuits.XL.Seed.Octagon

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

open North Gal Reef Classic Filter
open Nat (Primes)

variable {p : Primes} {V : GRep p} {E : WeierstrassCurve ℚ} {A : Atlas}

theorem often_ur (e : A.Everywhere V) : ∀ᶠ q in cofinite, V.Ur q := by
  filter_upwards [A.often, eventually_cofinite_ne p] with q h n
  exact (e q n).ur.mp h

/-- Rather than announcing a twist-invariance theorem, arrange for the
twist as part of the jump problem instance. -/
structure Spot (E : WeierstrassCurve ℚ) (V : GRep p) : Prop where
  realizes : Realizes E V
  adequate : V.Adequate
  mild : V.Mild
  often : ∀ᶠ q in cofinite, V.Ur q

def Ready (p : Primes) : Prop :=
  ∀ {E : WeierstrassCurve ℚ} [E.IsShortNF] [E.IsElliptic] {V : GRep p},
    Spot E V → Signal p V.trFr

variable [E.IsElliptic] [E.IsShortNF]

theorem Ready.strong [Ledge] [Twist] [Concert] [Reverie] (r : Ready p) (hp : 2 < p.val)
    (m : Matches E A) (h : Clear p E) : A.Strong := by
  obtain ⟨V,v,a⟩ := h
  have ea := m p hp V v
  obtain ⟨W,d,nd,mi,ad,h⟩ := Twist.find hp V (often_ur ea)
  obtain ⟨z,hz,n,_,χ,hχ⟩ := turnVane d nd
  have nz : z ≠ 0 := fun eq => nd (Rat.cast_eq_zero.mp (hz.symm.trans (by rw [eq]; simp)))
  have split (g : GQ) : g z = z ∨ g z = -z :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hz,map_ratCast])
  let D := short (d^2*E.a₄) (d^3*E.a₆)
  have : D.IsElliptic := short_ell _ _ (by kron_ideal [nd, short_nd E])
  have ha : (spread D QB).a₄ = z ^ 4 * (spread E QB).a₄ := by
    simp [spread,D,←hz,show (z ^ 2)^2 = z^4 by ring]
  have hb : (spread D QB).a₆ = z ^ 6 * (spread E QB).a₆ := by
    simp [spread,D,←hz,show (z ^ 2)^3 = z^6 by ring]
  have w : Realizes D W := by
    apply v.twist (scale z nz ha hb)
    intro g
    rcases split g with e | e
    · refine .inl ⟨(h z hz g).1 e, fun P => Pt.ext ?_ ?_ ?_⟩
      all_goals simp [x_scale,y_scale,e]
    · refine .inr ⟨(h z hz g).2 e, fun P => Pt.ext ?_ ?_ ?_⟩
      all_goals simp [x_scale,y_scale,sneg,e,show (-z)^3 = -(z^3) by ring]
  obtain ⟨B,mB,-⟩ := Ledge.matchPoly D
  have eb := mB p hp W w
  have spot : Spot D W := ⟨w, ad a, mi, often_ur eb⟩
  have weak := Reverie.weak hp (r spot) eb.traces
  apply Concert.upgrade (pervasive m)
  apply weak.twist χ
  filter_upwards [hχ,ea.traces,eb.traces] with q hq hx hy
  apply Int.cast_injective (α := ℤ_[p])
  rw [Int.cast_mul, ← hx, ← hy]
  unfold GRep.trFr GRep.tr
  rcases split (loc q (frob q)) with u|u
  · have e : χ q.val = 1 := by
      apply Int.cast_injective (α := QB)
      exact mul_right_cancel₀ nz (by rw [← hq,u,Int.cast_one,one_mul])
    rw [(h z hz _).1 u,e,Int.cast_one,one_mul]
  · have e : χ q.val = -1 := by
      apply Int.cast_injective (α := QB)
      exact mul_right_cancel₀ nz (by rw [← hq,u]; simp)
    rw [(h z hz _).2 u,e]
    simp

section Jump
variable [Seed.Octagon] [Sys.Jump]

/-- Jumping from an Artin seed. -/
theorem ready3 : Ready p3 := by
  intro E _ _ V s
  obtain ⟨W,N,he,pos,-,bud,away⟩ := Seed.Octagon.bloom p3 rfl V.bar s.adequate
  refine Sys.Jump.signal ?_ bud
  exact
    { prime := .inl rfl
      same := he
      adequate := s.adequate
      mild := s.mild
      good := s.often
      level := pos
      good_bound := fun q h u => Nat.factorization_eq_zero_of_not_dvd
        ((away q h).2.2.1 (he ▸ u.bar))
      inv_bound := fun e => absurd e (by decide)
      finite := fun _ q h => (away q h).1
      tame_bound := fun _ q h t => (away q h).2.2.2 (he ▸ t.bar) }

variable [Ledge] [Twist] [Concert] [Reverie] [Spinnaker]

/-- Switching. -/
theorem ready5 : Ready p5 := by
  intro E _ _ V s
  obtain ⟨D,_,_,c,W,w,e⟩ := Spinnaker.turn s.realizes
  obtain ⟨B,m,-⟩ := Ledge.matchPoly D
  have g := m p5 (by decide) W w
  obtain ⟨N,h⟩ := Ready.strong ready3 (by decide) m c
  refine Sys.Jump.signal ?_ (h.bud g.traces)
  exact
    { prime := .inr rfl
      same := e
      adequate := s.adequate
      mild := s.mild
      good := s.often
      level := h.pos
      good_bound := fun q n u => (h.good q).mp ((g q n).ur.mpr u)
      inv_bound := fun _ q n i => by
        by_cases hg : B.good q
        · rw [(h.good q).mp hg]; exact Nat.zero_le _
        · rw [(h.bad q hg).mp (((g q n).inv.mp i).resolve_left hg)]
      finite := fun u => absurd u (by decide)
      tame_bound := fun u => absurd u (by decide) }

end Jump

open Analytic

omit [E.IsShortNF] [E.IsElliptic] in
theorem Beacon.spill [Generic] (light : Beacon E) : Spill E Xcyc := by
  obtain ⟨D,_,_,hj,f⟩ := @Generic.curve _ (Classical.typeDecidableEq _)
  exact light Xcyc_root D hj f

variable [Ledge] [Concert] [Reverie] [Generic] [Jetty]

omit [E.IsShortNF] in
theorem Beacon.strong (light : Beacon E) (m : Matches E A) : A.Strong := by
  obtain ⟨P,h⟩ := light.spill
  obtain ⟨p,hp,-,V,v,i⟩ := dark_tate m 0
  exact Concert.upgrade (pervasive m) (Reverie.weak hp (Jetty.signal P h hp V v i)
    (m p hp V v).traces)

variable [Seed.Octagon] [Sys.Jump] [Twist] [Spinnaker]

theorem strongShort (m : Matches E A) : A.Strong := by
  by_cases h : Clear p3 E
  · exact Ready.strong ready3 (by decide) m h
  by_cases h' : Clear p5 E
  · exact Ready.strong ready5 (by decide) m h'
  exact Beacon.strong (Spinnaker.light h h') m

omit [E.IsShortNF] in
theorem strong (m : Matches E A) : A.Strong := by
  obtain ⟨c,_⟩ := E.exists_variableChange_isShortNF
  exact strongShort (m.change c rfl)

/-- Modularity in a literal series sense. There is a level with a weight-two
cusp form matching the Euler product including bad primes, and a Fricke sign
(see Strong). The level is partially controlled; we do not here discuss
minimality, the arithmetic conductor, modular parametrizations, etc. -/
theorem modular (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ A : Atlas, A.Strong ∧ ∀ q : Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q := by
  obtain ⟨A,m,h⟩ := Ledge.matchPoly E
  exact ⟨A,strong m,h⟩

theorem completionExistence : CompletionExistence := by
  intro E hE
  obtain ⟨A,s,h⟩ := modular E
  exact s.complete E h
