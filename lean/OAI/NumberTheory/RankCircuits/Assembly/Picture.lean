module

public import OAI.NumberTheory.RankCircuits.Assembly.Tiles

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology
open Window MeasureTheory

structure Picture (I : Type) (A : Set Nat.Primes) where
  S : Scene
  t : ℝ
  d : Recipe
  e : Return
  U : ℝ
  C : I → Cell
  jitter_ok : d.η = jitter S.X
  inside : ∀ i, 0 ≤ (C i).x ∧ (C i).x ≤ U
  apart : ∀ i j, i ≠ j → 100 < |(C i).x-(C j).x|
  avoid : ∀ i j k, i ≠ j → ∀ a b : ℕ, 0 < a → 0 < b → a+b ≤ 8 →
    10 < |a*(C i).x + b*(C j).x - ((a:ℝ)+b)*(C k).x|
  rank : d.rank = true → e.ζ = 1 ∧ ∀ i, (C i).σ = 1
  span : 100 * (U+1) < logp e.p
  prime : e.p ∈ A

theorem Return.large (e : Return) : 2 * logp e.p ≤ e.gap := by
  cash [e.hk, logp_pos e.p] unfold [gap]

namespace Picture

variable {I : Type} {A : Set Nat.Primes} (P : Picture I A)

def layer (i : I) (h : Bool) : Cell :=
  { (if h then (P.C i).echo P.e else P.C i) with a := (P.C i).a }

def On (i j : I) (h : Bool) : Prop :=
  i ≠ j ∧ (h = false → (P.C i).x < (P.C j).x)

open Classical

abbrev Page (i : I) := (P.C i).Tiles P.S

abbrev StripIdx := Σ i, P.Page i

def arc (i j : I) (h : Bool) : Finset PPIdx :=
  if P.On i j h then patch A ((P.C j).x - (P.layer i h).x) else ∅

abbrev Edges :=
  Σ (i : I) (j : I) (h : Bool), ↥(P.arc i j h) × (P.Page i × P.Page j)

def plan : Layout P.StripIdx P.Edges where
  d := P.d
  ret := P.e
  slot j := (P.layer j.1.1 j.2).strip P.S P.t j.1.2
  step a :=
    let i := a.1
    let j := a.2.1
    let h := a.2.2.1
    let s := a.2.2.2
    ⟨s.1.1,(⟨i,s.2.1⟩,h),(⟨j,s.2.2⟩,false)⟩

theorem false_layer (i) : P.layer i false = P.C i := rfl

theorem true_layer (i) : P.layer i true = (P.C i).echo P.e := rfl

theorem xpos (i h) : (P.layer i h).x = (P.C i).x - (if h then P.e.gap else 0) := by
  cases h
  · simp [false_layer]
  · rfl

private theorem step_inj : Function.Injective P.plan.step := by
  rintro ⟨i,j,h,⟨p,_⟩,u,v⟩ ⟨i',j',h',⟨p',_⟩,u',v'⟩ h
  cases h
  rfl

private theorem layer_sep (i j : I) (h k : Bool) (x)
    (hi : x ∈ (P.layer i h).box P.t) (hj : x ∈ (P.layer j k).box P.t) :
    i = j ∧ h = k := by
  rw [Cell.box, xpos, Set.mem_Ioc] at hi hj
  have hk : h = k := by
    cases h <;> cases k
    · rfl
    · simp at hi hj
      exfalso; cash [P.inside i,P.inside j,P.span,P.e.large] unfold [width] over ℝ
    · simp at hi hj
      exfalso; cash [P.inside i,P.inside j,P.span,P.e.large] unfold [width] over ℝ
    · rfl
  subst k
  refine ⟨?_,rfl⟩
  by_contra hij
  cash [P.apart i j hij] unfold [width] over ℝ

private theorem pow_size (p : PPIdx) : 0 < ppow p ∧ ppow p ≤ 2 := by
  unfold ppow; split <;> decide

variable {i j i' j' : I} {h k : Bool} {p q : PPIdx}

theorem arc_data (hp : p ∈ P.arc i j h) :
    P.On i j h ∧ p.1 ∈ A ∧
      |(P.C j).x - ((P.C i).x - (if h then P.e.gap else 0)) - ppow p * logp p.1| ≤ 1 := by
  unfold arc at hp
  split at hp
  · refine ⟨‹_›,?_⟩
    rw [mem_patch,xpos] at hp
    exact hp
  · simp at hp

private theorem diff_ret (hp : p ∈ P.arc i j h) : p.1 ≠ P.e.p := by
  intro he
  obtain ⟨ha,-,hb⟩ := P.arc_data hp
  rw [he] at hb
  have hi := P.inside i; have hj := P.inside j
  have span := P.span
  have size := pow_size p
  cases h
  · simp at hb; cash over ℝ
  · simp [Return.gap] at hb
    have he : 2 * P.e.k = ppow p := by
      cash [P.e.hk] over ℝ
    rw [show (2:ℝ)*P.e.k = ppow p by exact_mod_cast he] at hb
    cash [P.apart i j ha.1] over ℝ

private theorem cross_return (hp : p ∈ P.arc i j true) (hq : q ∈ P.arc i' j' k)
    (e : p.1 = q.1) : k = true ∧ ppow p = ppow q := by
  have h₁ := (P.arc_data hp).2.2
  simp only [↓reduceIte,e] at h₁
  have hl : 10*(P.U + 1) < logp q.1 := by
    cash [P.span,P.e.large,P.inside i,P.inside j,pow_size p]
  have h₂ := (P.arc_data hq).2.2
  cases k
  · simp at h₂
    exfalso
    cash [P.inside i',P.inside j',pow_size q] over ℝ
  · simp at h₂
    refine ⟨rfl, ?_⟩
    cash [P.inside i,P.inside j,P.inside i',P.inside j'] over ℝ

private theorem mixed (hp : p ∈ P.arc i j false) (hq : q ∈ P.arc i' j' k)
    (e : p.1 = q.1) : i ≠ j' := by
  cases k
  swap
  · cases (P.cross_return hq hp e.symm).1
  rintro rfl
  obtain ⟨hp,-,ha⟩ := P.arc_data hp
  obtain ⟨hq,-,hb⟩ := P.arc_data hq
  have hne : i' ≠ j := fun he =>
    (hq.2 rfl).not_ge (by rw [he]; exact (hp.2 rfl).le)
  rw [e] at ha
  simp at ha hb
  have nh := pow_size p; have ng := pow_size q
  have hg := P.avoid i' j i hne (ppow p) (ppow q) nh.1 ng.1 (by cash)
  cash over ℝ

private theorem same_lt (hp : p ∈ P.arc i j h) (hq : q ∈ P.arc i' j' k)
    (e : p.1 = q.1) (hn : i = i' ∨ j = j') (hl : ppow p < ppow q) : False := by
  cases h
  swap; · exact hl.ne (P.cross_return hp hq e).2
  cases k
  swap; · exact hl.ne' (P.cross_return hq hp e.symm).2
  have h₁ : ppow p = 1 := by cash [pow_size p,pow_size q]
  have h₂ : ppow q = 2 := by cash [pow_size p,pow_size q]
  obtain ⟨-,-,ha⟩ := P.arc_data hp
  obtain ⟨hq,-,hb⟩ := P.arc_data hq
  simp [e,h₁] at ha
  simp [h₂] at hb
  rcases hn with rfl|rfl
  · cash [P.avoid i j' j hq.1 1 1 (by decide) (by decide) (by decide)] over ℝ
  · cash [P.avoid i' j i hq.1 1 1 (by decide) (by decide) (by decide)] over ℝ

private theorem same (hp : p ∈ P.arc i j h) (hq : q ∈ P.arc i' j' k)
    (e : p.1 = q.1) (hn : i = i' ∨ j = j') : p = q := by
  have he : ppow p = ppow q :=
    le_antisymm (not_lt.mp (P.same_lt hq hp e.symm (hn.imp Eq.symm Eq.symm)))
      (not_lt.mp (P.same_lt hp hq e hn))
  refine Prod.ext e ?_
  unfold ppow at he
  cases hp' : p.2 <;> cases hq' : q.2 <;> simp [hp',hq'] at *

theorem legal : P.plan.Legal A where
  prime := P.prime
  pairs i := (P.C i.1).strip_echo P.S P.t i.2 P.e
  rank h := by
    obtain ⟨h₁,h₂⟩ := P.rank h
    refine ⟨h₁,?_⟩
    rintro ⟨⟨i,u⟩,(_|_)⟩
    · exact h₂ i
    · change P.e.ζ * (P.C i).σ = 1
      rw [h₁,h₂,mul_one]
  separate := by
    rintro ⟨⟨i,u⟩,h⟩ ⟨⟨j,v⟩,k⟩ x hi hj
    obtain ⟨rfl,rfl⟩ := P.layer_sep i j h k x
      ((P.layer i h).strip_sub P.S P.t u hi) ((P.layer j k).strip_sub P.S P.t v hj)
    cases (P.layer i h).strip_sep P.S P.t u v hi hj
    rfl
  span := by
    rintro ⟨i,u⟩ ⟨j,v⟩
    change ((P.C i).strip P.S P.t u).x + ((P.C i).strip P.S P.t u).ℓ <
      ((P.C j).strip P.S P.t v).x + logp P.e.p
    cash [(P.C i).strip_ends P.S P.t u,(P.C j).strip_ends P.S P.t v,P.span,P.inside i,P.inside j]
      unfold [width]
  edges := by
    rintro ⟨i,j,h,⟨p,hp⟩,u,v⟩
    exact ⟨(P.arc_data hp).2.1,P.diff_ret hp⟩
  injective := P.step_inj
  route := by
    rintro ⟨i,j,h,⟨p,hp⟩,u,v⟩ ⟨i',j',k,⟨q,hq⟩,u',v'⟩ e
    constructor
    · intro H
      cases H
      exact P.mixed hp hq e rfl
    · rintro (H|H)
      · cases H; exact P.same hp hq e (.inl rfl)
      · cases H; exact P.same hp hq e (.inr rfl)
