/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.HP
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κH : HX.Sig G} {H : HX G κH} {I : NSA.Obj.{0}}
variable {V W : H.Obj}

section

variable [Nonempty I] [Testable I]

def low (f : I → G.R) : G.R :=
  if h : Legal f then f h.exists_min.choose else 0

theorem low_spec {f : I → G.R} (hf : Legal f) :
    (∃ i, f i = low f) ∧ ∀ j, low f ≤ f j := by
  rw [low, dite_eq_left hf]
  exact ⟨⟨_, rfl⟩, hf.exists_min.choose_spec⟩

theorem low_eq {f : I → G.R} (hf : Legal f) (i : I) (hi : ∀ j, f i ≤ f j) :
    low f = f i := by
  obtain ⟨⟨k,hk⟩,h⟩ := low_spec hf
  exact le_antisymm (h i) (hk ▸ hi k)

end

@[legal] theorem legal_low : Legal (@low G) := by
  legal_intro P I hI ne hne t ht f hf
  have : ∀ p, Nonempty (I p) := ne
  have : ∀ p, Testable (I p) := t
  obtain ⟨i,hi,h⟩ := hf.asLegal.choose_min hI.asLegal
  rw [show (fun p => low (f p)) = fun p => f p (i p) from
    funext fun p => low_eq (by legal) _ (h p)]
  legal

/-- Cost of mask M on input A. -/
def toll (c : G.R) (A M : V.Sub) : G.R := A.leak M + c * M.dim

@[legal] theorem legal_toll : Legal (@toll G _ H) := by unfold toll; legal

section
variable [HFinite I] [Nonempty I] [Testable I] [Testable (HP.Hist G I)]

def expected (c : G.R) (A : I → V.Sub) (M : V.Sub) : G.R :=
  avg fun i => toll c (A i) M

def penalty (c : G.R) (A : I → V.Sub) : G.R :=
  low fun t => expected c A (HP.mask A t)

end

@[legal] theorem legal_expected [Testable I] : Legal (@expected G _ H I) := by unfold expected; legal
@[legal] theorem legal_penalty [Testable I] : Legal (@penalty G _ H I) := by unfold penalty expected; legal

theorem toll_gap (c : G.R) (A M : V.Sub) :
    toll c A M = c * A.dim + (1-c) * A.leak M + c * M.leak A := by
  unfold toll Sub.leak
  rw [inf_comm A]
  cash

theorem toll_nonneg {c : G.R} (hc : 0 ≤ c) (A M : V.Sub) : 0 ≤ toll c A M := by
  cash only [hc, M.dim_nonneg, A.leak_nonneg M] unfold [toll]

theorem toll_floor {c : G.R} (hc : 0 ≤ c) (hc' : c ≤ 1) (A M : V.Sub) :
    c * A.dim ≤ toll c A M := by
  rw [toll_gap]; cash only [hc,hc',A.leak_nonneg M,M.leak_nonneg A]

theorem toll_leak (c : G.R) (A B M : V.Sub) :
    toll c A M ≤ A.leak B + toll c B M := by
  cash only [A.leak_triangle B M] unfold [toll]

theorem toll_image_le {c : G.R} (hc : 0 ≤ c) (f : V ⟶ₕ W) (A M : V.Sub) :
    toll c (f.image A) (f.image M) ≤ toll c A M := by
  cash only [hc,f.leak_image_le A M,f.dim_image_le M] unfold [toll]

theorem toll_grade (c : G.R) (f : V ⟶ₕ W)
    (A : V.Sub) (B : W.Sub) (M : V.Sub) (N : W.Sub) :
    toll c (f.stop A B) (f.stop M N) + toll c (f.pass A B) (f.pass M N)
    ≤ toll c A M + toll c B N := by
  cash only [f.leak_stop_pass A M B N, f.dim_stop_pass M N] unfold [toll]

variable [HFinite I] [Nonempty I] [Testable I] [Testable (HP.Hist G I)]

theorem exists_penalty (c : G.R) (A : I → V.Sub) (ha : Legal A) :
    ∃ M, penalty c A = expected c A M := by
  obtain ⟨_,h⟩ := (low_spec (f := fun t => expected c A (HP.mask A t)) (by legal)).1
  exact ⟨_, h.symm⟩

theorem penalty_le_mask (c : G.R) (A : I → V.Sub) (ha : Legal A)
    (t : HP.Token G I) :
    penalty c A ≤ expected c A (HP.mask A t) :=
  (low_spec (by legal)).2 t

omit [Testable (HP.Hist G I)] in
theorem expected_score (c : G.R) (A : I → V.Sub) (ha : Legal A) (M : V.Sub) :
    expected c A M + HP.score A (1-c) M = avg (fun i => (A i).dim) := by
  unfold expected HP.score HP.cost
  focus_sum
  intro i
  unfold toll Sub.leak
  rw [inf_comm M]
  cash

theorem penalty_le (c : G.R) (A : I → V.Sub) (ha : Legal A) (M : V.Sub) :
    penalty c A ≤ expected c A M + HP.error V.dim := by
  obtain ⟨t,h⟩ := HP.hit A ha (1-c)
  cash only [penalty_le_mask c A ha t, h M,
    expected_score c A ha M, expected_score c A ha (HP.mask A t)]

theorem penalty_nonneg {c : G.R} (hc : 0 ≤ c) (A : I → V.Sub) (ha : Legal A) :
    0 ≤ penalty c A := by
  obtain ⟨M,h⟩ := exists_penalty c A ha
  rw [h, expected]; focus_sum
  exact fun _ => toll_nonneg hc _ _

theorem penalty_floor {c : G.R} (hc : 0 ≤ c) (hc' : c ≤ 1)
    (A : I → V.Sub) (ha : Legal A) :
    c * avg (fun i => (A i).dim) ≤ penalty c A := by
  obtain ⟨M,h⟩ := exists_penalty c A ha
  rw [h, expected]; focus_sum
  exact fun _ => toll_floor hc hc' _ _

theorem penalty_le_dim (c : G.R) (A : I → V.Sub) (ha : Legal A) :
    penalty c A ≤ avg (fun i => (A i).dim) := by
  obtain ⟨t,ht⟩ := HP.has_bot A
  refine (penalty_le_mask c A ha t).trans ?_
  rw [ht,expected]; focus_sum
  intro i
  simp [toll,Sub.leak]

theorem penalty_le_full (c : G.R) (A : I → V.Sub) (ha : Legal A) :
    penalty c A ≤ c * V.dim := by
  obtain ⟨t,ht⟩ := HP.has_top A
  refine (penalty_le_mask c A ha t).trans ?_
  rw [ht,expected]; focus_sum
  intro i
  simp [toll]

theorem penalty_bot {c : G.R} (hc : 0 ≤ c) :
    penalty c (fun _ : I => (⊥ : V.Sub)) = 0 := by
  refine le_antisymm ?_ (penalty_nonneg hc _ (by legal))
  refine (penalty_le_dim _ _ (by legal)).trans ?_
  focus_sum
  intro i; simp

/-- Comparing mask problems by pushing along a hom. -/
theorem penalty_image {c : G.R} (hc : 0 ≤ c) (f : V ⟶ₕ W)
    (A : I → V.Sub) (ha : Legal A) (B : I → W.Sub) (hb : Legal B)
    (u : G.R) (hu : ∀ i, (B i).leak (f.image (A i)) ≤ u) :
    penalty c B ≤ penalty c A + u + HP.error W.dim := by
  obtain ⟨M,h⟩ := exists_penalty c A ha
  rw [h]
  refine (penalty_le c B hb (f.image M)).trans (add_le_add_left ?_ _)
  unfold expected; focus_sum
  intro i
  cash only [hu i, toll_leak c (B i) (f.image (A i)) (f.image M), toll_image_le hc f (A i) M]

/-- Grading penalties: across the same hom for all samples. -/
theorem penalty_grade (c : G.R) (f : V ⟶ₕ W)
    (A : I → V.Sub) (B : I → W.Sub)
    (S : I → V.Sub) (P : I → W.Sub) (u : G.R)
    (hu : ∀ i, (S i).leak (f.stop (A i) (B i)) + (P i).leak (f.pass (A i) (B i)) ≤ u)
    (ha : Legal A := by legal) (hb : Legal B := by legal)
    (hs : Legal S := by legal) (hp : Legal P := by legal) :
    penalty c S + penalty c P ≤
      penalty c A + penalty c B + u + HP.error V.dim + HP.error W.dim := by
  obtain ⟨M,h⟩ := exists_penalty c A ha
  obtain ⟨N,j⟩ := exists_penalty c B hb
  have hstep : expected c S (f.stop M N) + expected c P (f.pass M N) ≤
      expected c A M + expected c B N + u := by
    unfold expected; focus_sum
    intro i
    cash only [hu i, toll_leak c (S i) (f.stop (A i) (B i)) (f.stop M N),
      toll_leak c (P i) (f.pass (A i) (B i)) (f.pass M N),
      toll_grade c f (A i) (B i) M N]
  cash only [h,j,hstep,penalty_le c S hs (f.stop M N),penalty_le c P hp (f.pass M N)]

end OAI.NumberTheory.RankCircuits.SQ
