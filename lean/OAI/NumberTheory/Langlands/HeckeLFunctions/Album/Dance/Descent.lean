module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.DescendDiv
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.DeckCut
public import OAI.NumberTheory.Langlands.TwistPair

/-!
# Descent: final predicate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported
variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}
variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (N : Cutoff) (E : Twist Γ)

variable [G.DivPull] [HaveOmega k]

variable (p : A.Plays d₀ d)

section Product

variable {E} {F I : Twist Γ} {u} (h : Twist.Product E F I u)
  {i j : ℤ}

/-- Cup on deck hypercohomology with coefficients. -/
def cup : r.Total N E →ₗ[ℂ] r.Total N F →ₗ[ℂ] r.Total N I :=
  Hyper.H.cup (r.deck.tags.mu ((A.band N).down r) h)

/-- Model product on the invariant pieces. -/
def prod (x : r.Out E i) (y : r.Out F j) : r.Out I (i+j) :=
  r.model.prod h x y

omit [G.DivPull] [HaveOmega k] in
lemma prod_val (x : r.Out E i) (y : r.Out F j) :
    (r.prod h x y).val = H.prodRE P.n u x.val y.val := rfl

omit [G.DivPull] [HaveOmega k] in
lemma present_prod (x : r.Bg N E i) (y : r.Bg N F j) :
    r.present N I (i+j) ((r.base N).prod h x y) =
      r.prod h (r.present N E i x) (r.present N F j y) :=
  (r.base N).samePiece_prod h (S := r.model) (H.toR N P.n) (r.toR_along N) x y

lemma bgClass_prod (w : Whole (A.D P).J) (x : r.Bg N E i) (y : r.Bg N F j) :
    r.bgClass N I w (i+j) ((r.base N).prod h x y) =
      r.cup N h (r.bgClass N E w i x) (r.bgClass N F w j y) := by
  refine Voice.eq (r.voice_bg N I w ..) (Voice.cup
    (r.deck.tags.mu ((A.band N).down r) h)
    (r.voice_bg N E w i x) (r.voice_bg N F w j y)) fun X => ?_
  exact Round.Key.secE_prod (r.base N) h ((A.band N).down r) (r.key N)
    (fun X => map_mul ((A.score N P).sections.app (r.up X))) X x y

lemma swing_prod (x : r.Out E i) (y : r.Out F j) :
    r.swing N I p (i+j) (r.prod h x y) =
      r.cup N h (r.swing N E p i x) (r.swing N F p j y) := by
  obtain ⟨x,rfl⟩ := (r.quotient N E p.presented i).surjective x
  obtain ⟨y,rfl⟩ := (r.quotient N F p.presented j).surjective y
  rw [← present_prod,swing_present,swing_present,swing_present,bgClass_prod]

end Product

/-- Descent, for model cohomology in any cutoff. -/
structure Descent : Prop where
  realizes N : r.Shows N E p
  transport N {Q Δ} [Group Δ] (s : A.Dance Q Δ) (F : Twist Δ)
    (b : r.Step s) {u : F →L[ℂ] E} (h : b.Allow u) (i x) :
    (A.band N).transport h (s.swing N F p i x) =
      r.swing N E p i (Step.out h i x)
  cup N (F I : Twist Γ) {u} (h : Twist.Product E F I u)
    {i j} (x : r.Out E i) (y : r.Out F j) :
    r.swing N I p (i+j) (r.prod h x y) =
      r.cup N h (r.swing N E p i x) (r.swing N F p j y)
  lower {M N} (h : M ≤ N) (i x) :
    r.lower E h (r.swing N E p i x) = r.swing M E p i x
  zero (N v) :
    r.res N E (r.c₁ N E p.toPowers v) = 0 ↔ r.c₁ N E p.toPowers v = 0
  top (N v) :
    r.res N E (r.c₁ N E p.toPowers v) ∈ r.upstairsTop N E 2 ↔
      r.c₁ N E p.toPowers v ∈ r.top N E 2
  invariant (v : r.Div E) (y) : H.KernelE d v.val y → y ∈ r.Out E 2
  kernel N (v : r.Div E) (y : r.Out E 2) :
    H.KernelE d v.val y.val ↔
      r.c₁ N E p.toPowers v = r.swing N E p 2 y

theorem descent [SplitResult] : r.Descent E p where
  realizes N := r.shows N E p
  transport N _ _ _ s _ _ _ h := r.transport_swing s N E p h
  cup N _ _ _ h _ _ := r.swing_prod N p h
  lower h := r.lower_swing E h p
  zero N := r.res_zero_iff N E p
  top N := r.res_c₁_top N E p
  invariant := r.out_of_kernel E p
  kernel N := r.kernel_iff N E p

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Dance
