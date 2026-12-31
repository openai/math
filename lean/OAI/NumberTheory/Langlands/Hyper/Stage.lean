module

public import OAI.NumberTheory.Langlands.Hyper.TowerGrade
public import OAI.NumberTheory.Langlands.Hyper.Transverse

/-!
# Opaque coefficient package for probe extensions

To keep defeq affordable in applications we provide a wrapper for the coefficient
dga of a probe family (with a marked slot of degree 1).
`stage_eq` unseals it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] [CharZero k] {C : Type 1} [SmallCategory C]
  {J : GrothendieckTopology C}
  {L : Type} [AddCommGroup L] [Module k L] (T : Trial k C L)
  {Q F : Type} [AddCommGroup Q] [Module k Q] [AddCommGroup F] [Module k F]
  {P : Family k Q F L}
  {A B : Type} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {a : Signed k A} {b : Signed k B} {W : Submodule k L}
  (s : P.Slot 1) (r : Attach a.dga P.gr)

/-- Dga and data. -/
structure Canvas (T : Trial k C L) (a : Signed k A) where
  V : CDGA k C
  sections : Section a.dga V
  internal : InternalAlg V
  upper : internal.Upper
  entry : Cycle (T.A.single 0) V.coeff 1
  base (J : GrothendieckTopology C) : a.Hom (RingH.signed J V)
  mark {J : GrothendieckTopology C} (g : T.Good J) : L →ₗ[k] RingH J V

/-- Also equipped with generators. -/
structure Stage (P : Family k Q F L) (T : Trial k C L) (a : Signed k A)
    extends Canvas T a where
  gen : ∀ X, P.packets T X →ₗ[k] V.obj X

namespace Canvas

variable {T} (z : Canvas T a)

abbrev ambient (J : GrothendieckTopology C) := RingH.signed J z.V

abbrev top (J) (i) := (z.upper.top J i).map RingH.ofH.toLinearMap

abbrev diagonal := z.internal.diagonal

end Canvas

namespace Family.Slot

abbrev prototype : Stage P T a where
  V := (P.ext T r).V
  sections := (P.ext T r).base
  gen _ := Free.gen _ _
  internal := (P.ext T r).tower.internal
  upper := (P.ext T r).tower.upper
  entry := s.entry T r
  base J := (P.ext T r).base.cls J
  mark g := s.mark r g

opaque sealed : { z // z = s.prototype T r } := ⟨_,rfl⟩

def stage := (s.sealed T r).val

lemma stage_eq : s.stage T r = s.prototype T r := (s.sealed T r).prop

variable {T}

lemma stage_base : (s.stage T r).base J = (s.stage T r).sections.cls J := by rw [stage_eq]

variable (g : T.Good J)

lemma stage_mark (l) :
    (s.stage T r).mark g l = RingH.ofH (H.post (s.stage T r).entry (g.boundary l).val) := by
  rw [stage_eq]
  exact s.mark_apply r g l

lemma stage_homog_mark (l) : ((s.stage T r).ambient J).Homog 2 ((s.stage T r).mark g l) := by
  rw [stage_eq]; exact s.homog_mark r g l

lemma stage_mark_eq {l q} (h : ∀ f, P.b q f = s.t f • l)
    (hq : P.gr.Homog 1 q) :
    (s.stage T r).mark g l = -((s.stage T r).base J) (r.d q) := by
  rw [stage_eq]; exact s.mark_eq r g h hq

lemma stage_mark_zero (v : T.Solve W) (w : W) :
    (s.stage T r).mark g w.val = 0 := by
  rw [stage_eq]; exact s.mark_zero r g v w

lemma stage_base_d (v : T.Solve W) (q) (hq : q ∈ P.ker W) :
    (s.stage T r).base J (r.d q) = 0 := by rw [stage_eq]; exact P.base_d r v J q hq

lemma stage_top (w : Whole J) (i) :
    ∀ x, x ∈ (s.stage T r).top J i ↔ ∃ y, a.Homog i y ∧ (s.stage T r).base J y = x := by
  rw [stage_eq]; exact (P.ext T r).top_iff w i

private lemma mem_diagonal {V : CDGA k C} (d : InternalAlg V) (x) :
    x ∈ d.diagonal J ↔ d.Diag x := Iff.rfl

lemma stage_diagonal_mark (l) : (s.stage T r).mark g l ∈ (s.stage T r).diagonal J := by
  rw [stage_eq]
  exact (mem_diagonal _ _).mpr (s.diag_mark r g l)

lemma stage_diagonal_base (w : Whole J) (x) : (s.stage T r).base J x ∈ (s.stage T r).diagonal J := by
  rw [stage_eq]
  exact (mem_diagonal _ _).mpr ((P.ext T r).diag_base w x)

variable [SplitResult]

lemma stage_extend (h : T.Detected J W) (hA : a.From 0) (hQ : P.gr.From 1)
    (f : a.Hom b) (hf : ∀ q ∈ P.ker W, f (r.d q) = 0) :
    ∃ u : ((s.stage T r).ambient J).Hom b, ∀ x, u ((s.stage T r).base J x) = f x := by
  rw [stage_eq]; exact P.extend_eval r h hA hQ f hf

lemma stage_assign {U : Type} [AddCommGroup U] [Module k U] (l : U →ₗ[k] L)
    (f : a.Hom b) (y : U →ₗ[k] B) (hy : ∀ u, b.Homog 2 (y u))
    (h : T.Detected J W) (hQ : P.gr.From 1) (hB : b.From 0)
    (hl : s.Transverse l W) (hf : ∀ q ∈ P.ker W, f (r.d q) = 0) :
    ∃ u : ((s.stage T r).ambient J).Hom b,
      (∀ x, u ((s.stage T r).base J x) = f x) ∧ ∀ v, u ((s.stage T r).mark g (l v)) = y v := by
  rw [stage_eq]; exact s.assign r l f y hy g h hQ hB hl hf

end Family.Slot
end OAI.NumberTheory.Langlands.Hyper
