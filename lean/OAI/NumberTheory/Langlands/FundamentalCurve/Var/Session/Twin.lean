module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Session.Panel

/-!
# Opposite placements

Two distinct non-permanent anchors per position. Each realizes the
variation column for that position on **all** other anchors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}

namespace Session
variable {g : Gallery D}

structure Twin (s : Session g ι) where
  chair (i : ι) (p : Bool) : s.stage.A.pos
  pos (i p) : s.b.pos (chair i p) = i
  distinct (i) : Function.Injective (chair i)
  fresh (i p) : s.b.p (chair i p) = false
  cross (i p j) : j ≠ chair i p → s.b.X j (chair i p) = s.b.aim j i

namespace Twin
variable {s : Session g ι} {t : Session g κ}

abbrev pair (T : s.Twin) (U : t.Twin) : (s.pair t).Twin where
  chair
    | .inl i, p => .inl (T.chair i p)
    | .inr i, p => .inr (U.chair i p)
  pos
    | .inl i, p => congrArg Sum.inl (T.pos i p)
    | .inr i, p => congrArg Sum.inr (U.pos i p)
  distinct
    | .inl i => Sum.inl_injective.comp (T.distinct i)
    | .inr i => Sum.inr_injective.comp (U.distinct i)
  fresh
    | .inl i, p => T.fresh i p
    | .inr i, p => U.fresh i p
  cross i p j := by
    change _ → (s.b.pair t.b).X _ _ = _
    rw [Book.X_pair, M.attach_zero_block]
    erw [Book.aim_pair]
    cases i <;> cases j
    · exact fun h => T.cross _ _ _ (fun e => h (congrArg Sum.inl e))
    · exact fun _ => rfl
    · exact fun _ => rfl
    · exact fun h => U.cross _ _ _ (fun e => h (congrArg Sum.inr e))

abbrev empty [IsEmpty ι] (s : Session g ι) : s.Twin :=
  ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩

variable (T : s.Twin) (p : ι → Bool)

def pick : ι ↪ s.stage.A.pos :=
  ⟨fun i => T.chair i (p i), fun _ _ e =>
   (T.pos _ _).symm.trans ((congrArg s.b.pos e).trans (T.pos _ _))⟩

/-- Placement in the session scene. -/
def play : ι ↪ s.scene.A.pos := (T.pick p).trans s.run.a

lemma play_pair (U : t.Twin) (q : ι ⊕ κ → Bool) :
    (T.pair U).play q =
    (T.play (q ∘ Sum.inl)).sumMap (U.play (q ∘ Sum.inr)) :=
  Function.Embedding.ext fun i => by cases i <;> rfl

def clear : Set (g.Site ι) :=
  {x | x ∈ s.b.support ∧ ∀ i, x ≠ s.b.site (T.pick p i)}

def openAir : Set (g.Site ι) := {x | ∀ p, x ∈ T.clear p}

lemma sees {b : Book g ι m} (h : b.support ⊆ T.clear p) : s.Sees b :=
  fun _ hx => (h hx).1

lemma open_subset : T.openAir ⊆ T.clear p := fun _ hx => hx p

lemma clears {q} (h : ∀ i, p i ≠ q i) (i) :
    s.b.site (T.pick p i) ∈ T.clear q := by
  refine ⟨⟨_, rfl⟩, fun j e => ?_⟩
  have h' := s.b.site.injective e
  have : i = j := (T.pos _ _).symm.trans ((congrArg s.b.pos h').trans (T.pos _ _))
  subst j
  exact h i (T.distinct i h')

lemma open_pair_inl (U : t.Twin) {i x} (h : (i,x) ∈ T.openAir) :
    (Sum.inl i, x) ∈ (T.pair U).openAir := by
  intro q
  obtain ⟨ha,hb⟩ := h (q ∘ Sum.inl)
  refine ⟨(s.b.support_pair_inl t.b i x).mpr ha, ?_⟩
  rintro (j|j) e
  · exact hb j (Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2)
  · cases (Prod.mk.inj e).1

lemma open_pair_inr (U : t.Twin) {i x} (h : (i,x) ∈ U.openAir) :
    (Sum.inr i, x) ∈ (T.pair U).openAir := by
  intro q
  obtain ⟨ha,hb⟩ := h (q ∘ Sum.inr)
  refine ⟨(s.b.support_pair_inr t.b i x).mpr ha, ?_⟩
  rintro (j|j) e
  · cases (Prod.mk.inj e).1
  · exact hb j (Prod.ext (Sum.inr.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2)

end Twin
end Session
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
