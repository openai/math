module

public import OAI.NumberTheory.Langlands.Score.Score

/-!
# Transfer of score identities from bounded lattice data, part 1

Given a partial rank-controlled lattice correspondence (possibly from an
entire family), sandwich score cuts so as to transfer compound identities,
including laws of score expressions. See `Bridge.BridgeScore`.

No uniform mesh approximation needed: high strict cuts pass by lower closure,
closed cuts by upper.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- A lattice of family/target pairs on which rank bounds and order transfer. -/
structure Bridge {I : Type*} (L : I → Type*) (M : Type*)
    [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
    [CompleteLattice M] [Ranked M] where
  Has : (∀ i, L i) → M → Prop
  bot : Has ⊥ ⊥
  top : Has ⊤ ⊤
  sup {a b x y} : Has a x → Has b y → Has (a ⊔ b) (x ⊔ y)
  inf {a b x y} : Has a x → Has b y → Has (a ⊓ b) (x ⊓ y)
  le {a b x y} : Has a x → Has b y → a ≤ b → x ≤ y
  rk_le {a x t} : Has a x → (∀ i, rk (a i) ≤ t) → rk x ≤ t
  rk_ge {a x t} : Has a x → (∀ i, t ≤ rk (a i)) → t ≤ rk x

namespace Bridge
open RankMetric Filter

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [CompleteLattice M] [Ranked M]

attribute [local instance] Ranked.metricSpace

variable (T : Bridge L M)

/-- Approximate x by images coming from below a. -/
def Low (a : ∀ i, L i) (x : M) :=
  x ∈ closure {y | ∃ b ≤ a, T.Has b y}

/-- Approximate x by images coming from above a. -/
def High (a : ∀ i, L i) (x : M) :=
  x ∈ closure {y | ∃ b ≥ a, T.Has b y}

variable {T} {a b : ∀ i, L i} {x y : M}

lemma Has.low (h : T.Has a x) : T.Low a x :=
  subset_closure ⟨a,le_rfl,h⟩

lemma Has.high (h : T.Has a x) : T.High a x :=
  subset_closure ⟨a,le_rfl,h⟩

lemma Low.weaken (h : T.Low a x) (e : a ≤ b) : T.Low b x := by
  refine closure_mono ?_ h
  exact fun _ ⟨_,l,h'⟩ => ⟨_,l.trans e,h'⟩

lemma High.weaken (h : T.High a x) (e : b ≤ a) : T.High b x := by
  refine closure_mono ?_ h
  exact fun _ ⟨_,l,h'⟩ => ⟨_,e.trans l,h'⟩

lemma Low.le (h : T.Low a x) (k : T.High b y) (e : a ≤ b) : x ≤ y := by
  refine closure_minimal ?_ (isClosed_le continuous_id continuous_const) h
  rintro x ⟨_,l,h⟩
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_id) k
  exact fun _ ⟨_,g,k⟩ => T.le h k (l.trans (e.trans g))

lemma Low.rk_le {t} (h : T.Low a x) (e : ∀ i, rk (a i) ≤ t) : rk x ≤ t := by
  refine closure_minimal ?_ (isClosed_le continuous_rk continuous_const) h
  exact fun _ ⟨_,l,h⟩ => T.rk_le h fun i => (rk_mono (l i)).trans (e i)

lemma High.rk_ge {t} (h : T.High a x) (e : ∀ i, t ≤ rk (a i)) : t ≤ rk x := by
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_rk) h
  exact fun _ ⟨_,l,h⟩ => T.rk_ge h fun i => (e i).trans (rk_mono (l i))

lemma Low.sup (h : T.Low a x) (k : T.Low b y) : T.Low (a ⊔ b) (x ⊔ y) :=
  map_mem_closure₂ continuous_sup h k fun _ ⟨_,u,h⟩ _ ⟨_,v,k⟩ =>
    ⟨_,sup_le_sup u v,T.sup h k⟩

lemma Low.inf (h : T.Low a x) (k : T.Low b y) : T.Low (a ⊓ b) (x ⊓ y) :=
  map_mem_closure₂ continuous_inf h k fun _ ⟨_,u,h⟩ _ ⟨_,v,k⟩ =>
    ⟨_,inf_le_inf u v,T.inf h k⟩

lemma High.sup (h : T.High a x) (k : T.High b y) : T.High (a ⊔ b) (x ⊔ y) :=
  map_mem_closure₂ continuous_sup h k fun _ ⟨_,u,h⟩ _ ⟨_,v,k⟩ =>
    ⟨_,sup_le_sup u v,T.sup h k⟩

lemma High.inf (h : T.High a x) (k : T.High b y) : T.High (a ⊓ b) (x ⊓ y) :=
  map_mem_closure₂ continuous_inf h k fun _ ⟨_,u,h⟩ _ ⟨_,v,k⟩ =>
    ⟨_,inf_le_inf u v,T.inf h k⟩

variable [CutOK M] {J : Type*} {x : J → M}

lemma low_iSup (h : ∀ j, T.Low a (x j)) : T.Low a (⨆ j, x j) := by
  classical
  have e : (⨆ j, x j) = ⨆ s : Finset J, s.sup x :=
    le_antisymm (iSup_le fun j => le_iSup_of_le {j} (by simp))
      (iSup_le fun _ => Finset.sup_le fun j _ => le_iSup x j)
  rw [e]
  refine isClosed_closure.mem_of_tendsto (tendsto_atTop_iSup (fun _ _ => Finset.sup_mono))
    (.of_forall fun s => ?_)
  change T.Low a (s.sup x)
  induction s using Finset.induction with
  | empty => exact T.bot.low.weaken bot_le
  | @insert j s _ ih => simpa using (h j).sup ih

lemma high_iInf (h : ∀ j, T.High a (x j)) : T.High a (⨅ j, x j) := by
  classical
  have e : (⨅ j, x j) = ⨅ s : Finset J, s.inf x :=
    le_antisymm (le_iInf fun _ => Finset.le_inf fun j _ => iInf_le x j)
      (le_iInf fun j => iInf_le_of_le {j} (by simp))
  rw [e]
  refine isClosed_closure.mem_of_tendsto (tendsto_atTop_iInf (fun _ _ => Finset.inf_mono))
    (.of_forall fun s => ?_)
  change T.High a (s.inf x)
  induction s using Finset.induction with
  | empty => exact T.top.high.weaken le_top
  | @insert j s _ ih => simpa using (h j).inf ih

end Bridge

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
