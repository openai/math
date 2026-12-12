module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Weights
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Sub
public import OAI.NumberTheory.Transcendence.Groups.RSys.Restrict

/-!
# Mixed systems

Closure properties: subquotients, increasing exact extensions, restriction.
Most importantly `Weights.exists_pure_subquotient`: for any weight there is
a maximal pure subquotient that is well-behaved under arbitrary restrictions.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix
open Function (Exact Injective Surjective)

variable {K L : IntermediateField ℚ ℂ} {I J : Type*} {h : HT → I} {w v : ℤ}
variable {n m l : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable [DecidableEq l] [Fintype l]
variable {X : RSys K I n} {Y : RSys K I m} {Z : RSys K I l}
variable {f : Matrix m n ℂ} {g : Matrix l m ℂ}


variable {p : ℤ → Pred K I}

lemma GoodWeights.exhausts (hx : X.GoodWeights h) : X.Exhausts h :=
  hx.mhs.exhausts

lemma GoodWeights.weights (hx : X.GoodWeights h) : X.Weights h :=
  ⟨hx.exhausts, hx.isSub_W⟩

lemma Weights.goodWeights (hx : X.Weights h) (hm : X.IsMHS h) : X.GoodWeights h :=
  ⟨hm, hx.isSub_W⟩

lemma PureWeight.goodWeights (hx : X.PureWeight h w) (hm : X.IsMHS h) : X.GoodWeights h :=
  (hx.weights hm.exhausts).goodWeights hm

lemma PureWeight.mixed (hx : X.PureWeight h w) (hm : X.IsMHS h)
    (hp : ∀ (a : FI) [Nonempty a] (Y : RSys K I a), Y.Subquotient X → p w Y) :
    X.Mixed h p where
  toGoodWeights := hx.goodWeights hm
  prop hs hw := by
    rw [hw.unique (hx.subquotient hs)]
    exact hp (.of _) _ hs

namespace GoodWeights

lemma subquotient (hy : Y.GoodWeights h) (hs : X.Subquotient Y) :
    X.GoodWeights h :=
  (hy.weights.subquotient hs).goodWeights (hy.mhs.subquotient hs)

lemma of_mono (hy : Y.GoodWeights h) (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.GoodWeights h :=
  hy.subquotient (.of_mono hf hi)

lemma of_epi (hx : X.GoodWeights h) (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.GoodWeights h :=
  hx.subquotient (.of_epi hf hs)


lemma of_exact (hx : X.GoodWeights h) (hz : Z.GoodWeights h)
    (hy : Y.IsMHS h) (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (he : Exact f.mulVec g.mulVec)
    (hxw : X.W h w = ⊤) (hzw : Z.W h w = ⊥) :
    Y.GoodWeights h :=
  (hx.weights.of_exact hz.weights hy.exhausts hf hg he hxw hzw).goodWeights hy

end GoodWeights

lemma Subquotient.nonempty [Nonempty n] (hs : X.Subquotient Y) : Nonempty m :=
  Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hs.card_le)

namespace Mixed

lemma mono (hx : X.Mixed h p) {p' : ℤ → Pred K I}
    (hp : ∀ w (a : FI) [Nonempty a] (Y : RSys K I a), p w Y → p' w Y) :
    X.Mixed h p' where
  toGoodWeights := hx.toGoodWeights
  prop hs hw := hp _ (.of _) _ (hx.prop hs hw)

lemma of_isEmpty [IsEmpty n] (hm : X.IsMHS h) : X.Mixed h p :=
  (pureWeight_of_isEmpty (w := 0)).mixed hm fun _ _ _ hs => isEmptyElim hs.nonempty.some

lemma prop_self [Nonempty n] (hx : X.Mixed h p) (hw : X.PureWeight h w) : p w X :=
  hx.prop (.refl X) hw

lemma subquotient (hy : Y.Mixed h p) (hs : X.Subquotient Y) : X.Mixed h p where
  toGoodWeights := hy.toGoodWeights.subquotient hs
  prop hs' := hy.prop (hs'.trans hs)

lemma of_mono (hy : Y.Mixed h p) (hf : X.IsHom Y f) (hi : Injective f.mulVec) :
    X.Mixed h p :=
  hy.subquotient (.of_mono hf hi)


lemma of_epi (hx : X.Mixed h p) (hf : X.IsHom Y f) (hs : Surjective f.mulVec) :
    Y.Mixed h p :=
  hx.subquotient (.of_epi hf hs)

lemma of_exact (hx : X.Mixed h p) (hz : Z.Mixed h p)
    (hy : Y.IsMHS h) (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (he : Exact f.mulVec g.mulVec)
    (hxw : X.W h w = ⊤) (hzw : Z.W h w = ⊥) :
    Y.Mixed h p where
  toGoodWeights := hx.toGoodWeights.of_exact hz.toGoodWeights hy hf hg he hxw hzw
  prop {v} {_} _ _ _ {A} hs hw := by
    have hr := range_eq_W_of_exact hf hg he hxw hzw
    rcases le_or_gt v w with hv|hv
    · exact hx.prop (hs.of_W_le_range hy.exhausts hf hr.ge
        (top_unique ((hw.W_top (hy.subquotient hs).exhausts).ge.trans (A.mono_W h hv)))) hw
    · exact hz.prop (hs.of_ker_le_W hy.exhausts hg
        ((mat_exact_iff.mp he).trans hr).le (hw.W_eq_bot hv)) hw

end Mixed

variable {r : J → I} {h' : HT → J}

lemma restrict_W (X : RSys K I n) (L) (r : J → I) (h' : HT → J) :
    (X.restrict L r).W h' = X.W (r ∘ h') := rfl

lemma restrict_pureWeight :
    (X.restrict L r).PureWeight h' w ↔ X.PureWeight (r ∘ h') w := .rfl


lemma Exhausts.restrict (hx : X.Exhausts h) (hh : r ∘ h' = h) :
    (X.restrict L r).Exhausts h' := by subst h; exact hx

lemma HasMHS.restrict {M : MHS n} (hx : X.HasMHS h M) (hk : K ≤ L) (hh : r ∘ h' = h) :
    (X.restrict L r).HasMHS h' M where
  act := by subst h; exact hx.act
  defined k := (hx.defined k).weaken hk

lemma IsMHS.restrict (hx : X.IsMHS h) (hk : K ≤ L) (hh : r ∘ h' = h) :
    (X.restrict L r).IsMHS h' :=
  hx.imp fun _ h => h.restrict hk hh

lemma Weights.restrict (hx : X.Weights h) (hk : K ≤ L) (hh : r ∘ h' = h) :
    (X.restrict L r).Weights h' where
  exhausts := hx.exhausts.restrict hh
  isSub_W w := by
    rw [restrict_W, hh]
    exact (hx.isSub_W w).restrict hk r

lemma GoodWeights.restrict (hx : X.GoodWeights h) (hk : K ≤ L) (hh : r ∘ h' = h) :
    (X.restrict L r).GoodWeights h' :=
  (hx.weights.restrict hk hh).goodWeights (hx.mhs.restrict hk hh)


/-- Universal pure subquotient at weight w, maximal even upon arbitrary restriction. -/
lemma Weights.exists_pure_subquotient (hx : X.Weights h) (w : ℤ) :
    ∃ (a : FI) (A : RSys K I a),
      A.Subquotient X ∧ A.PureWeight h w ∧
      ∀ {L : IntermediateField ℚ ℂ} {J : Type*} {r : J → I} {h' : HT → J}
      {b : Type} [DecidableEq b] [Fintype b] {B : RSys L J b},
      K ≤ L → r ∘ h' = h →
      B.Subquotient (X.restrict L r) → B.PureWeight h' w →
      B.Subquotient (A.restrict L r) := by
  obtain ⟨_, _, _, hi, hi', hr, hy, hyw⟩ := hx.exists_sub w
  obtain ⟨a, A, _, hq, hq', hk, _, ha⟩ := hy.exists_pure_quot hyw
  refine ⟨a, A, .of_mono_epi hi hi' hq hq', ha, ?_⟩
  rintro L J r h' b _ _ B hL rfl hs hw
  have he : (X.restrict L r).Exhausts h' := hx.exhausts
  exact (hs.of_W_le_range he (hi.restrict hL r) hr.ge
    (hw.W_top (he.subquotient hs))).of_ker_le_W
    (hy.exhausts.restrict rfl) (hq.restrict hL r) hk.le (hw.W_eq_bot (sub_lt_self w one_pos))


lemma Subquotient.exists_pure (hx : X.Weights h) (hk : K ≤ L) (hh : r ∘ h' = h)
    {B : RSys L J m} (hs : B.Subquotient (X.restrict L r)) (hw : B.PureWeight h' w) :
    ∃ (a : FI) (A : RSys K I a), A.Subquotient X ∧ A.PureWeight h w ∧
      B.Subquotient (A.restrict L r) := by
  obtain ⟨a, A, ha, haw, h⟩ := hx.exists_pure_subquotient w
  exact ⟨a, A, ha, haw, h hk hh hs hw⟩

lemma Mixed.restrict (hx : X.Mixed h p) (hk : K ≤ L) (hh : r ∘ h' = h)
    {p' : ℤ → Pred L J}
    (hp : ∀ w (a b : FI) [Nonempty a] [Nonempty b] (A : RSys K I a) (B : RSys L J b),
      p w A → B.Subquotient (A.restrict L r) → p' w B) :
    (X.restrict L r).Mixed h' p' where
  toGoodWeights := hx.toGoodWeights.restrict hk hh
  prop hs hw := by
    obtain ⟨a, A, ha, haw, h⟩ := hs.exists_pure hx.weights hk hh hw
    have := h.nonempty
    exact hp _ a (.of _) A _ (hx.prop ha haw) h

end OAI.NumberTheory.Transcendence.Groups.RSys
