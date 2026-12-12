module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Interpretation

/-!
# Tensor subcategories of mixed Hodge structures

Further explicit corroboration of `HInterpretation`: an order isomorphism
on tensor subcategories (predicates on objects), when passing from systems
to mixed Hodge structures, and compatibility with tensor closure.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

namespace MHS

abbrev Pred :=
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n], MHS n → Prop

/-- Closed under tensor constructions and subquotients. -/
structure Pred.TensorClosed (p : Pred) : Prop where
  unit : p unit
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : MHS a⦄ ⦃B : MHS b⦄ : p A → p B → p (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : MHS a⦄ ⦃B : MHS b⦄ : p A → p B → p (A.tens B)
  dual ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : MHS a⦄ : p A → p A.dual
  subquotient ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : MHS a⦄ ⦃B : MHS b⦄ : p B → A.Subquotient B → p A

/-- Closure of a class of mixed Hodge structures under tensor
constructions and subquotients. -/
def Pred.Generate (p : Pred) : Pred := sInf {q | TensorClosed q ∧ p ≤ q}

end MHS

namespace RSys.Pred

def mhsImage (p : Pred qbar HT) : MHS.Pred :=
  fun _ _ _ M => ∃ X, p X ∧ X.HasMHS id M

def mhsPull (p : Pred qbar HT) (a : MHS.Pred) : Pred qbar HT :=
  fun _ _ _ X => p X ∧ ∃ M, X.HasMHS id M ∧ a M

variable {p q d : Pred qbar HT} {a : MHS.Pred}

lemma mhsImage_mono : Monotone mhsImage := by
  rintro _ _ le _ _ _ _ ⟨X, hX, hm⟩
  exact ⟨X, apply_le le hX, hm⟩

lemma mhsPull_le : p.mhsPull a ≤ p :=
  fun _ _ _ _ hX => hX.1

lemma image_pull (hle : a ≤ p.mhsImage) : (p.mhsPull a).mhsImage = a := by
  apply le_antisymm
  · rintro _ _ _ _ ⟨_, ⟨_, _, hn, ha⟩, hm⟩
    exact hn.unique hm ▸ ha
  · intro _ _ _ M hm
    obtain ⟨X, hX, h⟩ := hle _ _ _ _ hm
    exact ⟨X, ⟨hX, M, h, hm⟩, h⟩

lemma TensorClosed.mhsPull (hp : p.TensorClosed) (ha : a.TensorClosed) :
    (p.mhsPull a).TensorClosed where
  unit := ⟨hp.unit, _, unit_hasMHS _ _, ha.unit⟩
  sum _ _ _ _ _ _ _ _ := by
    rintro ⟨hX, _, hm, hm'⟩ ⟨hY, _, hn, hn'⟩
    exact ⟨hp.sum hX hY, _, hm.sum hn, ha.sum hm' hn'⟩
  tens _ _ _ _ _ _ _ _ := by
    rintro ⟨hX, _, hm, hm'⟩ ⟨hY, _, hn, hn'⟩
    exact ⟨hp.tens hX hY, _, hm.tens hn, ha.tens hm' hn'⟩
  dual _ _ _ _ := by
    rintro ⟨hX, _, hm, hm'⟩
    exact ⟨hp.dual hX, _, hm.dual, ha.dual hm'⟩
  subquotient _ _ _ _ _ _ _ _ := by
    rintro ⟨hX, _, hm, hm'⟩ hs
    refine ⟨hp.subquotient hX hs, ?_⟩
    obtain ⟨l, _, f, g, hf, hi, hg, he⟩ := hs
    obtain ⟨_, hu⟩ := hm.isMHS.of_mono hf hi
    obtain ⟨_, hn⟩ := hu.isMHS.of_epi hg he
    exact ⟨_, hn, ha.subquotient hm'
      ⟨l, _, f, g, hf.toMHS hu hm, hi, hg.toMHS hu hn, he⟩⟩

namespace HCategory

variable (hp : p.HCategory)
include hp

lemma image_closed : p.mhsImage.TensorClosed where
  unit := ⟨_, hp.unit, unit_hasMHS _ _⟩
  sum _ _ _ _ _ _ _ _ := by
    rintro ⟨_, hX, hm⟩ ⟨_, hY, hn⟩
    exact ⟨_, hp.sum hX hY, hm.sum hn⟩
  tens _ _ _ _ _ _ _ _ := by
    rintro ⟨_, hX, hm⟩ ⟨_, hY, hn⟩
    exact ⟨_, hp.tens hX hY, hm.tens hn⟩
  dual _ _ _ _ := by
    rintro ⟨_, hX, hm⟩
    exact ⟨_, hp.dual hX, hm.dual⟩
  subquotient _ _ _ _ _ _ _ _ := by
    rintro ⟨_, hX, hm⟩ ⟨_, _, _, _, hf, hi, hg, he⟩
    obtain ⟨_, hz, hu, _⟩ := hp.interpretation.lift_mono hX hm hf hi
    obtain ⟨_, hy, hn, _⟩ := hp.interpretation.lift_epi hz hu hg he
    exact ⟨_, hy, hn⟩

lemma image_le (hq : q ≤ p) : q.mhsImage ≤ a ↔ q ≤ p.mhsPull a := by
  constructor
  · intro le _ _ _ X hx
    have hX := apply_le hq hx
    obtain ⟨M,hm⟩ := (hp.comparison hX).mhs
    exact ⟨hX, M, hm, le _ _ _ _ ⟨X, hx, hm⟩⟩
  · rintro le _ _ _ _ ⟨_, hx, hm⟩
    obtain ⟨_, _, hn, ha⟩ := apply_le le hx
    exact hn.unique hm ▸ ha

lemma pull_image (hq : q.TensorClosed) (hle : q ≤ p) : p.mhsPull q.mhsImage = q := by
  refine le_antisymm ?_ ((hp.image_le hle).mp le_rfl)
  rintro _ _ _ X ⟨hX, M, hm, Y, hy, hn⟩
  have hf := (hp.interpretation.hom hX hm (apply_le hle hy) hn 1).mpr
    (MHS.sys_isHom.mp M.sys.isHom_id)
  exact hq.mono hy hf mbij_one.1

/-- The order isomorphism between subcategories in system and MHS
presentations. -/
def mhsIso (hp : p.HCategory) :
    {q : Pred qbar HT // q.TensorClosed ∧ q ≤ p} ≃o
      {a : MHS.Pred // a.TensorClosed ∧ a ≤ p.mhsImage} where
  toFun q := ⟨_, (hp.of_le q.prop.1 q.prop.2).image_closed, mhsImage_mono q.prop.2⟩
  invFun a := ⟨_, hp.toTensorClosed.mhsPull a.prop.1, mhsPull_le⟩
  left_inv q := Subtype.ext (hp.pull_image q.prop.1 q.prop.2)
  right_inv a := Subtype.ext (image_pull a.prop.2)
  map_rel_iff' {q d} := by
    change q.val.mhsImage ≤ d.val.mhsImage ↔ q.val ≤ d.val
    rw [hp.image_le q.prop.2, hp.pull_image d.prop.1 d.prop.2]

/-- Compatibility with tensor closure. -/
lemma image_generate (hq : q ≤ p) :
    q.Generate.mhsImage = q.mhsImage.Generate := by
  have le := generate_le hq hp.toTensorClosed
  refine le_antisymm (le_sInf ?_) (sInf_le ⟨(hp.of_le q.tensorClosed_generate le).image_closed,
    mhsImage_mono q.le_generate⟩)
  rintro a ⟨ha, h⟩
  exact (hp.image_le le).mpr (generate_le ((hp.image_le hq).mp h)
    (hp.toTensorClosed.mhsPull ha))

end HCategory
end RSys.Pred
end OAI.NumberTheory.Transcendence.Groups
