module

public import OAI.NumberTheory.Langlands.Tensor.Push
public import OAI.NumberTheory.Langlands.Tensor.Test.Relabel

/-!
# Hiding sites

Covector contractions at the sites on the right of a disjoint sum.
Works with sparse presentations: weight entries, then sum over hidden
indices (push array along a row map that sees the remaining sites).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y K α β γ : Type}

namespace Format

/-- The new row sees exactly the original key at each remaining site. -/
@[expose] public def Sees (A : Format (X ⊕ Y) α) (B : Format X β) (f : α → β) : Prop :=
  ∀ x a a', B.eqAt x (f a) (f a') ↔ A.eqAt (.inl x) a a'

public theorem exists_sees [Finite α] (A : Format (X ⊕ Y) α) :
    ∃ (β : Type) (_ : Finite β) (B : Format X β) (f : α → β), A.Sees B f := by
  let s := {x : X | Sum.inl x ∈ A.support}
  have sf : s.Finite := A.support.finite_toSet.preimage Sum.inl_injective.injOn
  let : Finite s := sf
  refine ⟨∀ x : s, A.Key (.inl x),inferInstance,.legs Subtype.val,
    fun a x => A.key (.inl x) a, ?_⟩
  intro x a b
  simp only [legs_eqAt,key_eq]
  refine ⟨fun h => ?_, by rintro h i rfl; exact h⟩
  by_cases hx : x ∈ s
  · exact h ⟨x,hx⟩ rfl
  · exact A.on_support hx _ _

end Format

variable [Field K]

public theorem pushArray_finsum [DecidableEq β] [Finite α]
    (f : α → β) (t : α → K) (b) :
    pushArray f t b = ∑ᶠ a, if f a = b then t a else 0 := by
  rw [←onVec_pushM]
  simp [onVec]

public theorem pushArray_of_notMem {f : α → β} (t : α → K) {b} (hb : b ∉ Set.range f) :
    pushArray f t b = 0 := by
  let : IsEmpty {a // f a = b} := ⟨fun a => hb ⟨a,a.property⟩⟩
  let := Fintype.ofFinite {a // f a = b}
  unfold pushArray
  rw [finsum_eq_sum_of_fintype]
  simp

namespace Test

variable [Finite α] [Finite β] [Finite γ]

public theorem mk_pushArray_eq {B : Format X β} {C : Format X γ} {f : α → β} {g : α → γ}
    (h : ∀ x a b, B.eqAt x (f a) (f b) ↔ C.eqAt x (g a) (g b)) (t : α → K) :
    mk B (pushArray f t) = mk C (pushArray g t) := by
  classical
  have iff (a b) : f a = f b ↔ g a = g b := by
    constructor
    · intro e; exact C.sep (fun x => (h x a b).mp (by simp [e]))
    · intro e; exact B.sep (fun x => (h x a b).mpr (by simp [e]))
  refine mk_eq_iff.mpr ⟨(fun b c => ∃ a, f a = b ∧ g a = c),?_⟩
  constructor
  · intro b hb
    obtain ⟨a,rfl⟩ := not_not.mp (fun hn => hb (pushArray_of_notMem t hn))
    exact ⟨_,a,rfl,rfl⟩
  · intro c hc
    obtain ⟨a,rfl⟩ := not_not.mp (fun hn => hc (pushArray_of_notMem t hn))
    exact ⟨_,a,rfl,rfl⟩
  · rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩ x
    exact h x a b
  · rintro _ _ ⟨a,rfl,rfl⟩
    simp only [pushArray_finsum,iff]

variable [Fintype Y]

private def visible (A : Format (X ⊕ Y) α) (t : α → K) : Set (Test X K) :=
  {u | ∃ (w : Y → α → K), (∀ y a b, A.eqAt (.inr y) a b → w y a = w y b) ∧
    ∀ {δ : Type} [Finite δ] (B : Format X δ) (f : α → δ), A.Sees B f →
      mk B (pushArray f (fun a => t a * ∏ y, w y a)) = u}

private theorem visible_iff {A : Format (X ⊕ Y) α} {t : α → K} {u : Test X K}
    {B : Format X β} {f : α → β} (h : A.Sees B f) :
    u ∈ visible A t ↔
    ∃ (w : Y → α → K), (∀ y a b, A.eqAt (.inr y) a b → w y a = w y b) ∧
      mk B (pushArray f (fun a => t a * ∏ y, w y a)) = u := by
  constructor <;> rintro ⟨w,l,r⟩
  · exact ⟨w,l,r _ _ h⟩
  refine ⟨w,l,fun C g k => ?_⟩
  rw [←r]
  exact mk_pushArray_eq (fun x a b => (k x a b).trans (h x a b).symm) _

private theorem visible_pad {A : Format (X ⊕ Y) α} {B : Format (X ⊕ Y) β}
    {t : α → K} {u : β → K} {i} (h : Pads A t B u i) :
    visible A t = visible B u := by
  classical
  obtain ⟨γ,_,C,f,b⟩ := B.exists_sees
  have a : A.Sees C (f ∘ i) := fun x j k => (b x _ _).trans (h.fmt _ j k)
  have eq (w : Y → α → K) (v : Y → β → K) (e : ∀ y j, v y (i j) = w y j) :
      pushArray (f ∘ i) (fun j => t j * ∏ y, w y j) =
      pushArray f (fun k => u k * ∏ y, v y k) := by
    funext c
    rw [pushArray_finsum, pushArray_finsum]
    refine finsum_inj i h.injective (fun j => ?_) (fun k hk => ?_)
    · simp [h.coeff, e]
    · simp [h.zero k hk]
  ext z
  rw [visible_iff a,visible_iff b]
  constructor
  · rintro ⟨w,l,r⟩
    let v (y) (k) := Function.extend (B.key (.inr y) ∘ i) (w y) 0 (B.key (.inr y) k)
    refine ⟨v,fun y j k hj => ?_, ?_⟩
    · dsimp [v]
      rw [(B.key_eq ..).mpr hj]
    rw [←r,eq w v]
    intro y j
    unfold v Function.extend
    have r : ∃ k, (B.key (.inr y) ∘ i) k = B.key (.inr y) (i j) := ⟨j,rfl⟩
    rw [dite_eq_left r]
    exact l y _ _ ((h.fmt ..).mp ((B.key_eq ..).mp r.choose_spec))
  · rintro ⟨v,l,r⟩
    exact ⟨fun y => v y ∘ i, fun y j k hj => l y _ _ ((h.fmt ..).mpr hj),
      by rw [eq (fun y => v y ∘ i) v (fun _ _ => rfl),r]⟩

/-- Hide the right sites by local covector contractions. -/
public def hide : Test (X ⊕ Y) K → Set (Test X K) :=
  lift (fun A t => visible A t) (fun _ => visible_pad)

public theorem mem_hide_mk {A : Format (X ⊕ Y) α} {t : α → K} {u : Test X K}
    {B : Format X β} {f : α → β} (h : A.Sees B f) :
    u ∈ hide (mk A t) ↔
    ∃ (w : Y → α → K), (∀ y a b, A.eqAt (.inr y) a b → w y a = w y b) ∧
      mk B (pushArray f (fun a => t a * ∏ y, w y a)) = u := by
  rw [hide,lift_mk,visible_iff h]

public theorem hide_nonempty (z : Test (X ⊕ Y) K) : (hide z).Nonempty := by
  induction z using Test.ind with
  | _ A t =>
    obtain ⟨_,_,_,_,h⟩ := A.exists_sees
    exact ⟨_, (mem_hide_mk h).mpr ⟨fun _ _ => 1,by simp,rfl⟩⟩

public theorem mem_hide_mk_prod (A : Format X α)
    {B : Format (X ⊕ Y) β} {C : Format X γ} {f : β → γ}
    (h : B.Sees C f) (t : α × β → K) (u : Test X K) :
    u ∈ hide (mk ((A.map Sum.inl).prod B) t) ↔
    ∃ (w : Y → β → K), (∀ y a b, B.eqAt (.inr y) a b → w y a = w y b) ∧
      mk (A.prod C) (fun i => pushArray f (fun b => t (i.1,b) * ∏ y, w y b) i.2) = u := by
  have hs : ((A.map Sum.inl).prod B).Sees (A.prod C) (Prod.map id f) := by
    intro x i j
    simp [h x]
  rw [mem_hide_mk hs]
  have eq (v : Y → α × β → K) (w : Y → β → K) (e : ∀ y a b, v y (a,b) = w y b) :
      pushArray (Prod.map id f) (fun i => t i * ∏ y, v y i) =
        fun i => pushArray f (fun b => t (i.1,b) * ∏ y, w y b) i.2 := by
    funext ⟨a,c⟩
    refine Eq.symm <| finsum_eq_of_bijective
      (fun b => ⟨(a,b.val),Prod.ext rfl b.property⟩) ?_ (fun b => by simp [e])
    constructor
    · rintro ⟨_,_⟩ ⟨_,_⟩ he; cases he; rfl
    · rintro ⟨⟨_,b⟩,he⟩
      cases he
      exact ⟨⟨b,rfl⟩,rfl⟩
  constructor
  · rintro ⟨v,l,r⟩
    cases isEmpty_or_nonempty α
    · exact ⟨fun _ _ => 0,by simp,by rw [←r,eq v (fun _ _ => 0) (by simp)]⟩
    · let a := Classical.ofNonempty (α := α)
      exact ⟨fun y b => v y (a,b),
        fun y _ _ e => l _ _ _ ⟨by simp,e⟩,
        by rw [←r,eq v (fun y b => v y (a,b)) (fun _ _ _ => l _ _ _ (by simp))]⟩
  · rintro ⟨w,l,r⟩
    exact ⟨fun y i => w y i.2, fun _ _ _ k => l _ _ _ k.2,
      by rw [eq _ w (fun _ _ _ => rfl), r]⟩

public theorem hide_mul (x : Test X K) (y : Test (X ⊕ Y) K) :
    hide (relabel Sum.inl x * y) = (x * ·) '' hide y := by
  induction x using Test.ind with | _ A t =>
  induction y using Test.ind with | _ B s =>
  obtain ⟨γ,_,C,f,h⟩ := B.exists_sees
  ext u
  rw [relabel_mk,mk_mul,mem_hide_mk_prod A h]
  have eq (p : _ → K) :
      mk A t * mk C (pushArray f (fun b => s b * p b)) =
      mk (A.prod C) (fun i => pushArray f (fun b => t i.1 * s b * p b) i.2) := by
    rw [mk_mul]
    congr 1
    funext i
    simp only [outer,pushArray,mul_assoc]
    rw [mul_finsum]
  constructor
  · rintro ⟨w,l,rfl⟩
    exact ⟨_,(mem_hide_mk h).mpr ⟨w,l,rfl⟩,eq (fun b => ∏ y, w y b)⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨w,l,rfl⟩ := (mem_hide_mk h).mp hz
    exact ⟨w,l,(eq (fun b => ∏ y, w y b)).symm⟩

public theorem hide_zero : hide (0 : Test (X ⊕ Y) K) = {0} := by
  have e := hide_mul 0 (0 : Test (X ⊕ Y) K)
  simp only [map_zero,zero_mul] at e
  refine e.trans ?_
  ext
  simp [hide_nonempty]

end Test
end OAI.NumberTheory.Langlands.Tensor
