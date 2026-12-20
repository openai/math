module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Tokens

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

variable {K : Type} [Field K]

/-- Push a test along a map of labels. -/
def Watch.push {Ω Ω' : Type} (w : Watch K Ω) (f : Ω → Ω') :
    Watch K Ω' where
  R := w.R
  e := w.e.comp
    { toFun := fun x => x ∘ f
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  pos _ := w.pos _
  root _ := w.root _

namespace Game

variable {I : Type}

/-- Product game on disjoint union of labels. -/
def product (G : I → Game K) : Game K where
  Ω := (i : I) × (G i).Ω
  State := (i : I) → (G i).State
  sees s := {v | ∃ i, ∃ w ∈ (G i).sees (s i), v = w.push (fun t => ⟨i,t⟩)}
  Step s t c := ∀ i, (G i).Step (s i) (t i) c
  narrower h _ := by
    rintro ⟨i,w,g,e⟩
    exact ⟨i,w,(G i).narrower (h i) g,e⟩
  refl _ i := (G i).refl _
  mono h e i := (G i).mono (h i) e
  add h k i := (G i).add (h i) (k i)

namespace product

variable {G : I → Game K}

abbrev inj (G : I → Game K) (i) : (G i).Ω → (product G).Ω := fun t => ⟨i,t⟩

lemma sees {s : (product G).State} {i} {w : Watch K (G i).Ω}
    (h : w ∈ (G i).sees (s i)) :
    w.push (inj G i) ∈ (product G).sees s :=
  ⟨i,w,h,rfl⟩

abbrev glue (x : ∀ i, (G i).Signal) : (product G).Signal :=
  fun t => x t.1 t.2

instance [∀ i, (G i).Live] : (product G).Live where
  compact {g x} hg hx l := by
    intro s
    choose t step h using fun i =>
      Live.compact (G := G i) (s := x ∘ inj G i) hg (fun _ => hx _) l (s i)
    refine ⟨t,step,?_⟩
    intro U sub v hv
    obtain ⟨i,w,hw,rfl⟩ := sub hv
    exact h i _ Set.Subset.rfl w hw
  split {g x} hg hx l a := by
    intro s
    choose t step h using fun i =>
      Live.split (G := G i) (s := x ∘ inj G i) hg (fun _ => hx _) l a (s i)
    choose p q e hp hq sp using fun i => h i _ Set.Subset.rfl

    refine ⟨t,step,fun U sub => ⟨glue p,glue q,?_,fun r => hp r.1 r.2,fun r => hq r.1 r.2,?_⟩⟩
    · funext r; exact congrFun (e r.1) r.2
    · intro v hv
      obtain ⟨i,w,hw,rfl⟩ := sub hv
      exact sp i w hw

end product
end Game

open Encoder Real

namespace Token

/-- Inputs meeting address requirements. -/
structure Request (addr : Address K) {A : ℝ} {Ω : Type} (v : Ω → K)
    (x : Bool → Slot A → Ω → K) : Prop where
  bit : Bit v
  point i u j : x i u j - v j ∈ addr.pool ∧
    (Zoom.focus addr.focus).Bound (allowance A addr.t (i || addr.thin)) (x i u j - v j)

lemma Request.width {addr : Address K} {A : ℝ} {Ω : Type} {v : Ω → K}
    {x : Bool → Slot A → Ω → K} (h : Request addr v x) (i u) :
    Width (.focus addr.focus) (allowance A addr.t (i || addr.thin)) (x i u - v) where
  finite := addr.pool.finite_toSet.subset (by rintro _ ⟨j,rfl⟩; exact (h.point i u j).1)
  integral j := (h.point i u j).2.integral
  norm j := (h.point i u j).2.norm

/-- F works as a vocabulary. -/
def Vocabulary (A : ℝ) (m L : ℕ) (addr : Address K) (F : Finset K) :=
  ∀ (G : Game K), G.Live → ∀ (v : G.Signal) (x : Bool → Slot A → G.Signal),
    Request addr v x → G.Get addr.t (fun U =>
      ∃ y : Bool → G.Signal,
        (∀ i j, y i j - v j ∈ F ∧ (Zoom.focus addr.focus).Bound
          (tokError m A addr.t (i || addr.thin)) (y i j - v j)) ∧
        ∀ w ∈ U, Sound addr.t w v x m (log L) y)

open Game Game.product

variable [CharZero K] {C A : ℝ} {m L : ℕ}

theorem vocabulary (addr : Address K)
    (hf : Fuel (.focus addr.focus) C) (hA : reserve C ≤ A) (ht : A ≤ addr.t)
    (hm : 1 ≤ m) (hle : m ≤ L) (hle' : L ≤ 2*m) :
    ∃ F, Vocabulary A m L addr F := by
  classical
  by_contra bad
  unfold Vocabulary at bad
  push Not at bad
  choose G live v x req fail using bad
  -- Select obstructing start states.
  unfold Get Win at fail
  simp only [not_forall] at fail
  choose s fail using fail
  let V := glue v
  let X i u := glue (G := G) (fun F => x F i u)
  have r : Request addr V X := ⟨fun t => (req t.1).bit t.2,
    fun i u t => (req t.1).point i u t.2⟩
  obtain ⟨t,step,h⟩ :=
    (product G).grow hf hA ht hm hle hle' (fun i => i || addr.thin)
      r.bit r.width s
  obtain ⟨y,hy,sound⟩ := h _ Set.Subset.rfl
  have finite := Set.finite_iUnion (fun i => (hy i).finite)
  let F := finite.toFinset
  refine fail F ⟨t F,step F,?_⟩
  intro U sub
  refine ⟨fun i => y i ∘ inj G F, ?_, ?_⟩
  · intro i j
    exact ⟨finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i,inj G F j,rfl⟩),
      (hy i).bound (inj G F j)⟩
  · intro w hw
    have h' := sound _ (product.sees (s := t) (sub hw))
    exact ⟨h'.cross,h'.base,h'.track⟩

/-- Response table for all token calls. -/
theorem responses (hf : ∀ σ : Arch K, Fuel (.focus σ) C)
    (hA : reserve C ≤ A)
    (hm : 1 ≤ m) (hle : m ≤ L) (hle' : L ≤ 2*m) :
    ∃ R : Responses K, ∀ addr : Address K, A ≤ addr.t → Vocabulary A m L addr (R addr) := by
  classical
  choose! R h using fun (addr : Address K) (ht : A ≤ addr.t) =>
    vocabulary addr (hf _) hA ht hm hle hle'
  exact ⟨R,h⟩

end Token
end OAI.NumberTheory.RankCircuits.Sharp
