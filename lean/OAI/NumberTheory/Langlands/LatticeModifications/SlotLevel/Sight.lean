module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.EAPI

/-!
# Trays as nodes; badge semantics on trays
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel

open Set _root_.CategoryTheory AG Space Wall.Mint

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  {σ : E ≃ E} {u v w : List (Step n E)} {L : SlotLevel v} {H : SlotLevel w}

variable (p k σ L) in
abbrev stem := uBranch.piece p k σ v L.a L.t L.l

variable (p k σ L) in
abbrev page := uBranch p k σ v L.t L.l

abbrev stemPage : L.stem p k σ ⟶ L.page p k σ :=
  pb.fst ..

variable (p k σ L) in
abbrev canvas := palette (L.spine p k σ) Unit

variable {A : CommAlgCat.{0} k} {I : Type}

/-- A relation on bounded stems making picking and readings simultaneously
push-pull. No over assumptions: the page includes the path itself. -/
def Sight (c : L.canvas p k σ A) (d : H.canvas p k σ A)
    (x : I → L.page p k σ A) (y : I → H.page p k σ A) : Prop :=
  ∃ R : L.stem p k σ A → H.stem p k σ A → Prop,
    (∀ z i, stemPage.app z = x i ↔ ∃ z', R z z' ∧ stemPage.app z' = y i) ∧
    (∀ z, palette.Picked c z () ↔ ∃ z', R z z' ∧ palette.Picked d z' ())

omit [Finite E] in
lemma Sight.trans {U : SlotLevel u}
    {c : L.canvas p k σ A} {d : H.canvas p k σ A} {e : U.canvas p k σ A}
    {x : I → L.page p k σ A} {y : I → H.page p k σ A} {z : I → U.page p k σ A}
    (h : Sight c d x y) (h' : Sight d e y z) : Sight c e x z := by
  obtain ⟨r,r₁,r₂⟩ := h
  obtain ⟨s,s₁,s₂⟩ := h'
  refine ⟨fun a c => ∃ b, r a b ∧ s b c,fun a i => ?_,fun a => ?_⟩
  · simp only [r₁ a i,s₁ _ i]
    exact ⟨fun ⟨b,h,c,k,l⟩ => ⟨c,⟨b,h,k⟩,l⟩,fun ⟨c,⟨b,h,k⟩,l⟩ => ⟨b,h,c,k,l⟩⟩
  · simp only [r₂ a,s₂]
    exact ⟨fun ⟨b,h,c,k,l⟩ => ⟨c,⟨b,h,k⟩,l⟩,fun ⟨c,⟨b,h,k⟩,l⟩ => ⟨b,h,c,k,l⟩⟩

variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]

variable (p k σ L) in
abbrev plate : Node k where
  space := L.canvas p k σ
  gd := (L.tray p k σ Unit).gd
  cap := L.cape p k σ Unit
  closed := L.closed_cape ..
  stable := palette.stable_cap _ _

end OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
