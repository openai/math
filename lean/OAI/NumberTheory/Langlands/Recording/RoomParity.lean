module

public import OAI.NumberTheory.Langlands.Recording.Record
public import OAI.NumberTheory.Langlands.Recording.Code
public import OAI.NumberTheory.Langlands.Recording.Layers.Basis.LayersBasis
public import OAI.NumberTheory.Langlands.SignFlip

/-! # Split layers and cheap parities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

variable {C : Ac.{0}} [Abel C]
variable {I L : Type} [Finite L] [LinearOrder L]

namespace Layers.Basis

variable {X : C} {P : Layers X L} (e : P.Basis)

def sign (h : L → Bool) : Mor X X :=
  e.iso.hom ≫ₐ (bipro.signFlip P.obj h).hom ≫ₐ e.iso.inv

lemma sign_sq (h : L → Bool) : e.sign h ≫ₐ e.sign h = aid X := by
  have : (bipro.signFlip P.obj h).hom ≫ₐ (bipro.signFlip P.obj h).hom = aid _ :=
    (bipro.signFlip P.obj h).hom_inv
  simp [sign]
  rw [← Mor.seq_assoc (bipro.signFlip P.obj h).hom, this, Mor.aid_seq, IsoA.hom_inv]

lemma row_sign (h : L → Bool) (l : L) (x : El X) :
    e.row l (e.sign h x) = if h l then -e.row l x else e.row l x := by
  simp [row, sign]

end Layers.Basis

namespace Room

variable [Tensor C] {A : Room I C}

abbrev Splitting (P : A.PairLayers L) := ∀ i j, (P i j).Basis

def signs {P : A.PairLayers L} (e : Splitting P) (h : I → I → L → Bool) : A.End :=
  fun i j => (e i j).sign (h i j)

lemma signs_sq {P : A.PairLayers L} (e : Splitting P) (h : I → I → L → Bool) (i j : I) :
    signs e h i j ≫ₐ signs e h i j = aid _ :=
  (e i j).sign_sq _

/-- Cheap parities from left tests. -/
def CheapLeft (P : A.PairLayers L) (m : Motion I C) (ε : ℝ) : Prop :=
  ∃ (e : Splitting P) (H : Set (L → Bool)), IsCode H ∧
    ∀ g : I → L → Bool, (∀ i, g i ∈ H) →
      m.cost A (signs e fun i _ => g i) ≤ ε

open Record

variable {S R : Type} [Fintype I]

/-- Cheap parities for the given record labels. -/
def Cheap (P : A.PairLayers L) (p : S → Equiv.Perm I) (r : Label S I L R)
    (m : Motion I C) (ε : ℝ) : Prop :=
  ∃ (e : Splitting P) (H : Set (R → Bool)), IsCode H ∧
    ∀ g ∈ H, ∃ h : I → I → L → Bool,
      (∀ s l, parity (fun i => h i (p s i) (l i)) = g (r s l)) ∧
      m.cost A (signs e h) ≤ ε

lemma CheapLeft.cheap {P : A.PairLayers L} {m : Motion I C} {ε : ℝ}
    (h : CheapLeft P m ε) (p : S → Equiv.Perm I) (u : R ≃ (I → L)) :
    Cheap P p (fun _ => u.symm) m ε := by
  obtain ⟨e,H,hH,h⟩ := h
  refine ⟨e, Code.pull (Code.pi (fun _ : I => H)) u,
    (IsCode.pi (fun _ : I => hH)).pull u.injective, ?_⟩
  rintro _ ⟨_, ⟨g,hg,rfl⟩, rfl⟩
  exact ⟨fun i _ => g i, by simp, h g hg⟩

end Room
end OAI.NumberTheory.Langlands.Recording
