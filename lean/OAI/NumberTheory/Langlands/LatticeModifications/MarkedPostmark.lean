module

public import OAI.NumberTheory.Langlands.AG.MorphismsDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.J.Congruence
public import OAI.NumberTheory.Langlands.AG.SpaceOpen

/-! # Empty marked chains -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) {E : Type} (σ : E ≃ E) (a : ℕ)

abbrev pegs := bounded p k σ ([] : List (Step n E)) a

def Postmark := pegs p k n σ a (baseAlg k)

namespace Postmark

def std : Postmark p k n σ a :=
  ⟨(marked.std ..).app (), Within.refl a _⟩

variable {p k n σ a} (z : Postmark p k n σ a) {b : ℕ}

def peg : pt k ⟶ pegs p k n σ a :=
  (ptIso k).hom ≫ ofPoint z

set_option backward.isDefEq.respectTransparency.types false in
lemma peg_ext (z') (h : z.peg = peg z') : z = z' := by
  have := congrArg (fun g => Hom.app g (A := baseAlg k) ()) h
  simpa [peg] using! this

abbrev mark := z.peg ≫ bounded.ι ..

lemma mark_std : mark (std p k n σ a) = marked.std .. :=
  hom_ext fun A _ => ((marked.std ..).naturality (fromBase A) ()).symm

def expand (h : a ≤ b) : Postmark p k n σ b := (bounded.expand _ _ _ _ h).app z

@[reassoc] lemma peg_expand (h : a ≤ b) :
    z.peg ≫ bounded.expand _ _ _ _ h = (z.expand h).peg :=
  hom_ext fun A _ => (bounded.expand ..).naturality (fromBase A) z


variable [Finite E] {j : J p k n σ}

def translate (h : j.Allows a b) : Postmark p k n σ b :=
  (bounded.translate _ h).app z

@[reassoc] lemma peg_translate (h : j.Allows a b) :
    z.peg ≫ bounded.translate _ h = (z.translate h).peg :=
  hom_ext fun A _ => (bounded.translate ..).naturality (fromBase A) z

def Seal (j : J p k n σ) : Prop :=
  z.mark = marked.std .. ≫ marked.translate j _

end Postmark

variable (E) in
class PostmarkAPI [Finite E] : Prop where
  finite (σ : E ≃ E) (a : ℕ) : Finite (Postmark p k n σ a)
  open_peg {σ : E ≃ E} {a : ℕ} (z : Postmark p k n σ a) : OpenImm z.peg
  closed_peg {σ : E ≃ E} {a : ℕ} (z : Postmark p k n σ a) : ClosedImm z.peg
  cover (σ : E ≃ E) (a : ℕ) (x : (pegs p k n σ a).Pt) :
    ∃ z, x ∈ Set.range (ptMap (Postmark.peg z))
  exists_seal {σ : E ≃ E} {a : ℕ} (z : Postmark p k n σ a) : ∃ j, z.Seal j
  seal_std {σ : E ≃ E} {a : ℕ} (j : J p k n σ) :
    (Postmark.std p k n σ a).Seal j ↔ j ∈ J.unit ..

variable {p k n σ a} [ChowBM k] [Biv (Space k)] (z : Postmark p k n σ a)

def Postmark.atom : Op (pegs p k n σ a).toPt :=
  (Op.unit _).post z.peg rfl

def Postmark.weight [Orientation k] [Good (pt k)] :
    Op (pegs p k n σ a).toPt →ₗ[ℚ] ℚ :=
  ptDeg k ∘ₗ Op.onClass (ptClass k) (𝟙 _) ∘ₗ (Op.thenAsₗ rfl).flip (flatOp z.peg)

end OAI.NumberTheory.Langlands.LatticeModifications
