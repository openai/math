module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ReelTrim
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimOrient
public import OAI.NumberTheory.Langlands.AG.ChowPoint

/-!
# Input: assembly from auxiliary coefficient vectors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  {S : Shape R} {i : R.I} {a : ℕ}

variable (S i a)

/-- Auxiliary monomials. -/
abbrev Ray := ∀ u : (S.profile i).Aux, Fin ((S.profile i).dim u + 1)

/-- Coefficient vector. Each entry is a Scroll (WT.Input). -/
abbrev Bundle := Ray S i → S.Scroll i a

/-- The full compact marked piece (of radius a). -/
abbrev Packet : Space R.k :=
  bounded R.p R.k R.σ (S.profile i).word a ×ₛ S.auxiliary

variable {S i a}

def Ray.exp (e : Ray S i) : (S.profile i).Aux → ℕ := fun u => (e u : ℕ)

def Bundle.Order (x : Bundle S i a) (j : ℤ) : Prop :=
  ∀ e, (x e).HasDegree (j - wordDim (S.profile i).word - ∑ u, e.exp u)

/-- Insert a term. -/
def term (e : Ray S i) : S.Scroll i a →ₗ[ℚ] Op (Packet S i a).toPt :=
  (Op.thenAsₗ rfl).flip ((Op.capOut (S.trimPower i e.exp) _ S.auxOrient).base (prod.isPullback _ _).flip)

open Classical in
def assemble : Bundle S i a →ₗ[ℚ] Op (Packet S i a).toPt :=
  ∑ e, (term e).comp (LinearMap.proj e)

variable [Good (pt R.k)]

/-- Full cycle on the packet. -/
def cycle : Bundle S i a →ₗ[ℚ] CH (Packet S i a) :=
  (Op.onClass (ptClass R.k) _).comp assemble

variable (R)

/-- Auxiliary expansion law (and size control for the pieces). -/
structure Packs : Prop where
  proper (S : Shape R) (i : R.I) (a) : BProper (Packet S i a).toPt
  perfect_projection (S : Shape R) (j : S.Aux) :
    BEquiv (perfection.proj R.p (ProjSpace (pt R.k) (S.auxIndex j)))
  bijective (S : Shape R) (i : R.I) (a) [Subsingleton R.I] :
    Function.Bijective (cycle (S := S) (i := i) (a := a))
  order {S : Shape R} {i : R.I} {a} [Subsingleton R.I] (x : Bundle S i a) (j : ℤ) :
    x.Order j ↔ cycle x ∈ grade _ (S.dim - j)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
