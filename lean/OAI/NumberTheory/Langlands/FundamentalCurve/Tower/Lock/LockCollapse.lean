module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
public import OAI.NumberTheory.Langlands.Spec
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-!
# Collapses

Simultaneously folding many axes to fewer axes (with shifts).
We ask only incidence + rank, no flatness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
open WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.ProductLaws] (L : T.Lock)
variable {I J K : Type} [Finite I] [Finite J] [Finite K]
variable {S : WireSys B.R.N}

/-- Places unary embeddings. -/
def Places (u : J → L.unary.Emb S) (g : (L.prod J).Spec S) : Prop :=
  ∀ (j : J) {X} (x : L.unary.pred X), g.sp (L.axis j x) = u j x

def Folds (f : J → K) (z : J → T.Z) (g : (L.prod J).Spec (L.prod K)) : Prop :=
  ∀ (j : J) {X} (x : L.unary.pred X),
    g.sp (L.axis j x) = L.axis (f j) (L.shift (z j) x)

theorem spec_ext (g : (L.prod J).Spec S) (e : (L.prod J).Emb S)
    (h : ∀ (j : J) {X} (x : L.unary.pred X), g.sp (L.axis j x) = e (L.axis j x)) :
    g = e.spec := by
  have : ⨆ j : J, (L.axis j).range ≤ g.eqLocus e := by
    refine iSup_le fun j _ _ hx => ?_
    obtain ⟨x,rfl⟩ := hx
    exact h j x
  exact g.ext_of_attain_top e (L.generated J) this

class CanFold : Prop where
  fold {J K : Type} [Finite J] [Finite K] (f : J → K) (z : J → T.Z) : ∃ g, L.Folds f z g

variable [L.CanFold]

theorem exists_fold (f : J → K) (z : J → T.Z) : ∃ g, L.Folds f z g := CanFold.fold f z

theorem exists_places (z : J → T.Z) : ∃ g, L.Places (fun j => L.shift (z j)) g := by
  obtain ⟨h,hh⟩ := L.exists_fold (fun _ => ()) z
  obtain ⟨g,hg⟩ := h.exists_lift (L.axis ()) (fun x => L.axis_surjective () _)
  exact ⟨g, fun j _ x => (L.axis ()).injective ((hg _).trans (hh j x))⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
