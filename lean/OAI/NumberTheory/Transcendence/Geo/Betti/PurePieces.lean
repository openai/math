module

public import OAI.NumberTheory.Transcendence.Geo.An.Arrow
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Betti.PullH
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod
import OAI.NumberTheory.Transcendence.Geo.Point.Sub
import OAI.NumberTheory.Transcendence.Geo.An.SFT

/-! # Restriction to pure-dimensional pieces -/

public section

namespace OAI.NumberTheory.Transcendence.Betti

open CategoryTheory AlgebraicGeometry Function

variable {S : Scheme.{0}} [IsNoetherian S] (X : SFT S) [Smooth X.π]

lemma exists_pure_pieces :
    ∃ (ι : Type) (_ : Finite ι) (Y : ι → SFT S) (f : ∀ i, Y i ⟶ X),
      (∀ i, IsOpenImmersion (f i).hom) ∧
      (∀ i, IsClosedImmersion (f i).hom) ∧
      (∀ i, Smooth (Y i).π) ∧
      (∀ i, ∃ d, ∀ y, (Y i).π.rdim y = d) ∧
      (∀ s (R : Type) [Ring R] n, Bijective (fun x i => pullH R ((f i).an s) n x)) := by
  have h := X.π.isLocallyConstant_rdim
  let I := Set.range X.π.rdim
  have hI : I.Finite := (isCompact_range h.continuous).finite_of_discrete
  let U (i : I) : X.X.Opens := ⟨_, h {i.val}⟩
  let Y (i) := X.openSub (U i)
  let f (i) : Y i ⟶ X := X.openImm (U i)
  have hopen (i) : IsOpenImmersion (f i).hom := by unfold f; infer_instance
  refine ⟨I,hI,Y,f,hopen,?_,?_,?_,?_⟩
  · intro i
    apply IsClosedImmersion.of_isPreimmersion
    change IsClosed (Set.range (U i).ι)
    rw [Scheme.Opens.range_ι]
    exact ⟨h {i.val}ᶜ⟩
  · intro i
    rw [← (f i).over]; infer_instance
  · intro i
    refine ⟨i.val, fun y => ?_⟩
    rw [← (f i).over, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add]
    exact y.property
  intro s R _ n
  have hrange (i : I) (x : X.pt s) :
      x ∈ Set.range ((f i).an s) ↔ X.π.rdim x.val.support = i.val := by
    rw [show ⇑((f i).an s) = (f i).pt by rfl, SFT.Hom.mem_range_analytic_pt]
    change _ ∈ Set.range (U i).ι ↔ _
    rw [Scheme.Opens.range_ι]
    rfl
  refine bijective_pull_H_of_sigma R (fun i => (f i).an s)
    ⟨continuous_sigma_iff.mpr fun i => ((f i).an s).continuous,
     isOpenMap_sigma.mpr fun i => ((f i).isOpenEmbedding_pt s).isOpenMap, ?_, ?_⟩ n
  · rintro ⟨i,x⟩ ⟨j,y⟩ hxy
    obtain rfl : i = j :=
      Subtype.ext (((hrange i _).mp ⟨x,hxy⟩).symm.trans ((hrange j _).mp ⟨y,rfl⟩))
    exact congrArg _ (((f i).isOpenEmbedding_pt s).injective hxy)
  · intro x
    obtain ⟨y,he⟩ := (hrange ⟨X.π.rdim x.val.support,⟨_,rfl⟩⟩ x).mpr rfl
    exact ⟨⟨_,y⟩,he⟩

end OAI.NumberTheory.Transcendence.Betti
