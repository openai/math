module

public import OAI.NumberTheory.Transcendence.Geo.Betti.CellCoprod
public import OAI.NumberTheory.Transcendence.Geo.Along.An
public import OAI.NumberTheory.Transcendence.Lefschetz.HB

/-! Betti fibers decompose over a discrete intermediate fiber. -/

@[expose] public section
noncomputable section

open CategoryTheory Function AlgebraicGeometry Topology

variable {S T : Scheme.{0}} (u : S ⟶ T) [IsSFT u] (t : T.pt ℂ)
    [DiscreteTopology (u.fiberPt t)]

namespace AlgebraicGeometry.SFT

theorem isHomeomorph_anToPost_sigma (X : SFT S) :
    IsHomeomorph (fun x : Σ s : u.fiberPt t, X.pt s.val =>
      ((anToPost u x.1.property).app X x.2 : (X.post u).pt t)) := by
  let p : (X.post u).pt t → u.fiberPt t :=
    fun y => ⟨X.π.pt y.val, by rw [← Scheme.pt.pt_comp]; exact y.property⟩
  have cp : Continuous p :=
    (X.π.continuous_pt.comp continuous_subtype_val).subtype_mk _
  let f (s : u.fiberPt t) (x : X.pt s.val) : (X.post u).pt t :=
    (anToPost u s.property).app X x
  have pf s x : p (f s x) = s := Subtype.ext x.property
  have cf s : Continuous (f s) := ((anToPost u s.property).app X).hom.continuous
  have ef s : IsEmbedding (f s) :=
    .of_comp (cf s) continuous_subtype_val IsEmbedding.subtypeVal
  change IsHomeomorph (fun x : Σ s : u.fiberPt t, X.pt s.val => f x.1 x.2)
  refine ⟨continuous_sigma_iff.mpr cf, isOpenMap_sigma.mpr fun s => ?_, ?_, ?_⟩
  · have r : Set.range (f s) = p ⁻¹' {s} := by
      ext y
      exact ⟨by rintro ⟨x,rfl⟩; exact pf s x, fun (h : p y = s) => by
        rw [← h]
        exact ⟨⟨y.val,rfl⟩,rfl⟩⟩
    exact IsOpenEmbedding.isOpenMap ⟨ef s, r.symm ▸ (isOpen_discrete _).preimage cp⟩
  · rintro ⟨s,x⟩ ⟨s',x'⟩ h
    obtain rfl : s = s' := (pf s x).symm.trans ((congrArg p h).trans (pf s' x'))
    exact congrArg _ ((ef s).injective h)
  · exact fun y => ⟨⟨p y, y.val, rfl⟩, rfl⟩

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

theorem bijective_anToPost
    (X : Cell (SFT S)) (R : Type) [CommRing R] (i : ℤ) :
    Bijective (fun x (s : u.fiberPt t) =>
      X.natS R i (SFT.anToPost u s.property) x) :=
  X.bijective_natS_of_sigma R _ (fun _ => SFT.isHomeomorph_anToPost_sigma u t _) i

end OAI.NumberTheory.Transcendence.Cell
