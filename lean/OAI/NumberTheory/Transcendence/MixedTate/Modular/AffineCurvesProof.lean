module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.AffineCurves
public import OAI.NumberTheory.Transcendence.Geo.Affine.WeakLefschetz
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveGeometry
import OAI.NumberTheory.Transcendence.Geo.Smooth.Rdim
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore

/-! # Shrinking smooth curves: proof -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MixedTate

open CategoryTheory AlgebraicGeometry Betti

variable [QConnectivity] [QDimension] {U X : SchFT qbar}

open Set in
/-- Variant of IsCompactCurve.exists_boundary without projectivity. -/
lemma IsCurve.exists_boundary (h : IsCurve X) (j : U ⟶ X)
    [IsOpenImmersion j.hom] [Nonempty U.X] :
    ∃ (I : Type) (_ : Finite I) (d : I → (SFT.base (Sp qbar) ⟶ X)), SFT.TruePair (SFT.markMap d) j := by
  let F := (range j.hom)ᶜ
  obtain ⟨hf,hc⟩ := h.finite_closed j.hom.isOpenEmbedding.isOpen_range.isClosed_compl
    (compl_ne_univ.mpr (range_nonempty _))
  let d (i : F) := (SFT.sectionClosed X).symm ⟨i, hc i.prop⟩
  have val (i : F) (x : Sp qbar) : (d i).hom x = i := by
    obtain rfl := Subsingleton.elim x (IsLocalRing.closedPoint qbar)
    rw [← SFT.sectionClosed_val]
    simp only [d, Equiv.apply_symm_apply]
  have inj : Function.Injective d := by
    intro i k he
    exact Subtype.ext (by rw [← val i (Classical.ofNonempty), he, val])

  have : Finite F := hf
  refine ⟨F, inferInstance, d, SFT.closed_mark inj,
    inferInstance, compl_injective ?_⟩
  rw [compl_compl, SFT.range_markMap]
  change F = _
  apply Subset.antisymm
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩, Classical.ofNonempty, val ⟨x,hx⟩ _⟩
  · rw [iUnion_subset_iff]
    rintro i _ ⟨x,rfl⟩
    rw [val]
    exact i.prop

lemma AffineCurves.assemblyStep [Purity] [AnRegular] (a : WeakLefschetz.Affine) :
    AffineCurves where
  vanish h _ _ hi := by
    have := h.smooth
    exact a _ _ _ fun x => by rw [h.dim x]; exact hi
  inj h _ j _ := by
    obtain ⟨I, _, d, hd⟩ := h.exists_boundary j
    have p : SFT.ThomPair (SFT.markMap d) j 1 :=
      ⟨hd, h.smooth, inferInstance, fun _ => by rw [h.dim, Scheme.Hom.rdim_of_etale]⟩
    have := p.subsingleton qfiber ℚ (n := 1) (by decide)
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y, rfl⟩ := (exact_πH_pullH _ _ _ _).mp hx
    rw [show y = 0 from Subsingleton.elim .., map_zero]

end OAI.NumberTheory.Transcendence.MixedTate
