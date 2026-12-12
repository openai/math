module

public import OAI.NumberTheory.Transcendence.Geo.Blowup.RelAmple
public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleRel
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Ideal.Power

/-!
# Projectivity of blowups

In particular the blowup of a quasi-projective scheme
(over an affine base) in an ideal of finite type is projective
over the scheme.
-/

@[expose] public section
noncomputable section

open CategoryTheory Filter

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {I : X.IdealSheafData}
  {M : Y.Line} {e : Y.Raw}


lemma isRelAmple (h : I.IsBlowup p) (hf : I.FG)
    (hm : M.Reg e) (he : ∀ y, (I.comap p).stalk y = Ideal.span {e y}) :
    M⁻¹.IsRelAmple p := by
  intro x
  obtain ⟨U, hu, hx, _⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  exact ⟨U, hx, hu, h.isAmple_restrict hf hm he hu⟩

lemma exists_isAmple (h : I.IsBlowup p) (hf : I.FG)
    {L : X.Line} (ha : L.IsAmple) :
    ∃ N : Y.Line, N.IsAmple := by
  obtain ⟨M,e,hm,he⟩ := h.isCartier.exists_line
  obtain ⟨n,hn⟩ := ((h.isRelAmple hf hm he).eventually_isAmple ha).exists
  exact ⟨_,hn⟩

variable {S : Scheme.{0}} [IsAffine S]

lemma isQuasiProjective_comp (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsQuasiProjective f] :
    IsQuasiProjective (p ≫ f) := by
  obtain ⟨L,hL⟩ := IsQuasiProjective.exists_isAmple f
  have := h.proper hf
  have := IsQuasiProjective.locallyOfFiniteType f
  exact (isQuasiProjective_iff_exists_isAmple _).mpr ⟨inferInstance, h.exists_isAmple hf hL⟩

lemma isProjective (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsQuasiProjective f] :
    IsProjective p :=
  (isProjective_iff p).mpr
    ⟨(IsQuasiProjective.comp_iff p f).mp (h.isQuasiProjective_comp hf f), h.proper hf⟩

lemma isProjective_comp (h : I.IsBlowup p) (hf : I.FG)
    (f : X ⟶ S) [IsProjective f] :
    IsProjective (p ≫ f) :=
  have := IsProjective.isQuasiProjective f
  have := h.isProjective hf f
  IsProjective.comp p f

end AlgebraicGeometry.Scheme.IdealSheafData.IsBlowup

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{0}}

/-- The locus is cut out as the unit locus of a section of an ample line. -/
def AmpleUnit (U : Set X) : Prop :=
  ∃ (L : X.Line) (s : X.Raw), L.IsAmple ∧ L.Reg s ∧ (∀ x, IsUnit (s x) ↔ x ∈ U)

variable {U : Set X}

lemma AmpleUnit.preimage (h : AmpleUnit U) (p : Y ⟶ X) [IsAffineHom p] :
    AmpleUnit (p ⁻¹' U) := by
  obtain ⟨L,s,hL,hs,hu⟩ := h
  exact ⟨_,_,hL.pull_affine p, hs.pull p,
    fun y ↦ (isUnit_map_iff (p.mapOs y) _).trans (hu (p y))⟩

open IdealSheafData

lemma AmpleUnit.blowup (h : AmpleUnit U) {p : Y ⟶ X} {I : X.IdealSheafData}
    (hp : I.IsBlowup p) (hf : I.FG) (avoid : ∀ x ∈ U, I.stalk x = ⊤) :
    AmpleUnit (p ⁻¹' U) := by
  obtain ⟨L,s,hL,hs,hu⟩ := h
  have hu' (y) : IsUnit (p.rawMap s y) ↔ p y ∈ U :=
    (isUnit_map_iff (p.mapOs y) _).trans (hu (p y))
  have := hp.proper hf
  have := hL.compactSpace
  have := QuasiCompact.compactSpace_of_compactSpace p
  obtain ⟨M,e,hm,he⟩ := hp.isCartier.exists_line
  have ha := (hp.isRelAmple hf hm he).eventually_isAmple hL
  have hb := eventually_exists_subtract (hs.pull p) hm
    (fun y ↦ (hp.isCartier.principal y).of_le_span (he y).le)
    (fun y h ↦ by
      rw [← Ideal.span_singleton_eq_top, ← he, stalk_comap, avoid _ ((hu' y).mp h), Ideal.map_top])
  obtain ⟨n,hn,s',hr,_,h'⟩ := (ha.and hb).exists
  exact ⟨_,_,hn,hr,fun y ↦ (h' y).trans (hu' y)⟩

end AlgebraicGeometry.Scheme
