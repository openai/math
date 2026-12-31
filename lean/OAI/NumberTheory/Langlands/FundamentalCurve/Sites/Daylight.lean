module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Frames
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Intertwiner
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Inflation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FlowLabel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Unique
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoeffView

/-!
# Coefficient equivalence for recovered quotients

We specialize bundle classification to discrete deck quotients, including the
criterion selecting the continuous full subcategory, compatible with tagged maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D E : Display k} {G H : Type} [Group G] [Group H]
variable {ι j : Type} [Fintype ι] [Fintype j] [DecidableEq ι] [DecidableEq j]


/-- Dedekind-complex vector bundle with chosen frames. -/
abbrev PlainBundle (D : Display k) :=
  SheetBundle (TransLaw.trivial D (Shuffle Unit))


namespace FrameRep
variable [TopologicalSpace G] (L : TransLaw D G) (ρ : FrameRep G ι) (σ : FrameRep G j)

def plain : PlainBundle D ι := ρ.single.bundle L

def hom {m} (h : ρ.Intertwines σ m) : (ρ.plain L).Hom (σ.plain L) :=
  ((ρ.single_intertwines σ m).mpr h).hom L

end FrameRep


namespace Universal
variable [TopologicalSpace G] {L : TransLaw D G}

/-- Every bundle admits associated frames (even defining via ordinary frame
torsor, without ordering of a singleton). -/
theorem plain_object (u : Universal L) (P : Torsor D (FrameGL ι)) :
    ∃ ρ : FrameRep G ι, Nonempty (P.Frame (L.push ρ)) := by
  have := metriz_frame (ι := ι)
  exact u.versal P

theorem plain_essSurj [IsSite D] (u : Universal L) (B : PlainBundle D ι) :
    ∃ ρ : FrameRep G ι, Nonempty ((ρ.plain L).Gauge B) := by
  obtain ⟨V,h⟩ := u.bundle_essSurj (σ := (1 : Sheeting G Unit)) B
  obtain ⟨ρ,rfl⟩ := FrameRep.single_surjective V
  exact ⟨ρ,h⟩

theorem plain_read (u : Universal L) (ρ : FrameRep G ι) (σ : FrameRep G j)
    (a : (ρ.plain L).Hom (σ.plain L)) :
    ∃! m, ∃ h : ρ.Intertwines σ m, ρ.hom L σ h = a := by
  obtain ⟨v,⟨hv,ev⟩,uniq⟩ := u.bundle_read (V := ρ.single) (W := σ.single) a
  refine ⟨v (),⟨(ρ.single_intertwines σ _).mp hv,ev⟩,?_⟩
  rintro m ⟨hm,em⟩
  exact congrFun (uniq _ ⟨(ρ.single_intertwines σ m).mpr hm, em⟩) ()

end Universal


def Disc.forget [TopologicalSpace G] : Disc G →ₜ* G where
  toMonoidHom := Disc.of.symm.toMonoidHom
  continuous_toFun := continuous_of_discreteTopology

namespace FrameRep
variable (ρ : FrameRep (Disc G) ι)

/-- Continuous subcategory. -/
def Bright [TopologicalSpace G] : Prop := Continuous fun g : G => ρ (Disc.of g)

def via (ψ : H →* G) : FrameRep (Disc H) ι where
  toMonoidHom := ρ.toMonoidHom.comp (Disc.of.toMonoidHom.comp
    (ψ.comp Disc.of.symm.toMonoidHom))
  continuous_toFun := continuous_of_discreteTopology

variable [TopologicalSpace G]

theorem bright_iff : ρ.Bright ↔
    ∃ τ : FrameRep G ι, ρ = τ.comp Disc.forget := by
  constructor
  · exact fun h => ⟨⟨ρ.toMonoidHom.comp Disc.of.toMonoidHom,h⟩, rfl⟩
  · rintro ⟨τ,rfl⟩; exact τ.continuous

theorem bright_retract (σ : FrameRep (Disc G) j) (c : σ.Bright)
    {m} (h : ρ.Intertwines σ m) {n : Matrix ι j ℂ} (e : n * m = 1) :
    ρ.Bright := by
  obtain ⟨τ,rfl⟩ := σ.bright_iff.mp c
  exact ρ.bright_iff.mpr (descends_retract (fun x => ⟨Disc.of x,rfl⟩) ρ τ h e)

theorem bright_transport [TopologicalSpace H] (e : H ≃ₜ* G) :
    (ρ.via e.toMulEquiv.toMonoidHom).Bright ↔ ρ.Bright :=
  (e.toHomeomorph.isQuotientMap.continuous_iff (g := fun x => ρ (Disc.of x))).symm

end FrameRep

namespace Deck
variable (S : Deck D G)


def covering : TransLaw S.quot (Disc G) :=
  letI : TopologicalSpace G := ⊥
  S.canonical

theorem covering_universal [IsSite D] (u : SimpleSite D) :
    Universal S.covering := S.universal u

theorem pulled_universal [IsSite D] [IsSite E] (u : SimpleSite D)
    (F : DisplayMap E S.quot) [IsDense F] :
    Universal (S.covering.pull F) :=
  (S.covering_universal u).view F.view

variable (ρ : FrameRep (Disc G) ι)

/-- Transport matrix in the association recipes. -/
theorem plain_mat {X Y : S.quot.Test} (f : X ⟶ Y) (x) :
    (ρ.plain S.covering).mat f x () = ρ (Disc.of (S.tag f)⁻¹) := rfl

theorem plain_pull (F : DisplayMap E S.quot) :
    (ρ.plain S.covering).pull F = ρ.plain (S.covering.pull F) := rfl

/-- Association compares strictly along equivariant maps (also on morphisms:
always the same constant matrices). -/
theorem plain_transport {T : Deck E H} (F : DisplayMap T.quot S.quot) (φ : H →* G)
    (tag : ∀ {X Y : T.quot.Test} (f : X ⟶ Y), S.tag (F.map f) = φ (T.tag f)) :
    (ρ.plain S.covering).pull F = (ρ.via φ).plain T.covering := by
  apply SheetBundle.ext
  intro X Y f x s
  change ρ (Disc.of (S.tag (F.map f))⁻¹) = ρ (Disc.of (φ (T.tag f)⁻¹))
  rw [tag, map_inv φ]

end Deck

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
