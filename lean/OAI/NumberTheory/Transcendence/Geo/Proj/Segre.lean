module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-!
# Segre embedding

Prove it is mono from homogeneous coordinates. For finite index types
we conclude it is a closed immersion by properness.
-/

public section
noncomputable section

open CategoryTheory Limits OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.PSpace

/-- The Segre embedding. -/
def segre (ι κ : Type) : PSpace ι ⨯ PSpace κ ⟶ PSpace (ι × κ) :=
  ((generates_pull_X prod.fst).mul (generates_pull_X prod.snd)).hom

variable {ι κ : Type} {T : Scheme.{0}}

local notation "p" => (prod.fst : PSpace ι ⨯ PSpace κ ⟶ _)
local notation "q" => (prod.snd : PSpace ι ⨯ PSpace κ ⟶ _)

variable (ι κ)

theorem hasCoords_segre :
    HasCoords (segre ι κ)
      (fun ij => (p).rawMap (X ij.1) * (q).rawMap (X ij.2)) :=
  LineBundle.Generates.hasCoords _

theorem lineMap_segre :
    ((segre ι κ).lineMap (O1 (ι × κ))).Isomorphic
      ((p).lineMap (O1 ι) * (q).lineMap (O1 κ)) :=
  LineBundle.Generates.hom_lineMap _

variable {ι κ}

@[simp] theorem segre_preimage_chart (ij : ι × κ) :
    segre ι κ ⁻¹ᵁ chart ij = (p ⁻¹ᵁ chart ij.1) ⊓ (q ⁻¹ᵁ chart ij.2) := by
  rw [(hasCoords_segre ι κ).preimage_chart, Scheme.unitOpen_mul,
    (hasCoords_pull_X p).preimage_chart, (hasCoords_pull_X q).preimage_chart]

theorem hasCoords_comp_segre (f : T ⟶ PSpace ι ⨯ PSpace κ) :
    HasCoords (f ≫ segre ι κ)
      (fun ij => (f ≫ p).rawMap (X ij.1) * (f ≫ q).rawMap (X ij.2)) := by
  simpa only [map_mul, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
    using (hasCoords_segre ι κ).comp f

theorem HasCoords.segre {f : T ⟶ PSpace ι} {g : T ⟶ PSpace κ}
    {s t} (hf : HasCoords f s) (hg : HasCoords g t) :
    HasCoords (prod.lift f g ≫ segre ι κ) (fun ij => s ij.1 * t ij.2) := by
  have := hasCoords_comp_segre (prod.lift f g)
  simp only [prod.lift_fst, prod.lift_snd] at this
  exact this.scale_of (hf.unit * hg.unit) (fun ij => by
    rw [Units.val_mul, mul_mul_mul_comm, hf.unit_mul, hg.unit_mul])

private lemma factor_eq {f g : T ⟶ PSpace ι} {b b' : κ → T.Raw}
    {L : T.Line} (hb : L.Generates b) (c : T.Raw)
    (e : ∀ i j, c * (g.rawMap (X i) * b' j) = f.rawMap (X i) * b j) :
    f = g := by
  apply ((hasCoords_pull_X f).eq_iff_cross (hasCoords_pull_X g)).mpr
  intro i i'
  apply hb.cancel
  intro j
  rw [mul_right_comm _ _ (b j), ← e, mul_right_comm (f.rawMap _) _ (b j), ← e]
  ac_rfl

theorem segre_mono (ι κ : Type) : Mono (segre ι κ) := by
  constructor
  intro T f g e
  obtain ⟨u, hu⟩ := ((hasCoords_comp_segre g).eq_iff (hasCoords_comp_segre f)).mp e.symm
  exact prod.hom_ext
    (factor_eq (b' := fun j => (g ≫ prod.snd).rawMap (X j))
      (generates_pull_X (f ≫ prod.snd)) u.val (fun i j => hu (i,j)))
    (factor_eq (b' := fun i => (g ≫ prod.fst).rawMap (X i))
      (generates_pull_X (f ≫ prod.fst)) u.val (fun j i => by
        rw [mul_comm ((g ≫ prod.snd).rawMap _), mul_comm ((f ≫ prod.snd).rawMap _)]
        exact hu (i,j)))

instance [Finite ι] [Finite κ] : IsClosedImmersion (segre ι κ) := by
  rw [IsClosedImmersion.iff_isProper_and_mono]
  refine ⟨?_, segre_mono ι κ⟩
  rw [← IsProper.comp_iff (g := terminal.from _),
    Subsingleton.elim (segre ι κ ≫ _) (p ≫ terminal.from _)]
  infer_instance

end AlgebraicGeometry.PSpace
