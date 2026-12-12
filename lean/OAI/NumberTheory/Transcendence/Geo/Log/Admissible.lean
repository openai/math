module

public import OAI.NumberTheory.Transcendence.Geo.Log.CohSpec
public import OAI.NumberTheory.Transcendence.Geo.Log.Bounded
public import OAI.NumberTheory.Transcendence.Geo.Log.RingForms
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler

/-! # Finiteness of forms of admissible families -/

public section

namespace OAI.NumberTheory.Transcendence.LogFam

open CategoryTheory AlgebraicGeometry

variable {S : LogSch} {A : LogFam S}

lemma Admissible.omega_qc (h : A.Admissible) : A.diff.omega.QC :=
  h.elim LogFam.omega_qc (fun h => h.fp.qc)

lemma Admissible.piece_qc (h : A.Admissible) (i : ℤ) : (A.diff.piece i).QC :=
  h.elim (LogFam.piece_qc · i) (fun h => (h.piece i).fp.qc)

lemma finite_rd {R B : Type} [CommRing R] [CommRing B]
    {f : R →+* B} (ft : f.FiniteType) : Module.Finite B (rd f).Omega := by
  let := f.toAlgebra
  have : Algebra.FiniteType R B := ft
  exact Module.Finite.equiv
    (Diff.ordEquiv (Prelog.trivHom (Prelog.triv B) (algebraMap R B)))

variable [LocallyOfFiniteType A.π.hom]

open Filter Topology in
lemma omega_ftAt_of_strict (p : A.X)
    (strict : ∀ᶠ q in 𝓝 p, (A.π.log.stalk q).IsStrict) : A.diff.omega.FTAt p := by
  obtain ⟨V, hV, hp, _⟩ := ModSh.exists_affine (x := A.π.hom p) Filter.univ_mem
  obtain ⟨U, hU, hp, sub⟩ := ModSh.exists_affine (x := p)
    (inter_mem strict ((A.π.hom ⁻¹ᵁ V).isOpen.mem_nhds hp))
  have e : U ≤ A.π.hom ⁻¹ᵁ V := fun _ hm => (sub hm).2
  have := finite_rd (A.π.hom.finiteType_appLE hV hU e)
  exact (affineModel_appCoord e (fun _ hm => (sub hm).1) hU hV).model.omega.ftAt hp

lemma Admissible.omega_ft (h : A.Admissible) : A.diff.omega.FT :=
  h.elim (fun s p => omega_ftAt_of_strict p (.of_forall s)) ModSh.VB.ft

lemma Admissible.piece_ft (h : A.Admissible) (i : ℤ) : (A.diff.piece i).FT :=
  h.omega_ft.piece i

lemma Admissible.bounded (h : A.Admissible) [CompactSpace A.X] :
    A.diff.cdga.cx.Bounded :=
  DiffSh.bounded h.omega_ft

variable [IsLocallyNoetherian A.X]

lemma Admissible.omega_fp (h : A.Admissible) : A.diff.omega.FP :=
  ModSh.fp_iff_qc_ft.mpr ⟨h.omega_qc, h.omega_ft⟩

lemma Admissible.piece_fp (h : A.Admissible) (i : ℤ) : (A.diff.piece i).FP :=
  ModSh.fp_iff_qc_ft.mpr ⟨h.piece_qc i, h.piece_ft i⟩

end OAI.NumberTheory.Transcendence.LogFam
