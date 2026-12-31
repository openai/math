module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Varieties.Travel
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC
public import OAI.NumberTheory.Langlands.CrisChangeAPI
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.ArithmeticGeometry.Langlands.PClosure
import OAI.NumberTheory.Langlands.FRep.FRepOp
import OAI.NumberTheory.Langlands.ClosureHom.LocalLabel
import OAI.NumberTheory.Langlands.ClosureHom.OpenEmbedding

/-!
# The coefficient field and the matrix criterion

A seat for local K in Cp, with closure and group embeddings. Transport
criterion extracted from the local WD API, on matrices of cohomology
on two fibres.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Varieties

open AlgebraicGeometry.Langlands.EtaleTheory Var Module

set_option autoImplicit false

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
  {p : ℕ} [Fact p.Prime]

structure Seat (K : Type) [NontriviallyNormedField K] [LocalFld K] (p : ℕ) [Fact p.Prime] where
  j : ClosureHom ℚ_[p] K
  isometry_base : Isometry j.base
  isOpen : IsOpen (Set.range j.galMap)
  incl : K →+* Cp p
  iso : Isometry incl
  bar : AlgClosure K →+* Cp p
  agree : bar.comp (algebraMap K _) = incl
  equiv (σ : AbsGal K) (x) : bar (σ x) = j.galMap σ • bar x

namespace Seat

open ArithmeticGeometry.Langlands

variable (s : Seat K p)

abbrev G := s.j.galMap.toMonoidHom.range

abbrev gal (σ : AbsGal K) : s.G := ⟨s.j.galMap σ, σ, rfl⟩

lemma fixed (g : s.G) (x) : g.val • s.incl x = s.incl x := by
  obtain ⟨_,σ,rfl⟩ := g
  change s.j.galMap σ • s.incl x = _
  rw [← s.agree, RingHom.comp_apply, ← s.equiv, σ.commutes]

variable (K p)
lemma exists_seat [IsUltrametricDist K] (h : (resChar K).val = p) :
    Nonempty (Seat K p) := by
  let j := pClosure K p h
  have ji := isometry_pClosure K p h
  have jf := finite_pClosure K p h
  let u := algebraMap (QpBar p) (Cp p)
  let b := j.barEquiv jf
  refine ⟨⟨j, ji, (j.isOpenEmbedding_galMap jf).isOpen_range,
    u.comp (j.emb jf),
    (isometry_algebraMap _ _).comp (show Isometry (j.emb jf) from j.isometry_fixedBaseEquiv ji),
    u.comp b.symm, RingHom.ext fun x => ?_, fun σ x => ?_⟩⟩
  · exact congrArg u (b.injective ((b.apply_symm_apply _).trans (j.bar_emb _ x).symm))
  · change u (b.symm (σ x)) = j.galMap σ • algebraMap _ _ (b.symm x)
    rw [Cp.smul_algebraMap]
    refine congrArg u (b.injective ?_)
    rw [b.apply_symm_apply]
    exact (congrArg σ (b.apply_symm_apply _).symm).trans (j.bar_galMap σ _).symm

end Seat

variable [Cohomology] [FiniteDimensionality]

/-- Matrices representing the cohomology (after scalar extension). -/
def Shows (X : Var K) (i : ℕ) {n : ℕ} (c : AbsGal K → Matrix (Fin n) (Fin n) ℚ_[p]) : Prop :=
  ∃ b : Basis (Fin n) (QpBar p) (X.rep p i),
    ∀ σ, LinearMap.toMatrix b b ((X.rep p i).ρ σ) = (c σ).map (algebraMap _ _)

namespace Shows

variable {X Y : Var K} {i n : ℕ} {c d : AbsGal K → Matrix (Fin n) (Fin n) ℚ_[p]}

lemma of_matches {V : Type*} [AddCommGroup V] [Module ℚ_[p] V]
    (b : Basis (Fin n) ℚ_[p] V) (f : AbsGal K → Module.End ℚ_[p] V)
    (e : V ≃ₗ[ℚ_[p]] X.raw p i)
    (h : ∀ σ, Matches e (f σ) ((X.raw p i).ρ σ)) :
    Shows X i (fun σ => LinearMap.toMatrix b b (f σ)) := by
  refine ⟨Algebra.TensorProduct.basis _ (b.map e), fun σ =>
    (LinearMap.toMatrix_baseChange (QpBar p) ((X.raw p i).ρ σ) _ _).trans ?_⟩
  congr 1
  ext
  unfold Matches at h
  simp [LinearMap.toMatrix_apply, ← h]

variable [IsUltrametricDist K] [PeriodRings] [LocalWDData]

omit [Cohomology] [FiniteDimensionality] [PeriodRings] [LocalWDData] in
lemma iso_of {D E : WD (QpBar p) (LocalWeil K)}
    (h : LocalWD.IsomorphicOn D E Set.univ) : D.Iso E := by
  obtain ⟨e,f,g⟩ := h
  exact ⟨⟨FRep.Equiv.mkOf _ _ e (fun w => g w trivial), f⟩⟩

variable [LocalGeometricity] [LocalWDChangeAPI]

lemma away (hc : Shows X i c) (hd : Shows Y i d)
    {U : Matrix (Fin n) (Fin n) ℚ_[p]} (hu : IsUnit U)
    (hg : ∀ σ, d σ * U = U * c σ) :
    (X.rep p i).localWD.Iso (Y.rep p i).localWD := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hd
  refine iso_of ((LocalWDChangeAPI.localWDChange (LocalGeometricity.geo X p i)
    (LocalGeometricity.geo Y p i)).of_matrix Filter.univ_mem a b _
    (hu.map (algebraMap _ _).mapMatrix) ?_)
  intro σ _
  rw [ha,hb]
  exact (map_mul (algebraMap _ (QpBar p)).mapMatrix (d σ) U).symm.trans
    ((congrArg (algebraMap _ _).mapMatrix (hg σ)).trans (map_mul _ _ _))

lemma here (hc : Shows X i c) (hd : Shows Y i d) (s : Seat K p)
    {U : Matrix (Fin n) (Fin n) (BCris p)}
    (hu : IsUnit U) (hφ : U.map (BCris.phi p) = U)
    (hg : ∀ σ, (d σ).map (algebraMap _ _) * U.map (s.j.galMap σ • ·)
      = U * (c σ).map (algebraMap _ _)) :
    (X.rep p i).localWD.Iso (Y.rep p i).localWD := by
  obtain ⟨a,ha⟩ := hc
  obtain ⟨b,hb⟩ := hd
  exact iso_of ((LocalWDChangeAPI.localWDChange (LocalGeometricity.geo X p i)
    (LocalGeometricity.geo Y p i)).of_cris s.j s.isometry_base
      Filter.univ_mem a b _ hu hφ (fun σ _ => ⟨_,_,ha σ,hb σ,hg σ⟩))

end Shows

end OAI.NumberTheory.Langlands.WeightMonodromy.Varieties
