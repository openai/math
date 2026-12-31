module

public import OAI.NumberTheory.Langlands.LocalWD.P.Model
public import OAI.NumberTheory.Langlands.LocalWD.Comparison.FrameExists
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.MonodromyAPI
import OAI.NumberTheory.Langlands.LocalWD.PhiRing.Unramified
import OAI.NumberTheory.Langlands.LocalWD.P.Crystalline
import OAI.NumberTheory.Langlands.CommonPower
import OAI.NumberTheory.Langlands.PeriodMatrix
import OAI.NumberTheory.Langlands.PeriodConstants

/-!
# Existence of comparison frames at p

For any potentially semistable representation, hence also for de Rham
representations under the p-adic monodromy theorem.

We also derive the link with crystallinity.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LocalWD

open WeilDegree Module

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {m : Type} [Fintype m] [DecidableEq m]

namespace PhiRing.IsBasis

variable {k S L : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [CommRing S] [Algebra k S] [Field L] [Algebra k L]
  {X : FRep k (AbsGal K)}
  {C : PhiRing k K S L} {b : Basis m k X} {Y : Matrix m m S}
  {D : WD k (LocalWeil K)} {c : Basis m k D}

/-- A smooth basis yields a uniform comparison frame: choose the stripping
root at a power of Frobenius central for the specialized representation. -/
private theorem Specializes.hasFrame {h : C.IsBasis b Y} (g : h.Specializes c) :
    C.comparison.HasFrame X D := by
  obtain ⟨n, hn, hcen⟩ := D.openKer.exists_central_power
  let w := frob (LocalWeil K)
  let σ := w ^ n
  have hs : 0 < deg σ := by simpa [σ, w] using hn
  obtain ⟨F, hF, hr, -, hc⟩ := D.exists_frobRoot rfl σ hs
  obtain ⟨B, hb, stripped⟩ := g.strip σ
    (Nat.mul_pos (absResDegree_pos K) (Int.pos_iff_toNat_pos.mp hs))
    (by rw [weight, Nat.cast_mul, Int.toNat_of_nonneg hs.le, mul_comm]) F hF hr
  exact ⟨stripped.frame (fun v => hc _ (by simpa only [σ, map_pow] using hcen w v))⟩

private theorem specializes (h : C.IsBasis b Y) (hf : C.comparison.HasFrame X D) :
    ∃ c : Basis m k D, h.Specializes c := by
  obtain ⟨_, _, g⟩ := h.exists_specializes
  exact g.of_iso (g.hasFrame.iso hf)

end PhiRing.IsBasis

namespace P

variable [PeriodRings] [PeriodRingFacts] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal K)} {D : WD (QpBar p) (LocalWeil K)}
  {j : ClosureHom ℚ_[p] K} (hj : Isometry j.base)
  (b : Basis m (QpBar p) X)

private lemma basis (hX : X.PotStAdmissible j.galMap.toMonoidHom) :
    ∃ Y, (model hj).IsBasis b Y := by
  obtain ⟨H, hH, h⟩ := hX
  let i := j.galMap.toMonoidHom.comp H.subtype
  have hi : IsOpen (Set.range i) :=
    ((gal_open hj).comp hH.isOpenMap_subtype_val).isOpen_range
  have := fixedUnram.finite hi
  obtain ⟨Y, hu, hY⟩ := FRep.Admissible.matrix h (BSt.regular hi) b
  refine ⟨Y, hu, ?_⟩
  filter_upwards [hH.mem_nhds H.one_mem] with g hg
  exact hY ⟨g, hg⟩

public theorem admissible_of_potSt (hX : X.PotStAdmissible j.galMap.toMonoidHom) :
    ∃ D, (model hj).comparison.HasFrame X D := by
  obtain ⟨_, h⟩ := basis hj (finBasis _ _) hX
  obtain ⟨_, _, g⟩ := h.exists_specializes
  exact ⟨_, g.hasFrame⟩

public theorem admissible [PeriodMonodromy] (hX : X.DRAdmissible j.galMap.toMonoidHom) :
    ∃ D, (model hj).comparison.HasFrame X D :=
  admissible_of_potSt hj (hX.potSt (gal_open hj).isOpen_range j.galMap.continuous)

open scoped TensorProduct

variable (Y : Matrix m m (QpBar p ⊗[ℚ_[p]] BCris p))

public lemma detect (hf : (model hj).comparison.HasFrame X D) (hu : IsUnit Y)
    (hy : ∀ g, mat _ b b (X.ρ g) *
      Y.map ((BCris.rep j.galMap.toMonoidHom g).baseChange (QpBar p)) = Y) :
    D.Unramified ∧ ∃ c : Basis m (QpBar p) D, ∀ M : Matrix m m (QpBar p),
      Y.map (((BCris.phi p) ^ absResDegree K).toLinearMap.baseChange (QpBar p)) *
        M.map (algebraMap _ _) = Y →
      LinearMap.toMatrix c c (D.r.ρ (frob _)) = M := by
  have ha g := (act_cris hj b Y g).mpr (hy g)
  have h : (model hj).IsBasis b (Y.map (cris p)) :=
    ⟨(unit_iff Y).mpr hu, Filter.Eventually.of_forall ha⟩
  obtain ⟨c, g⟩ := h.specializes hf
  exact ⟨g.unramified ((d_zero _).mpr ⟨_, rfl⟩) ha, c,
    fun M e => g.matrix ha M (phi_cris_matrix Y _ M e)⟩

public theorem unramified_iff (hf : (model hj).comparison.HasFrame X D) :
    D.Unramified ↔ X.CrisAdmissible j.galMap.toMonoidHom := by
  let b := finBasis (QpBar p) X
  constructor
  · intro hu
    obtain ⟨c⟩ := PhiRing.aligned_basis b hf
    obtain ⟨_, _, g⟩ := PhiRing.specializes_of_frame b c hf
    obtain ⟨B, hB, hd, ha⟩ := g.exists_crystalline hu
    obtain ⟨Y, rfl⟩ := (d_zero _).mp hd
    exact X.admissible_of_matrix _ b ((unit_iff Y).mp hB)
      (fun g => (act_cris hj b Y g).mp (ha g))
  · intro h
    have hi : IsOpen (Set.range j.galMap.toMonoidHom) := (gal_open hj).isOpen_range
    have := fixedUnram.finite hi
    obtain ⟨Y, hu, hy⟩ := FRep.Admissible.matrix h (BCris.regular hi) b
    exact (detect hj b Y hf hu hy).1

end OAI.NumberTheory.Langlands.LocalWD.P
