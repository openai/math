module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar
public import OAI.NumberTheory.Transcendence.MixedTate.AV.AVUVE
public import OAI.NumberTheory.Transcendence.Geo.An.ChowSpec
import OAI.NumberTheory.Transcendence.MixedTate.AV.BalancedU
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# De Rham pairing implies universality

If an extension with the right dimension already carries a de Rham
pairing, this proves it has the universal property.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Module

namespace OAI.NumberTheory.Transcendence.AGp

/-- Existence node used on the way to the polarization and universal extension. -/
class AtiyahTheory : Prop where
  exists_package {k : Type} [Field k] {A : AGp (Sp k)} (h : A.AbVar) (s : (Sp k).pt ℂ) :
    ∃ (E : A.VecExt) (P : A.Riemann s), E.ker.dim = A.dim ∧ Nonempty (DRPair P E)

variable [ExpTheory] {k : Type} [Field k] {A : AGp (Sp k)} {s : (Sp k).pt ℂ}
    {P : A.Riemann s} {E F : A.VecExt}

namespace DRPair

/-- Pull along any map of extensions. -/
def pull (B : DRPair P F) {f : E.total ⟶ F.total} (e : f ≫ F.p = E.p) : DRPair P E where
  form := B.form.compl₁₂ (f.d s) (f.d s)
  alt _ := B.alt _
  defined _ _ := by
    rw [LinearMap.compl₁₂_apply,d_extend,d_extend]
    exact B.defined ..
  period v w := by
    rw [← e,d_comp]
    exact B.period (f.dQ s v) (f.dQ s w)

lemma independent (B : DRPair P E) (h : A.AbVar) {ι : Type*} [Fintype ι]
    (b : Basis ι ℚ (A.latticeQ s)) :
    LinearIndependent ℂ (fun i => (E.liftQ s (b i)).val) := by
  classical
  have hs : Function.Surjective P.ratForm := by
    apply (P.ratForm.injective_iff_surjective_of_finrank_eq_finrank
      (Eq.symm Subspace.dual_finrank_eq)).mp
    exact (injective_iff_map_eq_zero _).mpr fun x hx =>
      (P.ratForm_nondegenerate h).1 x (by simp [hx])
  refine Fintype.linearIndependent_iff.mpr fun c e j => ?_
  obtain ⟨x,hx⟩ := hs (b.coord j)
  have eq := congrArg (B.form (E.liftQ s x)) e
  simpa [map_sum,B.liftQ,hx,Basis.coord_apply,Finsupp.single_apply,apply_ite,mul_ite,tatePeriod_ne_zero] using eq

lemma balanced (B : DRPair P E) (h : A.AbVar) (hd : E.ker.dim = A.dim) :
    E.total.Balanced s := by
  let b := finBasis ℚ (A.latticeQ s)
  have e : finrank ℚ (A.latticeQ s) = finrank ℂ (E.total.Lie s) := by
    rw [finrank_latticeQ,h.finrank_lattice_dim,finrank_lie_eq,E.seq.dim,hd,two_mul]
  rw [balanced_iff_latticeQ,baseChange_iff_finrank_span]
  refine ⟨?_,top_unique ?_⟩
  · rw [← (E.liftQ s).finrank_eq,e]
  · rw [← (B.independent h b).span_eq_top_of_card_eq_finrank' (by simpa)]
    exact Submodule.span_mono (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩)

end DRPair
end OAI.NumberTheory.Transcendence.AGp

namespace OAI.NumberTheory.Transcendence.AGp

theorem PairTheory.assemblyStep [AtiyahTheory] [ExpTheory] : PairTheory where
  exists_pair h s := by
    obtain ⟨F,P,-,⟨B⟩⟩ := AtiyahTheory.exists_package h s
    refine ⟨P, fun E hE => ?_⟩
    obtain ⟨f,e⟩ := (hE F).exists
    exact ⟨B.pull e⟩

theorem RiemannTheory.assemblyStep [AtiyahTheory] [ExpTheory] : RiemannTheory where
  exists_form {S G} h s := by
    let a := G.cart s.hom
    have e := s.pt_hom_id
    obtain ⟨_,P,-⟩ := AtiyahTheory.exists_package (h.baseChange s.hom) (Sp.pt (.id ℂ))
    exact ⟨P.pull _ (a.d e).symm.injective fun v => (a.symm_d_mem_lattice e v).mpr⟩

theorem AVUVETheory.assemblyStep [AtiyahTheory] [ExpTheory] [Analytic.AlgebraizeMap] :
    AVUVETheory where
  exists_balanced h s := by
    obtain ⟨E,_,hd,⟨B⟩⟩ := AtiyahTheory.exists_package h s
    have hb := B.balanced h hd
    exact ⟨E, VecExt.universal_of_balanced_av h hb,hb⟩

end OAI.NumberTheory.Transcendence.AGp
