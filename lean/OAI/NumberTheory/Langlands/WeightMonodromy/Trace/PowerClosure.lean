module

public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.PoweredAPI
import OAI.NumberTheory.Langlands.Trace
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.RootsBase

/-!
# Powered trace theorem

Bridge from the powered rows statement via the single-color normalization.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open ArithmeticGeometry.Langlands

public theorem poweredTrace (a : Powered) : PoweredTrace := by
  classical
  constructor
  intro p _ X ι E β h hβ v hv x hx
  have hd : 0 < X.dim := by
    rw [← X.card_roots v.aFrob]
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨x, hx⟩
  obtain ⟨K,hK,hreal⟩ := ((Filter.eventually_ge_atTop (⟨E,hβ.finite⟩ : LField)).and
    (Rows.eventually_realizes h.semisimple h.isContinuous hd ι)).exists
  obtain ⟨⟨w,τ⟩,hτ⟩ := pEmbeddingRes_surjective (ι.comp K.emb)
  obtain ⟨R,γ,r⟩ := hreal w τ hτ
  have hr : R.rep.FinitelyRamified :=
    h.finitelyRamified.mono fun _ => r.unramified
  suffices z : Nonempty (PowerSample (algebraMap K w.Comp) R β) from
    a.bound w.toPlace.denseRange hr hβ.nonneg z.some (r.unramified hv) τ.val (r.root hx)
  obtain ⟨S,u,hs,hmono,hgap,m,hm,C,hC,hval⟩ := hβ.bound
  obtain ⟨B,hB⟩ : ∃ B, AllNormLe γ B := by
    obtain ⟨B,hB⟩ := (Set.finite_range fun σ : K →+* ℂ => ‖σ γ‖).bddAbove
    exact ⟨B, allNormLe_iff.mpr (fun σ => hB ⟨σ, rfl⟩)⟩
  have e (u) (hu : u ∈ S) : ∃ y : K, R.coeff u.aFrob = algebraMap K w.Comp y ∧
      IsIntegral ℤ (m u * y) ∧ AllNormLe y ((B*C+1) * (u.q : ℝ) ^ β) := by
    obtain ⟨-,t,ht,he,hi,hn⟩ := hval u hu
    obtain ⟨y,rfl⟩ := LField.mem_subfield.mp (hK ht)
    change _ = ι.comp K.emb y at he
    rw [← hτ] at he
    refine ⟨γ*y, (r.map_eq he).symm, r.integral he ?_, (hB.mul
      ((allNormLe_map_iff K.emb).mp hn)).mono ?_⟩
    · apply (isIntegral_algHom_iff K.emb.toIntAlgHom K.emb.injective).mp
      change IsIntegral ℤ (K.emb _)
      rwa [map_mul, map_natCast]
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
  choose! t ht using e
  let T := {u : FinPlace ℚ | R.rep.UnramifiedAt u}
  have hT : T ∈ degreeOne ℚ := degreeOne_le_cofinite hr
  exact ⟨{
    S := S ∩ T
    u := u
    t := t
    m := m
    C := B*C+1
    sample := hs.inter_degreeOne hT
    mono := hmono
    gap := hgap
    good := fun _ hz => hz.2
    coeff := fun _ hz => (ht _ hz.1).1
    integral := fun _ hz => (ht _ hz.1).2.1
    norm := fun _ hz => (ht _ hz.1).2.2
    m_pos := fun _ hz => (hval _ hz.1).1
    little := hm.mono (inf_le_inf le_rfl (Filter.principal_mono.mpr Set.inter_subset_left))
    C_pos := by have := hB.nonneg; positivity
  }⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
