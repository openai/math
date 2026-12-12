module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Jet
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Translate
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart

/-!
# Jet vector fields on an affine chart

Construct polynomial representatives by shifting the universal
section by dual-number increments. Verify on local-ring points.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive

open AlgebraicGeometry AGp DualNumber MvPolynomial

variable {k ι : Type} [Field k]
    {G : AGp (Sp k)}
    (U : AChart G.alg.π) (d : Module.Basis ι k G.ratLie)
    {R S : Type} [CommRing R] [CommRing S]
    {s : (Sp k).pt R} {t : (Sp k).pt S}

private lemma idbase (s : (Sp k).pt R) :
    (Sp.pt (.id k)).map s.toRingHom = s := by simp

private def shift (x : G.pt s) (v : G.ratLie) : G.pt (thick s) :=
  G.liftDual s x + G.map _ (thick_map _ (idbase s)) v.dualPt

private lemma map_shift (x : G.pt s) (v) (φ : R →+* S) (h : s.map φ = t) :
    G.map _ (thick_map _ h) (shift x v) = shift (G.map _ h x) v := by
  rw [shift,shift,map_add,mapCoeff_liftDual _ h,AGp.map_map]
  subst t
  simp only [Sp.toRingHom_map]
  rfl

private lemma red_shift (x : G.pt s) (v) :
    G.redDual _ (shift x v) = x := by
  rw [shift,map_add,redDual_liftDual,add_eq_left]
  trans G.map _ (idbase s) (G.redDual _ v.dualPt)
  · rw [redDual,redDual,AGp.map_map,AGp.map_map,map_congr (red_comp_mapCoeff _)]
  · simp

private lemma shift_eq [IsLocalRing R] (x : G.pt s) (v) :
    shift x v = G.liftDual _ x + (G.extend s v).dualPt := by
  rw [shift, ← dualPt_lieMap _ (idbase s)]
  rfl

private lemma sp_red_surjective : Function.Surjective (Sp.map (red R)) := by
  change Function.Surjective (PrimeSpectrum.comap _)
  rw [← Set.range_eq_univ, range_comap_of_surjective _ _ red_surjective,
    PrimeSpectrum.zeroLocus_eq_univ_iff]
  obtain ⟨n,hn⟩ := red_nilpotent (k := R)
  intro a ha
  exact mem_nilradical.mpr ⟨n, show a ^ n ∈ (0 : Ideal R[ε]) from
    hn ▸ Ideal.pow_mem_pow ha n⟩

private lemma shift_mem (x : G.pt s) (v) (hx : ∀ w, x.val.hom w ∈ U.U)
    (w) : (shift x v).val.hom w ∈ U.U := by
  obtain ⟨w,rfl⟩ := sp_red_surjective w
  change (G.redDual _ (shift x v)).val.hom w ∈ U.U
  rw [red_shift]
  exact hx w

lemma exists_vf (v : G.ratLie) (j : U.I) :
    ∃ p : MvPolynomial U.I k, ∀ {A : Type} [CommRing A] [IsLocalRing A]
      {s : (Sp k).pt A} (x : G.pt s), x.val.support ∈ U.U →
      derivRaw x (U.z j) (G.extend s v) =
        eval₂ s.toRingHom (U.ev x.val) p := by
  let ξ := G.mkPt U.aff.genericPt rfl
  obtain ⟨c,hc⟩ := (shift ξ v).val.exists_reads_of_reg
    (fun w => U.reg j _ (shift_mem U ξ v U.aff.generic_mem w))
  obtain ⟨p,hp⟩ := U.exists_eval _ (G.alg.X.regOn_rawOf U.U c.snd)
  refine ⟨p, ?_⟩
  intro A _ _ s x hx
  obtain ⟨f,hf⟩ := U.aff.exists_map_generic x.val
    (fun w => (x.val.specializes_support w).mem_open U.U.isOpen hx)
  have hs : (G.alg.π.pt U.aff.genericPt).map f = s := by
    rw [← Scheme.pt.pt_map,hf,x.property]
  have he : G.map f hs ξ = x := pt.ext hf
  have hh := (hc.map (mapCoeff f)).eval
  rw [← val_map (h := thick_map _ hs),map_shift _ _ _ hs,he,shift_eq,eval_liftDual_add] at hh
  have hm := ((U.aff.generic_reads c.snd).map f).eval
  rw [hf] at hm
  conv_rhs => rw [← congrArg Scheme.pt.toRingHom x.property, ← U.eval_ev]
  rw [Scheme.pt.eval_def,hp _ hx,← Scheme.pt.eval_def,hm]
  exact congrArg TrivSqZeroExt.snd hh

/-- Polynomial vector fields. -/
def chartTable : Table ι U.I k :=
  fun i j => (exists_vf U (d i) j).choose

lemma derivRaw_chart [IsLocalRing R]
    (x : G.pt s) (hx : x.val.support ∈ U.U) (i j) :
    derivRaw x (U.z j) (extendBasis s d i) =
      eval₂ s.toRingHom (U.ev x.val) (chartTable U d i j) := by
  rw [extendBasis_apply]
  exact (exists_vf U (d i) j).choose_spec x hx

variable [IsLocalRing R] {L : Type} [Field L] [Algebra L R] (σ : k →+* L)
  (hs : (algebraMap L R).comp σ = s.toRingHom)
  (x : G.pt s) (hx : x.val.support ∈ U.U)
include hs hx

lemma derivRaw_chart_map (i j) :
    derivRaw x (U.z j) (extendBasis s d i) =
      aeval (U.ev x.val) (mapTable σ (chartTable U d) i j) := by
  rw [derivRaw_chart U d x hx,mapTable,← hs]
  exact (eval₂_map ..).symm

lemma ev_shift [Fintype ι] (v : ι → L) (j) :
    U.ev (G.liftDual _ x +
      (∑ i, algebraMap L R (v i) • extendBasis s d i).dualPt).val j =
      ⟨U.ev x.val j, aeval (U.ev x.val)
        (∑ i, v i • mapTable σ (chartTable U d) i j)⟩ := by
  rw [AChart.ev, eval_liftDual_add, ← derivRaw_apply]
  simp_rw [map_sum,map_smul,derivRaw_chart_map U d σ hs x hx]
  simp only [smul_eq_mul, Algebra.smul_def]
  rfl

lemma aeval_shift [Fintype ι] (v : ι → L) (f : MvPolynomial U.I L) :
    aeval (U.ev (G.liftDual _ x +
      (∑ i, algebraMap L R (v i) • extendBasis s d i).dualPt).val) f =
      ⟨aeval (U.ev x.val) f, aeval (U.ev x.val)
        (∑ i, v i • diff (mapTable σ (chartTable U d)) i f)⟩ := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp
    rfl
  | add a b ha hb =>
    simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]
    rfl
  | mul_X a j ha =>
    simp only [map_mul, aeval_X, ha, ev_shift U d σ hs x hx,
      Derivation.leibniz, smul_eq_mul, diff_X, smul_add, Finset.sum_add_distrib]
    simp only [← mul_smul_comm, ← Finset.mul_sum, map_add, map_mul, aeval_X]
    apply TrivSqZeroExt.ext
    · rfl
    · exact congrArg₂ (· + ·) rfl (mul_comm _ _)

end OAI.NumberTheory.Transcendence.Exponential.Transport.PeakDrive
