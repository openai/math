module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupCanonical
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaKSInputs
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjBridge
import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Restriction
import OAI.NumberTheory.Transcendence.MumfordTate.CForms.GroupJoint
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups MixedTate.Modular.Weight Matrix Arith.Local Filter
open scoped ComplexConjugate

open Companions

variable {geo : GeoPred} {t : Sys ⊥ Unit}

lemma descend_matrix_rat {m n : Type} [Finite m] [Finite n]
    {b : Matrix m n ℂ} (h : IsRationalPoint qbar b) :
    ∃ E : IntermediateField ℚ ℂ, NumberField E ∧ IsRationalPoint E b := by
  let E := IntermediateField.adjoin ℚ (Set.range (fun z : m × n => b z.1 z.2))
  have : FiniteDimensional ℚ E := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨⟨i,j⟩,rfl⟩
    exact mem_algebraicClosure_iff'.mp (isRationalPoint_iff_mem.mp
      (isRationalPoint_matrix_iff.mp h i j)))
  exact ⟨E, NumberField.of_module_finite ℚ _, isRationalPoint_matrix_iff.mpr fun i j =>
    isRationalPoint_iff_mem.mpr (IntermediateField.subset_adjoin ℚ _ ⟨(i,j),rfl⟩)⟩

lemma obj_of_indexed (hh : Inputs geo t) {bar} {f} {P} (hp : IndexedPeriod geo bar f P) :
    ∃ E : IntermediateField ℚ ℂ, NumberField E ∧
      ∃ U, Obj (geo ⊥) E U ∧ TraceMatch geo bar f U := by
  obtain ⟨n,X,b,_,ℓ,ρ,hx,hb,_,bi,_,he,hfr⟩ := hp
  obtain ⟨E,hE,hb⟩ := descend_matrix_rat hb
  have cmp := hh.comparison X hx
  let J : Joint := ⟨n,X,cmp, by
    obtain ⟨M,hM⟩ := cmp.mhs
    exact M.regular_action.congr fun t => (hM.act t).symm⟩
  obtain ⟨R,hR⟩ := Joint.exists_rep (J := J) bi ℓ (by
    rintro σ _ ⟨v,rfl⟩
    refine ⟨(ρ σ).val *ᵥ v, ?_⟩
    change b *ᵥ _ = (X.rho ℓ σ).val *ᵥ b *ᵥ v
    rw [mulVec_mulVec, mulVec_mulVec, he])
  let r : X.group →* GL (Fin 2) ℂ := R.a.toHomUnits
  have hr : Regular r := regular_units_hom _ R.reg
  refine ⟨E,hE,code X r, ⟨n,X,hx,r,hr,?_,rfl⟩,
    n,X,hx,r,hr,rfl,ℓ, hfr.mono fun p hp i σ hσ => ?_⟩
  · intro σ hσ g hg hg'
    apply Units.ext
    change twist σ (R.a ⟨g,hg⟩) = R.a ⟨_,hg'⟩
    have h := congrArg (twist σ) (hR ⟨g,hg⟩)
    rw [twist_matrix_mul, twist_matrix_mul, hb σ hσ] at h
    exact mat_cancel_left bi (h.symm.trans (hR ⟨_,hg'⟩))
  · have eq : _ = (ρ σ).val := mat_cancel_left bi
      ((hR (J.rho ℓ σ)).symm.trans (he σ))
    exact (congrArg Matrix.trace eq).trans (hp i σ hσ)

/-- Agreement of evaluations of presentations, not just the codes. -/
lemma pick_intertwines (c : Context (geo ⊥)) {m n : Type}
    [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
    {X : Sys ⊥ n} (hx : geo ⊥ X) {r : X.group →* GL (Fin 2) ℂ}
    (hr : Regular r) {Y : Sys ⊥ m} (hy : geo ⊥ Y) {p : Matrix (Fin 2) m ℂ}
    (hp : (tags Y).Inter (code X r) p) (i : RI ⊥) :
    p * (Y.T i).val = (r ⟨X.T i, X.T_mem_group i⟩).val * p := by
  obtain ⟨f,g⟩ := sum_upper X Y
  have hz := c.closed.sum hx hy
  have e : code (X.sum Y) (r.comp f.proj) = code X r := by
    funext j
    rw [code, MonoidHom.comp_apply, (projection_proj (c.et hz) (c.et hx) f).map]
    rfl
  rw [← code_rep (c.et hz) (c.et hy) g, ← e] at hp
  have := (inter_code (c.arith hz) g.regular_rep
    (hr.monoidHom_comp f.regular_proj) p).mp hp ⟨_,(X.sum Y).T_mem_group i⟩
  rwa [g.rep_apply, MonoidHom.comp_apply, f.proj_T, g.proj_T] at this

lemma coverage (hh : Inputs geo t) (a : Claims geo) : CoefficientCoverage geo := by
  have c : Context (geo ⊥) :=
    ⟨hh.basic.tens _, fun hx => (hh.comparison _ hx).toArithmeticComparison⟩
  refine ⟨fun bar f => obj_of_indexed hh (a.exists_period f bar).choose_spec,
    fun _ _ => c.resAdequacy, ?_⟩
  rintro E _ d b bar f U Y hy ⟨n,X,hx,r,hr,rfl,ℓ,hfr⟩
  let l := algebraMap E ℂ
  have rp : Respects b Y.P.val :=
    fun e => ((RSys.dR_eq_iff ..).mp (hy.normalized e))
  refine ⟨⟨(rp.unit l Y.P.isUnit).unit, rp.pick_mul l,
    fun Q hQ => Units.ext (cut_eq b hQ).symm⟩, ?_⟩
  intro P hP
  let s := slot b (Fin 2) l
  have hs : IsRationalPoint qbar s := by
    refine isRationalPoint_matrix_iff.mpr fun i j => isRationalPoint_iff_mem.mpr ?_
    simp only [s, slot, transpose_apply, pick, of_apply]
    split
    · exact mem_algebraicClosure_iff.mpr
        ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) _).algebraMap (A := ℂ))
    · exact qbar.zero_mem
  refine ⟨.of _, Y, s, s, ℓ,
    fun σ => r ⟨X.rho ℓ σ, X.rho_mem_group ℓ σ⟩, hy.geometric, hs, hs,
    minj_iff_leftInverse.mpr ⟨_,pick_slot b l⟩, ?_, ?_, hfr⟩
  · rw [← cut_eq b hP]; exact rp.mul_slot _
  · intro σ
    have rs : Respects b (Y.rho ℓ σ).val := fun e => (hy.hom e).comm _
    have h := rs.mul_slot l
    have e : pick b (Fin 2) l * (Y.rho ℓ σ).val = _ :=
      pick_intertwines c hx hr hy.geometric hy.projects (.et ℓ σ)
    rw [cut_eq b e] at h
    exact h

lemma IndexedPeriod.bases {f bar} {P Q B D : GL (Fin 2) ℂ}
    (hp : IndexedPeriod geo bar f P) (i : IsRationalPoint qbar B)
    (j : IsRationalPoint qbar D) (n : P * B = D * Q) :
    IndexedPeriod geo bar f Q := by
  obtain ⟨_,X,b,d,ℓ,ρ,hx,hb,hd,s,y,a,t⟩ := hp
  refine ⟨_,X,_,_,ℓ,fun σ => B⁻¹ * ρ σ * B,hx,
    hb.mat_mul (isRationalPoint_gl_iff.mp i),
    hd.mat_mul (isRationalPoint_gl_iff.mp j),
    minj_mul s (minj_gl _), msq_mul y (congrArg Units.val n), fun σ => ?_,
    t.mono fun p tp f σ he => ?_⟩
  · exact msq_mul (a σ) (congrArg Units.val (show ρ σ * B = B * (B⁻¹ * ρ σ * B) by
      rw [← mul_assoc B, mul_inv_cancel_left]))
  · rw [Units.val_mul, trace_mul_comm, ← Units.val_mul, mul_inv_cancel_left]
    exact tp f σ he

public theorem PeriodsOfNewforms.assemblyStep [Geo.Comparison] [Deep.AbsoluteComparison]
    [Theory] (i : Identification) [FrobeniusDensity] (g : GroupBridge)
    (k : Kuga.KSInputs) :
    PeriodsOfNewforms where
  toFull := by
    obtain ⟨v,⟨_,x⟩,-⟩ := k Deep.comparisonPP inferInstance
    exact Full.of_ks i g v x
  real_frobenius :=
    ⟨conj_pt (Subsingleton.elim ..), fun _ _ _ _ _ a => a.conj_bridge a _ rfl⟩
  coefficients := by
    obtain ⟨-,⟨_,x⟩,-⟩ := k Deep.comparisonPP inferInstance
    exact coverage x (g.claims x)
  bases := by
    rintro _ _ _ _ _ ⟨_,h⟩ i j n
    exact ⟨_,h.bases i j n⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
