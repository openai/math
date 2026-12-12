module

public import OAI.NumberTheory.Transcendence.Geo.SA.NashSimplex
public import OAI.NumberTheory.Transcendence.Geo.An.Eval
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SCV
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Global
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.AffineAPI
public import OAI.NumberTheory.Transcendence.Geo.SA.EffAn
public import OAI.NumberTheory.Transcendence.Geo.SA.EffDeriv
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCochain

/-!
# Effectively finding overconvergent semialgebraic simplices

For affine schemes over a computable base. The extension criterion
is amenable to first-order calculus by testing holomorphicity on a
finite generating set of functions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open CategoryTheory AlgebraicGeometry Filter Topology Geo Betti Analytic

lemma RingView.regAt_test {R : Type} [CommRing R]
    {X : SchFT R} [IsAffine X.X] (v : RingView (Sp.adj X.π))
    {D : Type} [TopologicalSpace D] [Plots D]
    {s : (Sp R).pt ℂ} {f : D → X.pt s} {x : D} {k : Reg} :
    RegAt k f x ↔ RegAt k (fun t i => (f t).val.evalΓ (v.gen i)) x := by
  rw [regAt_subtype, ← X.X.toSpecΓ.regAt_pt_comp_iff, Sp.regAt_point_iff]
  simp only [Scheme.pt.toRingHom_pt_toSpecΓ]

  rw [regAt_pi', regAt_pi']
  refine eventually_congr (.of_forall fun y => ⟨fun h _ => h _, ?_⟩)
  intro h a
  obtain ⟨p,rfl⟩ := v.exists_poly a
  induction p using MvPolynomial.induction_on with
  | C =>
    have e (t) : X.π.pt (f t).val = s := (f t).property
    simp only [MvPolynomial.eval₂_C, Scheme.pt.evalΓ_adj, e]
    exact regAt_const
  | add _ _ hp hq =>
    simp only [MvPolynomial.eval₂_add, map_add]
    exact hp.add hq
  | mul_X _ _ hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    exact hp.mul (h _)

namespace esa

@[effect] lemma evalΓ [AnSA] :
    Can (ERING R, ESCH R X, INPUT a : Γ(X.X, ⊤),
      esa (fun x : X.X.pt ℂ => x.evalΓ a)) := by
  simp only [← Scheme.pt.eval_rawOf_top]
  esa_eff

@[effect] lemma holAt_an [AnSA] [AffineAPI] :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X] (s : (Sp R).pt ℂ),
      INPUT n : ℕ, ECODE D,
      ALL f : D → Cn n → X.pt s, esa (fun z : D × Cn n => f z.1 z.2) ⟶ₑ
      SAINPUT x : D → Cn n,
        esa (fun d => HolAt (f d) (x d))) := by
  eff_intro' R X s n D f x +_
  eff_obtain v _ := AffineAPI.view R X
  · eff
  · eff
  simp only [v.regAt_test, holAt_iff, analyticAt_iff]
  esa_eff

section
variable [ESABase]

@[effect] lemma beta_simplex :
    Can (INPUT n : ℕ,
      esa (complexBary (n := n)) ∧ₑ esa (times (n := n))) := by
  unfold complexBary times
  esa_eff

@[effect] lemma bary_time :
    Can (INPUT n : ℕ, esa (bary (n := n))) := by
  unfold bary hi lo
  esa_eff

@[effect] lemma ordered_mem :
    Can (INPUT n : ℕ, esa (fun x => x ∈ ordered n)) := by
  simp only [ordered_iff]
  esa_eff

@[effect] lemma via_bary :
    Can (ECODE X, INPUT n : ℕ, SAINPUT f : Cn (n+1) → X,
      esa (viaBary f)) := by
  unfold viaBary
  esa_eff

end
end esa

lemma nashSimplex_empty_iff {X : Type} [TopologicalSpace X] [Plots X] [SACoord X]
    {n : ℕ} {a : C(simplex n,X)} :
    NashSimplex ∅ a ↔ ∃ f : SAMap (Cn (n+1)) X, NashExt a f := by
  constructor
  · rintro ⟨f,p,h⟩
    exact ⟨⟨_,p⟩,h⟩
  · rintro ⟨f,h⟩
    exact ⟨_,f.sa,h⟩

open scoped BettiEff

variable [AnSA] [AffineAPI]

@[effect] lemma get_nashExt :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X],
      EBASE R s, INPUT n : ℕ,
      INPUT (a : C(simplex n,X.pt s)) (f : SAMap (Cn (n+1)) (X.pt s)),
        getE (NashExt a f)) := by
  eff_intro' R X s n a f
  eff_apply esa.decide
  unfold NashExt
  esa_eff

@[effect] lemma semi_nashSimplex :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X],
      EBASE R s, INPUT n : ℕ, INPUT a : C(simplex n,X.pt s),
        semi (NashSimplex ∅ a)) := by
  simp only [nashSimplex_empty_iff]
  eff

lemma find_nashExt :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X],
      EBASE R s, INPUT n : ℕ, INPUT a : C(simplex n,X.pt s),
      ALL _ : NashSimplex ∅ a, FIND f : SAMap _ _, NashExt a f) := by
  eff_intro' R X s n a h
  eff_search
  · exact nashSimplex_empty_iff.mp h
  · eff
  · eff

@[effect] lemma enum_nashSimplex :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X],
      EBASE R s, INPUT n : ℕ,
        enumerate {a : C(simplex n,X.pt s) // NashSimplex ∅ a}) := by
  eff_intro' R X s n
  let S := {f : SAMap (simplex n) (X.pt s) // Continuous f}
  eff_have : enumerate S
  · eff_apply can_enum_subtype
    · eff
    · eff_intro' f
      eff_apply can_semi_of_decide
      eff_apply esa.decide
      esa_eff
  let toC (a : S) : C(simplex n,X.pt s) := ⟨_,a.property⟩
  eff_have : INPUT a, getE (toC a)
  · unfold toC
    esa_eff
  eff_enum fun a : {a : S // NashSimplex ∅ (toC a)} => ⟨toC a.val,a.property⟩
  · rintro ⟨a,h⟩
    exact ⟨⟨⟨⟨a,h.sa⟩,a.continuous⟩,h⟩,rfl⟩
  · eff
  · eff

end OAI.NumberTheory.Transcendence.Effective
