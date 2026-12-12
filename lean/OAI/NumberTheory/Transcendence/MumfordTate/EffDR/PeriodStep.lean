module

public import OAI.NumberTheory.Transcendence.Eff.VectorBasis

public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Period
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.PeriodFormula
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.IntegrationEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffDR.Roof
public import OAI.NumberTheory.Transcendence.Geo.Deligne.CompareMaps
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import OAI.NumberTheory.Transcendence.Geo.SA.BettiChain

/-! # Evaluating de Rham periods as KZ periods -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective

open Geo

attribute [local irreducible]
  DiffSpace.derived DiffSpace.sections DiffSpace.into
  LogFam.space LogFam.Map.space LogFam.spaceScalar

attribute [local irreducible] Geo.toForm

open Cell Betti Module PeriodFormula
open scoped BettiEff

namespace PeriodAlgorithm

open Simplicial

instance repNash {K : Type} [Field K] [ERep K]
    (σ : K →+* ℂ) (X : SchFT K) [AGFrame X] :
    ∀ n, ERep (SS.Gen ((nashDiag σ).obj X) n)
  | .ofNat q =>
    inferInstanceAs (ERep {s : C(simplex q,X.pt (Sp.pt σ)) // NashSimplex ∅ s})
  | .negSucc _ => ⟨fun _ => idleE⟩

@[effect] lemma simplex_ops [AnSA] [AffineAPI] :
    Can (EFIELD K, ALL σ : K →+* ℂ, baseExact (Sp.pt σ) ⟶ₑ
      ESCH K X, ALL [IsAffine X.X], INPUT q : ℕ,
      enumerate ((nashDiag σ).obj X _⦋q⦌) ∧ₑ
      decEqE ((nashDiag σ).obj X _⦋q⦌)) := by
  eff_intro' K σ X q
  let T := {s : C(simplex q,X.pt (Sp.pt σ)) // NashSimplex ∅ s}
  eff_change enumerate T ∧ₑ decEqE T
  unfold T
  eff

local macro "EPR " K:ident ppSpace σ:ident ppSpace n:ident ppSpace A:ident ", " t:term : term =>
  `(EFIELD $K, ALL $σ:ident : $K →+* ℂ, baseExact (Sp.pt $σ) ⟶ₑ
    INPUT $n:ident : ℤ, ECELL $K $A, ALL [∀ i, IsAffine (($A).X i).X], $t)

@[effect] lemma get_chain :
    Can (EPR K σ n A, INPUT c : Gen A σ n →₀ ℚ, getE (PeriodFormula.chain c)) := by
  eff_intro' K σ n A c
  unfold PeriodFormula.chain nashFrameIn
  eff_apply BettiEff.cellNat_push
  · eff_apply BettiEff.cellNat_map
    eff_intro i q (s,h)
    eff_apply h
  · eff

variable [AnSA] [AffineAPI]

@[effect] lemma kz_term [SubAPI] [RegAPI] :
    Can (EPR K σ n A, INPUT (z : (A.coh (NΓ K)).E n) (g : Gen A σ n),
      kz (term z g)) := by
  eff_intro' K σ n A z g
  eff_have h : getE g.s
  · eff
  eff_apply kz.integrate_asForm K (A.X g.i) σ g.q g.s.val (z.val g.i g.q) g.s.property
  all_goals first | eff_apply h | eff

variable [FullMapAPI] [FreeAbAPI]

omit [AffineAPI] in
lemma test :
    Can (EPR K σ n A, ECELL K X,
      ALL (ι : Type) [ERep ι], finData ι ⟶ₑ
      INPUT (b : Basis ι ℚ (X.HB (Sp.pt σ) ℚ n)) (j : ι)
        (f : A ⟶ X) (c : Gen A σ n →₀ ℚ),
        getE (Valid f b j c)) := by
  unfold Valid
  eff

lemma find_cycle [HBFinite] :
    Can (EPR K σ n A, ECELL K X,
      ALL (ι : Type) [ERep ι], finData ι ⟶ₑ
      INPUT (b : Basis ι ℚ (X.HB (Sp.pt σ) ℚ n)) (j : ι)
        (f : A ⟶ X),
      ALL (_ : ∀ i, Smooth (A.X i).π)
        (_ : Function.Injective (pullB (Sp.pt σ) ℚ n f)),
      FIND c, Valid f b j c) := by
  eff_intro' K σ n A X ι b j f hs hf
  eff_have hen : enumerate K
  · eff
  eff_have hs' : baseExact (Sp.pt σ)
  · eff
  eff_search
  · exact exists_valid (AnSA.const_base hen.can hs'.can) hs f hf b j
  · eff
  · eff [test]

end PeriodAlgorithm

@[effect] lemma kz.list_sum [ESATheory] :
    Can (ALL (ι : Type*) [ERep ι] (f : ι → ℂ), INPUT l : List ι,
      (INPUT i, ALL _ : i ∈ l, kz (f i)) ⟶ₑ kz ((l.map f).sum)) := by
  eff_intro' ι f
  eff_list_induction i l ih
  · simp only [List.map_nil, List.sum_nil]
    eff
  eff_intro h
  rw [List.map_cons, List.sum_cons]
  eff_apply kz.add
  · eff_apply h i (List.mem_cons_self ..)
    eff
  · eff_apply ih
    eff_intro j hj
    eff_apply h j (List.mem_cons_of_mem i hj)
    eff

@[effect] lemma kz.finset_sum [ESATheory] :
    Can (ALL (ι : Type*) [ERep ι] (f : ι → ℂ), INPUT s : Finset ι,
      (INPUT i, ALL _ : i ∈ s, kz (f i)) ⟶ₑ kz (∑ i ∈ s, f i)) := by
  eff_intro' ι f (s,h) +a
  obtain ⟨m,hnd⟩ := s
  eff_obtain l hl := h
  change (l : Multiset ι) = m at hl
  subst m
  eff_apply kz.list_sum ι f l
  · eff
  · eff_apply a eff_stop

theorem EDRPeriod.assemblyStep [AnSA] [AffineAPI] [FullMapAPI] [FreeAbAPI]
    [SubAPI] [RegAPI] [EDRForms] [Comparison] : EDRPeriod where
  coordinates := by
    intro _
    eff_intro' K σ X n ι b j (x,h)
    eff_obtain r hr := h
    subst x
    have := r.affine
    have hf : Function.Injective (pullB (Sp.pt σ) ℚ n r.f) :=
      (pullD_injective_iff σ n r.f).mp r.bijective.1
    eff_obtain c hc := PeriodAlgorithm.find_cycle K σ n r.A.obj X ι b j r.f r.smooth hf
    all_goals try eff
    rw [hc.formula r.smooth r.val r.cycle r.pullD_val]
    esa_eff [kz.of_esa]

end OAI.NumberTheory.Transcendence.Effective
