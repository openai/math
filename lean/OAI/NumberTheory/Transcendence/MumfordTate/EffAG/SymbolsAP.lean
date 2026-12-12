module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.SymbolsReg
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.GoalOf

/-! # Symbolics and affine presentations

In particular we get the scheme data for explicit affine schemes, and
computations at symbolic points amount to evaluating coordinates.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.Symbolic

open AGFrame

lemma ker_shares {R A : Type} [CommRing R] [CommRing A] [IsLocalRing A]
    (X : SchFT R) [AGFrame X] (ρ : R →+* A) (a) :
    ker X ρ a ↔ shares X (Sp.pt ρ) (a ∘ Sum.inl) (a ∘ Sum.inr) := by
  simp [ker, graph, shares, and_left_comm]

lemma introScheme :
    Can (ER R, SCH R X, getE (arity X) ⟶ₑ
      (LOCALMODEL R A ρ G, ALL a b, kTuple G a ⟶ₑ kTuple G b ⟶ₑ
        kP G (shares X (Sp.pt ρ) a b)) ⟶ₑ
      schemeData X) := by
  eff_intro' R X
  rw [schemeData_eq]
  eff_split
  · eff
  · eff_symbolic
    simp only [ker_shares]
    eff

/-! ## Spectrum of a presented extension -/

scoped macro "VIEWER " R:ident S:ident f:ident v:ident ", " t:term : term =>
  `(ER $R, ER $S, INPUT ($f:ident : $R →+* $S) ($v:ident : RingView $f), $t)

@[scoped effect high] lemma specArity :
    Can (VIEWER R S φ v, getE (arity v.spec)) := by
  eff_intro' R S φ v
  eff_change getE v.n
  eff


section
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A]
  {φ : R →+* S} (v : RingView φ)

lemma atPoint_comp (x : v.spec.X.pt A) :
    (v.atPoint x).comp φ = (v.spec.π.pt x).toRingHom := by
  rw [v.spec_π, Sp.map_pt, Sp.toRingHom_pt]; rfl

lemma shares_spec [IsLocalRing A] (ρ : R →+* A) (a b) :
    shares v.spec (Sp.pt ρ) a b ↔ a = b ∧ v.eqns.Solves ρ a := by
  simp only [shares, v.names_spec, ← v.exists_hom_iff]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨rfl, v.atPoint x.1, by rw [atPoint_comp, x.2, Sp.toRingHom_pt], rfl⟩
  · rintro ⟨rfl, ψ, rfl, rfl⟩
    refine ⟨⟨Sp.pt ψ, ?_⟩, ?_⟩
    · rw [v.spec_π, Sp.map_pt, Sp.toRingHom_pt]
    · simp

end

@[scoped effect] lemma specData :
    Can (VIEWER R S φ v, schemeData v.spec) := by
  eff_intro' R S φ v
  eff_apply introScheme
  · eff
  · eff
  · simp only [shares_spec]
    eff


open MvPolynomial

lemma specPolynomial :
    Can (VIEWER R S φ v, INPUT s : S,
      FIND p : MvPolynomial (Fin v.n) R, eval₂ φ v.gen p = s) := by
  eff_intro' R S φ v s
  eff_search
  · exact v.exists_poly s
  · eff
  · eff

@[scoped effect] lemma specAtBase :
    Can (SL D A δ G, VIEWER R S φ v,
      ALL x, kPt G v.spec x ⟶ₑ kBase G (v.atPoint x)) := by
  eff_intro' D A δ G R S φ v x s
  eff_obtain p hp := specPolynomial R S φ v s
  · eff
  · eff
  · eff
  · eff
  · eff
  eff_apply graphT
  eff_intro y _
  eff_kvia ∃ a, names a x ∧ eval₂ (v.spec.π.pt x).toRingHom a p = y
  · eff
  · rw [← hp, eval₂_comp_left, atPoint_comp]
    simp only [v.names_spec, exists_eq_left]
    rfl

lemma specOfBase :
    Can (SL D A δ G, VIEWER R S φ v,
      ALL x, kBase G (v.atPoint x) ⟶ₑ kPt G v.spec x) := by
  eff_intro' D A δ G R S φ v x
  eff_split
  · eff_apply introNames
    eff_intro a _
    eff_change kP (G.snoc a) (a = v.atPoint x ∘ v.gen)
    eff
  · unfold kSp
    rw [← atPoint_comp]
    eff

@[scoped effect] lemma specPt :
    Can (SL D A δ G, VIEWER R S φ v,
      ALL ψ, kBase G ψ ⟶ₑ kPt G v.spec (Sp.pt ψ)) := by
  eff_intro' D A δ G R S φ v ψ
  eff_apply specOfBase
  · eff
  · eff
  · eff
  · eff
  · unfold RingView.atPoint
    rw [Sp.toRingHom_pt]; eff


lemma fromBaseSpec :
    Can (SL D A δ G, VIEWER R S φ v, ALL x : (Sp S).pt A,
      kSp G x ⟶ₑ kPt G v.spec x) := by
  eff_intro' D A δ G R S φ v x
  rw [← Sp.pt_toRingHom x]
  eff

lemma toBaseSpec :
    Can (SL D A δ G, VIEWER R S φ v,
      ALL x, kPt G v.spec x ⟶ₑ kSp G (R := S) x) := by
  eff_intro' D A δ G R S φ v x
  eff_change kBase G (v.atPoint x)
  eff

lemma ofPtBase :
    Can (SL D A δ G, RR R, ALL x,
      kPt G (base (Sp R)) x ⟶ₑ kSp G (R := R) x) := by
  eff_intro' D A δ G R x
  rw [← show (base (Sp R)).π.pt x = x from Scheme.pt.pt_id _]
  eff

lemma specIdMaps :
    Can (VIEWER R S φ v,
      fullMapData (base (Sp S)) v.spec (𝟙 (Sp S)) ∧ₑ
      fullMapData v.spec (base (Sp S)) (𝟙 (Sp S))) := by
  eff_intro' R S φ v
  eff_split
  · eff_apply introFull
    · eff
    · eff
    · eff
    · eff_intro' A ρ G x _
      rw [Scheme.pt.pt_id]
      eff_apply fromBaseSpec <;> eff [ofPtBase]
  · eff_apply introFull
    · eff
    · eff
    · eff
    · eff_intro' A ρ G x _
      erw [Scheme.pt.pt_id]
      eff_have : kSp G (R := S) x
      · eff_apply toBaseSpec (v := v) <;> eff
      eff


/-! ## In particular, the spectrum of an AP -/

@[scoped effect] lemma tautView :
    Can (ER R, INPUT P : AP R, getE (RingView.taut P)) := by
  unfold RingView.taut; eff

@[scoped effect] lemma apData :
    Can (ER R, INPUT P : AP R, schemeData P.obj) := by
  eff_intro' R P
  eff_change schemeData (RingView.taut P).spec
  eff

@[scoped effect] lemma apHom :
    Can (SL D A δ G, ER R, INPUT P : AP R,
      ALL x, kPt G P.obj x ⟶ₑ kBase G (P.hom x)) := by
  eff_intro' D A δ G R P x +h
  eff_apply specAtBase (v := RingView.taut P) x
  · eff
  · eff
  · eff
  · eff
  · eff_apply h

@[scoped effect] lemma apPt :
    Can (SL D A δ G, ER R, INPUT P : AP R,
      ALL ψ, kBase G ψ ⟶ₑ kPt G P.obj (Sp.pt ψ)) := by
  eff_intro' D A δ G R P ψ
  eff_change kPt G (RingView.taut P).spec (Sp.pt ψ)
  eff

@[scoped effect] lemma apAtPt :
    Can (SL D A δ G, ER R, INPUT P : AP R,
      ALL x, kPt G P.obj x ⟶ₑ kTuple G (P.atPt x)) := by
  unfold AP.atPt; eff

end OAI.NumberTheory.Transcendence.Effective.Symbolic
