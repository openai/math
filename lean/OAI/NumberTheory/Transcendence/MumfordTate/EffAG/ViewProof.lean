module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.RegProof
public import OAI.NumberTheory.Transcendence.Eff.Localization

/-! # Effective ring presentations

Viewing spectra as schemes over a smaller ring, and viewing
affine schemes by their rings. We also get compositions of ring
presentations by geometric search. And an elementary method to
obtain a relative presentation over an intermediate ring.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.ViewProof

open AGFrame Symbolic

lemma lift : GoalOf @ViewAPI.lift := by
  eff_intro' R S φ v A ρ a h s
  eff_aux eff_obtain p ep := specPolynomial R S φ v s
  rw [← ep, MvPolynomial.eval₂_comp_left, v.lift_comp, v.lift_gen]
  eff

lemma iso : GoalOf @ViewAPI.iso := by
  unfold RingView.iso
  eff [lift]

lemma away : GoalOf @ViewAPI.away := by
  unfold RingView.away RingView.ofAway
  eff

lemma spec : GoalOf @ViewAPI.spec := by eff [specIdMaps]

lemma map : GoalOf @ViewAPI.map := by
  eff_intro' R S φ v T B ψ w χ
  eff_aux eff_apply introFull
  eff_intro' A ρ G x _
  erw [Sp.map_pt]
  eff_change kPt G w.spec (Sp.pt ((v.atPoint x).comp χ))
  eff

lemma point : GoalOf @ViewAPI.point := by
  eff_intro' R S φ v B u
  eff_aux eff_apply recoverPoint
  eff_intro' A σ G
  erw [Sp.pt_map]; eff

lemma atPoint : GoalOf @ViewAPI.atPoint := by
  eff_intro' R S φ v B x
  eff_aux eff_apply recoverBase
  eff_intro' A σ G
  rw [RingView.atPoint, ← Sp.toRingHom_map]
  eff_change kBase G (v.atPoint (x.map σ))
  eff


lemma adj : GoalOf @ViewAPI.adj := by
  eff_intro' R S φ v T X f s
  eff_aux eff_apply introGlobal
  eff_intro' A τ G x _
  rw [RingView.adj, Scheme.pt.evalΓ_adj]
  eff_change kT G (v.atPoint (f.pt x) s); eff

lemma adjSymm : GoalOf @ViewAPI.adjSymm := by
  eff_intro' R S φ v T X g
  eff_aux eff_apply introFull
  eff_intro' A τ G x _
  eff_aux eff_apply specOfBase
  eff_intro s
  rw [RingView.atPoint, RingView.adj, ← Scheme.pt.evalΓ_adj, Equiv.apply_symm_apply]
  eff

@[local effect] lemma global [RegAPI] : GoalOf @ViewAPI.global := by
  eff_intro' R S φ v
  eff_split
  · eff_have : getE (⇑v.global)
    · eff_intro s
      eff_aux eff_apply introGlobal
      eff_intro' A ρ G x _
      erw [RingView.global, Scheme.pt.evalΓ_global]
      eff_change kT G (v.atPoint x s); eff
    eff_split
    · eff
    eff_intro t
    eff_search_eq fun s => v.global s = t
    · exact fun _ => v.global.eq_symm_apply.symm
    · eff
    · eff
  · eff_intro s
    eff_aux eff_apply introReg
    eff_intro' A ρ G x _ _
    erw [Sp.eval_raw]
    eff_change kT G (v.atPoint x s); eff


/-! ## Postcomposition

The post-frame records a name from X and a name from the
spectrum of the presented ring extension. Thus it is straightforward
to symbolically convert between points on X and its postcomposition.
-/

section
variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [IsLocalRing A]
  {φ : R →+* S} (v : RingView φ) (X : SchFT S) [AGFrame X]

lemma append_iff (x : X.X.pt A) (a : Vars v.spec → A) (b : Vars X → A) :
    names (X := v.post X) (Fin.append a b) x ↔
    names (X := v.spec) a (X.π.pt x) ∧ names b x := by
  rw [RingView.names_post, PP.append_comp_left, PP.append_comp_right]
  rfl
end

@[local effect high] lemma postArity :
    Can (VIEWER R S φ v, ESCH S X, getE (arity (v.post X))) := by
  eff_intro' R S φ v X
  eff_change getE (v.n + arity X); eff

lemma toPost :
    Can (SL D A δ G, VIEWER R S φ v, ESCH S X,
      ALL x, kPt G X x ⟶ₑ kPt G (v.post X) x) := by
  eff_intro' D A δ G R S φ v X x
  eff_split
  · eff_apply introNames
    simp only [RingView.names_post]; eff
  · rw [v.post_π, Scheme.pt.pt_comp]; eff


lemma postπPt :
    Can (SL D A δ G, VIEWER R S φ v, ESCH S X, ALL x : X.X.pt A,
      kPt G (v.post X) x ⟶ₑ kPt G v.spec ((v.postπ X).hom.pt x)) := by
  eff_intro' D A δ G R S φ v X x
  eff_split
  · eff_apply introNames
    eff_intro a _
    eff_kvia ∃ b : Vars X → A, names (X := v.post X) (Fin.append a b) x
    · eff
    · simp only [append_iff, exists_and_left]
      exact and_iff_left (exists_name x)
  · eff

lemma fromPost :
    Can (SL D A δ G, VIEWER R S φ v, ESCH S X, ALL x : X.X.pt A,
      kPt G (v.post X) x ⟶ₑ kPt G X x) := by
  eff_intro' D A δ G R S φ v X x
  eff_split
  · eff_apply introNames
    eff_intro b _
    eff_kvia ∃ a : Vars v.spec → A, names (X := v.post X) (Fin.append a b) x
    · eff
    · simp only [append_iff, exists_and_right]
      exact and_iff_right (exists_name _)
  · eff_apply toBaseSpec (v := v) ((v.postπ X).hom.pt x) <;> eff [postπPt]


@[local effect] lemma postScheme :
    Can (VIEWER R S φ v, ESCH S X, schemeData (v.post X)) := by
  eff_intro' R S φ v X
  eff_aux eff_apply introScheme
  eff_intro' A ρ G a b
  eff_kvia ∃ s : v.spec.X.pt A, v.spec.π.pt s = Sp.pt ρ ∧
    ∃ x, X.π.pt x = s ∧ names (X := v.post X) a x ∧ names (X := v.post X) b x
  · eff_aux eff_apply rawPointExists
    eff_intro s _ c _
    eff_have : kSp (G.snoc c) (R := S) s
    · eff_apply toBaseSpec (v := v) <;> eff
    eff [toPost]
  · constructor
    · rintro ⟨_,h,x,rfl,hx⟩
      refine ⟨⟨x,?_⟩,hx⟩
      rw [v.post_π, Scheme.pt.pt_comp]
      exact h
    · rintro ⟨⟨x,h⟩,hx⟩
      rw [v.post_π, Scheme.pt.pt_comp] at h
      exact ⟨_,h,x,rfl,hx⟩

lemma post : GoalOf @ViewAPI.post := by
  eff_intro' R S φ v X
  eff_split
  · eff
  eff_split
  · eff_apply introHom <;> eff [postπPt]
  eff_split
  · eff_aux eff_apply introFull
    simp only [Scheme.pt.pt_id]
    eff [toPost]
  · eff_aux eff_apply introFull
    eff_intro' A ρ G x _
    erw [Scheme.pt.pt_id]
    eff_apply fromPost (v := v) <;> eff


lemma postHom : GoalOf @ViewAPI.postHom := by
  eff_intro' R S φ v X Y f
  eff_aux eff_apply introHom
  eff_intro' A ρ G x _
  eff_have : kPt G X x
  · eff_apply fromPost (v := v) <;> eff
  eff_apply toPost (x := f.hom.pt x) eff_fst <;> eff

/-! ## Transport and affine search -/

section
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {φ : R →+* S} {ψ : R →+* T}

def transportView (v : RingView φ) (u : S →+* T)
    (h : Function.Bijective u) (comm : u.comp φ = ψ) : RingView ψ where
  toAP := v.toAP
  gen := u ∘ v.gen
  solves := comm ▸ v.solves.map u
  lift_exists {A} _ ρ a ha := by
    let f := v.lift ρ a ha
    let g := f.comp (RingEquiv.ofBijective u h).symm.toRingHom
    have e : g.comp u = f := RingHom.ext fun x =>
      congrArg f ((RingEquiv.ofBijective u h).symm_apply_apply x)
    refine ⟨g, ?_, ?_⟩
    · rw [← comm, ← RingHom.comp_assoc, e, v.lift_comp]
    · rw [← Function.comp_assoc, ← RingHom.coe_comp, e, v.lift_gen]
  ext {A} _ f g e k := by
    have : f.comp u = g.comp u :=
      v.ext (by rw [RingHom.comp_assoc, RingHom.comp_assoc, comm, e]) k
    apply RingHom.ext
    intro y
    obtain ⟨x,rfl⟩ := h.surjective y
    exact DFunLike.congr_fun this x
end


lemma transport :
    Can (RR R, RR S, RR T, ALL (φ : R →+* S) (ψ : R →+* T),
      INPUT (_v : RingView φ) (u : S →+* T),
        ALL (_ : Function.Bijective u) (_ : u.comp φ = ψ),
          FIND _w : RingView ψ, True) := by
  eff_intro' R S T φ ψ v u h k
  eff_use transportView v u h k
  · unfold transportView; eff
  · trivial

/-- Explicit presentation by search for isomorphism. -/
theorem findAffine [SchAPI] [CatAPI] :
    Can (ERING R, ESCH R X, ALL [IsAffine X.X],
      FIND _p : (Σ P : AP R, X ≅ P.obj), True) := by
  eff_intro' R X
  eff_search
  · obtain ⟨P,⟨e⟩⟩ := AP.exists_iso X; exact ⟨⟨P,e⟩,trivial⟩
  · eff
  · eff

/-- A view for the global section ring. -/
lemma view [SchAPI] [CatAPI] [FullMapAPI] : GoalOf @AffineAPI.view := by
  eff_intro' R X
  eff_aux eff_obtain p _ (alg) := findAffine R X
  rcases p with ⟨P,e⟩
  eff_change getE P ∧ₑ getE e at alg
  let v := RingView.taut P
  eff_apply transport R _ _ _ _ v (v.adj X.X e.hom.hom)
  · have : IsIso e.hom.hom.appTop := inferInstanceAs (IsIso (Scheme.Γ.map e.hom.hom.op))
    exact (ConcreteCategory.bijective_of_isIso e.hom.hom.appTop).comp v.global.bijective
  · exact RingHom.ext fun r => (Sp.adj_comp_map e.hom.hom P.eqns.base _).symm.trans
      (congrArg (fun f => Sp.adj f r) e.hom.over)
  · eff
  · eff_aux eff_apply adj
    eff_change fullMapData X P.obj e.hom.hom; eff


lemma compose [SchAPI] [CatAPI] [FullMapAPI] : GoalOf @ViewAPI.compose := by
  eff_intro' R S φ v T ψ w
  let X := v.post w.spec
  have : IsAffine X.X := inferInstanceAs (IsAffine w.spec.X)
  eff_aux eff_obtain g _ := view R X
  eff_apply transport R Γ(X.X,⊤) T _ _ g Sp.global.symm.toRingHom
  · exact Sp.global.symm.bijective
  · refine RingHom.ext fun r => ?_
    change Sp.global.symm (Sp.adj (Sp.map ψ ≫ Sp.map φ) r) = _
    rw [← Sp.map_comp, Sp.adj_map, RingEquiv.symm_apply_apply]
  · eff
  · eff_intro s
    eff_aux eff_apply recoverScalar
    eff_intro' A τ G
    let x : X.X.pt A := Sp.pt τ
    have : x.evalΓ s = τ (Sp.global.symm s) := Sp.global_symm_appTop_map τ s
    erw [← this]
    eff_have : kPt G X x
    · eff_apply toPost T A τ G R S φ v w.spec (Sp.pt τ) <;> eff
    eff

theorem assemblyStep [SchAPI] [CatAPI] [FullMapAPI] [RegAPI] : ViewAPI where
  iso := iso
  lift := lift
  poly := RegProof.poly
  away := away
  taut := by eff
  compose := compose
  spec := spec
  map := map
  global := global
  point := point
  atPoint := atPoint
  adj := adj
  adjSymm := adjSymm
  post := post
  postHom := postHom


/-! ## Relative presentations -/

namespace Relative

open MvPolynomial

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  {φ : R →+* S} {ψ : S →+* T} (v : RingView φ) (w : RingView (ψ.comp φ))
  (p : Fin v.n → MvPolynomial (Fin w.n) R)

def eqns : Eqns S (Fin w.n) :=
  ⟨w.eqns.rels.map (MvPolynomial.map φ) ++
   List.ofFn (fun i => MvPolynomial.map φ (p i) - C (v.gen i))⟩


lemma solves {A : Type} [CommRing A] (σ : S →+* A) (a) :
    (eqns v w p).Solves σ a ↔ w.eqns.Solves (σ.comp φ) a ∧
      ∀ i, eval₂ (σ.comp φ) a (p i) = σ (v.gen i) := by
  simp [eqns,Eqns.Solves,or_imp,forall_and,eval₂_sub,eval₂_map,sub_eq_zero]

/-- Given expressions for images of generators of S in T,
present T over S. -/
def present (h : ∀ i, eval₂ (ψ.comp φ) w.gen (p i) = ψ (v.gen i)) : RingView ψ where
  n := w.n
  eqns := eqns v w p
  gen := w.gen
  solves := (solves ..).mpr ⟨w.solves,h⟩
  lift_exists σ a ha := by
    obtain ⟨h₁,h₂⟩ := (solves ..).mp ha
    obtain ⟨τ,e,g⟩ := w.lift_exists _ _ h₁
    refine ⟨τ,v.ext (by rw [RingHom.comp_assoc,e]) (funext fun i => ?_),g⟩
    change τ (ψ (v.gen i)) = _
    rw [← h, eval₂_comp_left,e,g]
    exact h₂ i
  ext e k := w.ext (by rw [← RingHom.comp_assoc, e, RingHom.comp_assoc]) k


end Relative

/-- Present an algebra relative to an intermediate algebra. -/
lemma relative :
    Can (VIEWER R S φ _v, ER T, INPUT (ψ : S →+* T),
      ALL (χ : R →+* T) (_ : ψ.comp φ = χ), INPUT _w : RingView χ,
        FIND _u : RingView ψ, True) := by
  eff_intro' R S φ v T ψ χ e w
  subst χ
  eff_obtain p h : FIND p : Fin v.n → MvPolynomial (Fin w.n) R,
    ∀ i, MvPolynomial.eval₂ (ψ.comp φ) w.gen (p i) = ψ (v.gen i)
  · eff_search
    · exact Classical.skolem.mp (fun i => w.exists_poly _)
    · eff
    · eff
  eff_use Relative.present v w p h
  · eff_rep
    eff_change getE (AP.mk w.n (Relative.eqns v w p)) ∧ₑ getE w.gen
    unfold Relative.eqns
    eff
  · trivial

end OAI.NumberTheory.Transcendence.Effective.ViewProof
