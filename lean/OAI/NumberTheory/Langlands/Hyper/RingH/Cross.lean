module

public import OAI.NumberTheory.Langlands.Hyper.Internal
public import OAI.NumberTheory.Langlands.Hyper.SemiPost
public import OAI.NumberTheory.Langlands.Hyper.Section
public import OAI.NumberTheory.Langlands.Hyper.TrialMap

/-!
# Base and scalar change in hypercohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k K K' : Type} [Field k] [Field K] [Field K']
  {σ : k →+* K} {τ : K →+* K'} {υ : k →+* K'}
  {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {I : GrothendieckTopology D} {O : GrothendieckTopology E}
  {F : D ⥤ C} {G : E ⥤ D}
  {V : CDGA k C} {W : CDGA K D} {Z : CDGA K' E} [CharZero k]

namespace RingH
variable (p : Lifts F I J) (f : CDGA.SHom σ (V.pull F) W)

/-- Map induced by semilinear coefficient map over a functor. -/
def cross : RingH J V →ₛₗ[σ] RingH I W :=
  (semi f).comp (pull p).toLinearMap

lemma cross_apply (x) : cross p f x = semi f (pull p x) := rfl

lemma cross_ofH (x : AbsH J V.coeff) :
    cross p f (ofH x) = ofH (H.semi (atScalars σ) f.toSemi (H.pull p x)) := rfl

lemma cross_linear {W : CDGA k D} (f : CDGA.SHom (.id k) (V.pull F) W) (x) :
    cross p f x = post f.hom (pull p x) := semi_post f _

lemma cross_id {W : CDGA K C} (g : CDGA.SHom σ (V.pull (𝟭 C)) W) (x : RingH J V) :
    cross Lifts.id g x = semi g (show RingH J (V.pull (𝟭 C)) from x) := by
  rw [cross_apply, pull_id]

variable [CharZero K]

lemma cross_one : cross p f 1 = 1 := by rw [cross_apply, map_one, semi_one]

lemma cross_mul (x y) : cross p f (x*y) = cross p f x * cross p f y := by
  rw [cross_apply, map_mul, semi_mul]; rfl

lemma degree_cross : (signed J V).SDegree (signed I W).toGrade 0 (cross p f) :=
  .of_pres fun _ _ hx => (degree_semi f).pres ((pull p).homog hx)

lemma cross_cross [RingHomCompTriple σ τ υ]
    (q : Lifts G O I) (g : CDGA.SHom τ (W.pull G) Z)
    (h : CDGA.SHom υ (V.pull (G ⋙ F)) Z)
    (e : ∀ X x, g.app X (f.app (G.obj X) x) = h.app X x)
    (x) : cross q g (cross p f x) = cross (p.comp q) h x := by
  obtain ⟨x,rfl⟩ := ofH.surjective x
  rw [cross_ofH, cross_ofH, cross_ofH, H.pull_semi, ← H.pull_pull p q x]
  congr 1
  exact H.semi_semi _ _ _ _ _ _ rfl
    (fun _ _ => ULift.ext _ _ RingHomCompTriple.comp_apply.symm)
    (fun X x => (e X x).symm) _

omit [CharZero K] in
lemma Rep.cross {m x y y' z} (hx : Rep x m y) (hz : Rep z m y')
    (e : ∀ X, f.app X (y (F.obj X)) = y' X) : cross p f x = z := by
  obtain ⟨a,ha,ea⟩ := hx.pull p
  obtain ⟨b,rfl,eb⟩ := hz
  rw [cross_apply, ← ha, semi_ofH]
  refine congrArg _ (H.semi_cls _ _ _ _ (zero_add _) fun X t => ?_)
  have e' : t = t.down • (ULift.up 1) := ULift.ext _ _ (mul_one _).symm
  rw [e', LinearMap.map_smulₛₗ, map_smul, map_smul, LinearMap.map_smulₛₗ, ea, e]
  have : (atScalars σ).app X (ULift.up 1) = ULift.up 1 := ULift.ext _ _ (map_one _)
  rw [this, eb]

lemma cross_diagonal (a : InternalAlg V) (b : InternalAlg W)
    (su : Function.Surjective (umap σ))
    (hf : ∀ X, (a.gr (F.obj X)).SDegree (b.gr X) 0 (f.app X))
    {x} (hx : x ∈ a.diagonal J) :
    cross p f x ∈ b.diagonal I := by
  obtain ⟨x,rfl⟩ := ofH.surjective x
  change a.toInternal.Diag x at hx
  rw [cross_ofH]
  change b.toInternal.Diag (H.semi (atScalars σ) f.toSemi (H.pull p x))
  intro t
  obtain ⟨t,rfl⟩ := su t
  rw [(H.degree_semi (atScalars σ) f.toSemi).scale, ← hx.pull p t]
  exact (H.semi_post _ _ _ _ _ rfl (fun X => (hf X).scale t) _).symm

variable {L M : Type} [AddCommGroup L] [Module k L] [AddCommGroup M] [Module K M]
  {T : Trial k C L} {U : Trial K D M}

lemma cross_entry (t : Trial.Map σ (T.pull F) U) (h : T.Good J) (g : U.Good I)
    (a : Cycle (T.A.single 0) V.coeff 1) (b : Cycle (U.A.single 0) W.coeff 1)
    (sq : ∀ X x, b.app X (t.kern.app X x) = f.app X (a.app (F.obj X) x))
    (l) :
    cross p f (ofH (H.post a (h.boundary l).val)) =
      ofH (H.post b (g.boundary (t.lab l)).val) := by
  rw [cross_ofH, H.pull_post, ← t.boundary (h.pull p) g, ← h.pull_boundary p]
  exact congrArg ofH (H.semi_post (atScalars σ) (a.pull F) f.toSemi t.kern b rfl sq _)

variable {K'' : Type} [Field K''] {U' : CDGA K'' C}
  {ρ : k →+* K''} {δ : K'' →+* K'}

lemma cross_square [CharZero K''] [RingHomCompTriple σ τ υ] [RingHomCompTriple ρ δ υ]
    {W' : CDGA K' D} (b : CDGA.SHom τ (W.pull (𝟭 D)) W')
    (a : CDGA.SHom ρ (V.pull (𝟭 C)) U') (g : CDGA.SHom δ (U'.pull F) W')
    (e : ∀ X x, b.app X (f.app X x) = g.app X (a.app (F.obj X) x))
    (x) :
    cross Lifts.id b (cross p f x) = cross p g (cross Lifts.id a x) := by
  let b' : CDGA.SHom τ W W' := b
  exact (cross_cross p f Lifts.id b (b'.comp f) (fun _ _ => rfl) x).trans
    (cross_cross Lifts.id a p g (b'.comp f) (fun X y => (e X y).symm) x).symm

end RingH

lemma RingH.cross_identity (f : CDGA.SHom (.id k) (V.pull (𝟭 C)) V)
    (e : ∀ X x, f.app X x = x) (x : RingH J V) :
    cross Lifts.id f x = x := by
  rw [cross_linear, pull_id]
  obtain ⟨x,rfl⟩ := ofH.surjective x
  refine congrArg ofH (?_ : H.post (show Cycle V.coeff V.coeff 0 from f.hom.cycle) x = _)
  have : (show Cycle V.coeff V.coeff 0 from f.hom.cycle) = .id _ := Cycle.ext e
  rw [this, H.post_id]

end OAI.NumberTheory.Langlands.Hyper
