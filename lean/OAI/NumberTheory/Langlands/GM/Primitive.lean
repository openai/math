module

public import OAI.NumberTheory.Langlands.GM.Forms
public import OAI.NumberTheory.Langlands.GM.NF
import OAI.NumberTheory.Langlands.GM.Transport
import OAI.NumberTheory.Langlands.GM.FiniteGroup
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-!
# Primitive spaces criterion
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM


open Set Module

variable {k n ι : Type} [Field k] [Fintype n] [DecidableEq n]

section

variable (act : Gl n k → (ι → k) → (ι → k))

/-- Criterion for descent, via a finite subgroup A in G.
`act g v` is used only for `g ∈ G`. -/
def HasPrimitive (B : Subfield k) (G A : Subgroup (Gl n k)) : Prop :=
  ∀ S : Submodule k (ι → k), (∀ g ∈ G, ∀ x ∈ S, act g x ∈ S) → S ≠ ⊥ →
    ∃ (P : Submodule k (ι → k)) (L : Subgroup (Gl n k)),
      L ≤ A ∧
      (∃ x ∈ S, x ∈ P ∧ x ≠ 0) ∧
      StableSpace B P ∧
      (∀ g ∈ L, ∀ x ∈ P, act g x ∈ P) ∧
      (∀ f : Module.End k (ι → k), (∀ g ∈ G, ∀ x, f (act g x) = act g (f x)) →
        ∀ x ∈ P, f x ∈ P) ∧
      ∀ x ∈ P, ∀ y ∈ P,
        y ∈ Submodule.span k ((fun g => act g x) '' G) →
        y ∈ Submodule.span k ((fun g => act g x) '' L)

end

variable {G : Subgroup (Gl n k)}

theorem Model.prod {E : Subfield k} {X Y : FRep k G}
    (hx : Model E X) (hy : Model E Y) : Model E (X.prod Y) := by
  obtain ⟨i,_,_,b,hb⟩ := hx
  obtain ⟨j,_,_,c,hc⟩ := hy
  apply Realizes.model (b := b.prod c)
  intro σ hs x y e
  have t (x) : (X.prod Y).toMatrix (b.prod c) x =
      Matrix.fromBlocks (X.toMatrix b x) 0 0 (Y.toMatrix c x) :=
    LinearMap.toMatrix_prodMap ..
  rw [t,t,← hb _ hs x y e, ← hc _ hs x y e]
  ext (_|_) (_|_) <;> simp

theorem model_all {E : Subfield k}
    (h : ∀ X : FRep k G, X.Algebraic → X.Simple → Model E X)
    {X : FRep k G} (ha : X.Algebraic) (hs : X.Semisimple) :
    Model E X := by
  refine hs.induction (P := fun Y => Y.Algebraic → Model E Y) ?_ ?_ ?_ ha
  · intro X Y e ih hy
    exact (ih (e.algebraic_iff.mpr hy)).iso e
  · intro
    apply Realizes.model (b := Basis.empty (ι := Empty) _)
    intro σ hs x y e; ext i; exact isEmptyElim i
  · intro X Y hx _ ih ha
    have ax := ha.of_injective (X.inl Y) (fun _ _ e => congrArg Prod.fst e)
    have ay := ha.of_injective (X.inr Y) (fun _ _ e => congrArg Prod.snd e)
    exact (h X ax hx).prod (ih ay)

namespace Primitive

variable [Finite ι] {E : Subfield k}

def Defined (E : Subfield k) (R : Representation k G (ι → k)) : Prop :=
  ∀ σ, Fixes E σ → ∀ (x y : G), glCongr σ x.val = y.val →
    ∀ v, σ ∘ R x v = R y (σ ∘ v)

variable {R : Representation k G (ι → k)}

theorem model_sub [IsAlgClosed k] [CharZero k] (d : Defined E R)
    (S : Subrepresentation R) (h : StableSpace E S.toSubmodule) :
    Model E ((FRep.of R).sub S) := by
  let V := (FRep.of R).sub S
  obtain ⟨b,hb⟩ := h.basis
  apply Realizes.model (V := V) (b := b)
  intro σ hs x y e
  ext i j
  have fixe (j) : σ ∘ (b j).val = (b j).val := funext fun a => hs _ (hb j a)
  let c := b.equivFun (V.ρ x (b j))
  have eq : σ ∘ c = b.equivFun (V.ρ y (b j)) := by
    rw [← LinearEquiv.symm_apply_eq, Basis.equivFun_symm_apply]
    have ec (a) : (∑ i, c i * (b i).val a) = R x (b j).val a := by
      have eq := b.equivFun.symm_apply_apply (V.ρ x (b j))
      rw [Basis.equivFun_symm_apply] at eq
      change ∑ i, c i • b i = _ at eq
      have := congrArg (fun v => v.val a) eq
      simp at this
      exact this
    apply Subtype.ext
    change _ = R y (b j).val
    conv_rhs => rw [← fixe j,← d σ hs x y e]
    ext a
    simp [← ec, hs _ (hb _ _)]
  rw [Matrix.map_apply,FRep.toMatrix_apply,FRep.toMatrix_apply,
    LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  simpa [c,Basis.equivFun_apply] using congrFun eq i

private def orbit (R : Representation k G (ι → k)) (v : ι → k) :
    Subrepresentation R :=
  let S := Submodule.span k (range (fun x => R x v))
  ⟨S, fun g _ hx =>
    (show S ≤ Submodule.comap (R g) S from Submodule.span_le.mpr
      (range_subset_iff.mpr <| fun x =>
        show R g (R x v) ∈ S from Submodule.subset_span ⟨g*x,by simp⟩)) hx⟩

omit [Finite ι] in
private theorem orbit_stable (d : Defined E R) (hg : Stable E G)
    {v : ι → k} (hv : ∀ i, v i ∈ E) : StableSpace E (orbit R v).toSubmodule := by
  intro σ hs x hx
  have fix : σ ∘ v = v := funext fun i => hs _ (hv i)
  change x ∈ Submodule.span k (range (fun x => R x v)) at hx
  induction hx using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨y,rfl⟩ := h
    rw [d σ hs y ⟨_, hg _ hs _ y.property⟩ rfl,fix]
    exact Submodule.subset_span (mem_range_self _)
  | zero =>
    simp [Function.comp_def]; exact zero_mem _
  | add _ _ _ _ a b =>
    simp [Function.comp_def]; exact (orbit R v).toSubmodule.add_mem a b
  | smul c _ _ ih =>
    simp [Function.comp_def]; exact (orbit R v).toSubmodule.smul_mem (σ c) ih

variable [IsAlgClosed k] [CharZero k]

/-- It suffices that the cyclic vector cannot be moved inside the cyclic
span by a G-endomorphism without changing its projection. -/
private theorem cyclic (d : Defined E R) (hg : Stable E G)
    (hs : (FRep.of R).Semisimple)
    {X : FRep k G} (hx : X.Simple) (f : (FRep.of R).Hom X)
    {u : ι → k} (hu : ∀ i, u i ∈ E) (hne : f u ≠ 0)
    (h : ∀ e : (FRep.of R).Hom (FRep.of R), e u ∈ orbit R u → f (e u) = f u → e u = u) :
    Model E X := by
  let W := FRep.of R
  let S := orbit R u
  have mem : u ∈ S := Submodule.subset_span ⟨(1 : G),by simp⟩
  let p := f.comp (W.subtype S)
  have surj := hx.surjective (f := p) (fun eq => hne (DFunLike.congr_fun eq ⟨u,mem⟩))
  obtain ⟨q,hq⟩ := (hs.sub S).exists_rightInverse p surj
  let i := (W.subtype S).comp q
  have fixe : i (f u) = u := h (i.comp f) (q (f u)).property (hq _)
  have le : S.toSubmodule ≤ i.toLinearMap.range := by
    refine Submodule.span_le.mpr (range_subset_iff.mpr fun g => ?_)
    refine ⟨X.ρ g (f u),?_⟩
    change i _ = R g u
    rw [i.isIntertwining,fixe]
  refine (model_sub d S (orbit_stable d hg hu)).iso
    ⟨(q.ofBijective ⟨hq.injective,?_⟩).symm⟩
  intro x
  obtain ⟨y,hy⟩ := le x.property
  exact ⟨y,Subtype.ext hy⟩

variable {B : Subfield k} {A : Subgroup (Gl n k)}

private theorem single (he : B ≤ E) (hg : Stable E G)
    (ha : A ≤ G) (hover : ∀ x ∈ A, Over E x)
    (hsplit : ∀ L ≤ A, FiniteSplit E L)
    (d : Defined E R) (hs : (FRep.of R).Semisimple)
    (act : Gl n k → (ι → k) → (ι → k))
    (eq : ∀ (g : G) v, act g.val v = R g v)
    (p : HasPrimitive act B G A)
    {X : FRep k G} (hx : X.Simple) (hi : X.Embeds (FRep.of R)) :
    Model E X := by
  obtain ⟨i,inj⟩ := hi
  obtain ⟨f,hf⟩ := hs.exists_leftInverse i inj
  let S := i.toLinearMap.range
  have preserve : ∀ g ∈ G, ∀ x ∈ S, act g x ∈ S := by
    rintro g gm _ ⟨x,rfl⟩
    exact ⟨_, (i.isIntertwining _ _ ⟨g,gm⟩ x).trans (eq ⟨_,gm⟩ _).symm⟩
  have sne : S ≠ ⊥ := by
    intro e
    have := hx.nontrivial
    obtain ⟨x,xne⟩ := exists_ne (0 : X)
    have xm : i x ∈ S := ⟨x,rfl⟩
    rw [e] at xm
    exact xne (inj (by rw [map_zero]; exact xm))
  obtain ⟨P,L,la,⟨_,⟨x,rfl⟩,xp,xne⟩,st,pl,pe,span⟩ := p S preserve sne
  obtain ⟨v,vp,ve,vne⟩ : ∃ v ∈ P, (∀ a, v a ∈ E) ∧ f v ≠ 0 := by
    by_contra! z
    have fx : f (i x) = 0 :=
      (st.mono he).le_of_rational (LinearMap.ker f.toLinearMap) z xp
    rw [hf x] at fx
    exact xne (by rw [fx,map_zero])
  let j := Subgroup.inclusion (la.trans ha)
  let WL := (FRep.of R).comp j
  let fL : WL.Hom (X.comp j) :=
    ⟨f.toLinearMap,fun g => f.isIntertwining' (j g)⟩
  let T := {x ∈ P | ∀ a, x a ∈ E}
  have tv (g : L) : R (j g) v ∈ T := by
    refine ⟨by rw [← eq]; exact pl _ g.property v vp, fun a => mem_of_fix fun σ s => ?_⟩
    have h := d _ s (j g) (j g) (s.gl (hover _ (la g.property))) v
    rw [show σ ∘ v = v from funext fun a => s _ (ve a)] at h
    exact congrFun h a
  obtain ⟨u,⟨up,ue⟩,une,ui⟩ := hsplit _ la _ _ fL v vne T tv
    ⟨P.zero_mem,fun _ => zero_mem _⟩
    (fun _ a _ b => ⟨P.add_mem a.1 b.1,fun _ => add_mem (a.2 _) (b.2 _)⟩)
    (fun _ a _ b => ⟨P.smul_mem _ b.1,fun _ => mul_mem a (b.2 _)⟩)
  apply cyclic d hg hs hx f ue une
  intro e ho fe
  have ep : e u ∈ P := pe e.toLinearMap (by
    intro g gm x
    let g' : G := ⟨_,gm⟩
    change e (act g'.val x) = act g'.val (e x)
    rw [eq,eq]
    exact e.isIntertwining _ _ g' x) _ up
  have es : e u ∈ Submodule.span k ((fun g => act g u) '' L) := by
    apply span _ up _ ep
    refine Submodule.span_mono (show range (fun g => R g u) ⊆ _ from ?_) ho
    exact range_subset_iff.mpr fun g => ⟨_,g.property,eq g u⟩
  refine ui ?_ (Submodule.subset_span ⟨1,?_⟩) fe
  · refine Submodule.span_mono ?_ es
    exact image_subset_iff.mpr fun g gm =>
      ⟨⟨_,gm⟩,(eq (j ⟨_,gm⟩) u).symm⟩
  · change WL.ρ 1 u = u
    rw [map_one]; rfl

theorem split (hb : NF B) (hg : Stable B G)
    (ha : A ≤ G) (fin : Finite A) (hover : ∀ x ∈ A, Over B x) :
    ∃ E, NF E ∧ B ≤ E ∧
      ∀ {ι : Type} [Finite ι] {R : Representation k G (ι → k)},
      Defined B R → (FRep.of R).Semisimple →
      ∀ act, (∀ (g : G) v, act g.val v = R g v) → HasPrimitive act B G A →
      ∀ {X : FRep k G}, X.Simple → X.Embeds (FRep.of R) →
      Model E X := by
  have af : (A : Set (Gl n k)).Finite := fin
  have lf : (Iic A).Finite :=
    (af.powerset.preimage SetLike.coe_injective.injOn).subset (fun _ h => h)
  have := lf.to_subtype
  obtain ⟨E,ef,split⟩ := NF.collect (fun L : Iic A => fun E : Subfield k => FiniteSplit E L.val)
    (fun L => by
      have : Finite L.val := af.subset L.property
      exact exists_finiteSplit ..)
  refine ⟨_,hb.sup ef,le_sup_left,?_⟩
  intro ι _ R d hs
  refine single le_sup_left (hg.mono le_sup_left) ha
    (fun x xm => (hover x xm).mono le_sup_left) ?_ (fun σ s => d σ (s.mono le_sup_left)) hs
  intro L le
  obtain ⟨_,lt,_,p⟩ := split ⟨L,le⟩
  exact p.mono (lt.trans le_sup_right)

end Primitive

end OAI.NumberTheory.Langlands.GM
