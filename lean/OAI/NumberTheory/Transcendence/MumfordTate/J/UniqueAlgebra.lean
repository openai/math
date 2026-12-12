module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueDefs
import OAI.NumberTheory.Transcendence.MumfordTate.J.HodgeGeo
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverIncidence
import OAI.NumberTheory.Transcendence.Groups.RSys.Kernel
import OAI.NumberTheory.Transcendence.Groups.Group.Descent
import OAI.NumberTheory.Transcendence.Groups.Group.Rational

/-! # Algebra of covers

API for `RationalCover`, `IsMaxCover`.
We work with arbitrary linear algebraic groups over ℚ,
via their ℂ-points.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

structure QConnected (G : Subgroup (GL n ℂ)) : Prop where
  closed : ZClosed (SetLike.coe G)
  defined : DefinedOver ℚ (SetLike.coe G)
  connected : ZConnected (SetLike.coe G)

/-- A surjection of connected groups over ℚ. -/
structure QSurjection (p : H →* G) : Prop where
  source : QConnected H
  regular : Regular p
  rational : RationalOn ℚ (fun x => (p x).val)
  surjective : Surjective p

variable {p : H →* G}

namespace QSurjection

lemma range_eq (h : QSurjection p) : (G.subtype.comp p).range = G := by
  rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr h.surjective,
    ← MonoidHom.range_eq_map, Subgroup.range_subtype]

lemma from_range (hd : QConnected H) (q : H →* GL n ℂ)
    (hr : Regular q) (hq : RationalOn ℚ q) :
    QSurjection q.rangeRestrict :=
  ⟨hd, hr.subtype_mk _, hq, q.rangeRestrict_surjective⟩

lemma target (h : QSurjection p) : QConnected G := by
  rw [← h.range_eq]
  have hr : Regular (G.subtype.comp p) := h.regular.subtype_val
  have hq : RationalOn ℚ (G.subtype.comp p) := h.rational
  exact ⟨hr.zClosed_range_subgroup h.source.closed, hq.definedOver_range h.source.defined,
    by simpa only [Set.image_univ] using! h.source.connected.univ_subgroup.image hr⟩

lemma comp {f : G →* G'} (hf : QSurjection f) (h : QSurjection p) :
    QSurjection (f.comp p) :=
  ⟨h.source, hf.regular.comp h.regular, hf.rational.comp h.rational,
    hf.surjective.comp h.surjective⟩

lemma cover (h : QSurjection p) (hf : (SetLike.coe p.ker).Finite) : RationalCover p where
  closed := h.source.closed
  connected := h.source.connected
  defined := h.source.defined
  regular := h.regular
  rational := h.rational
  surjective := h.surjective
  finite := hf

lemma identity (h : QConnected G) : QSurjection (.id G) :=
  ⟨h, regular_id', fun _ _ _ _ _ => rfl, fun x => ⟨x,rfl⟩⟩

lemma factor {p' : H →* G'} (h : QSurjection p) (h' : QSurjection p')
    (hle : p.ker ≤ p'.ker) :
    ∃ f : G →* G', QSurjection f ∧ ∀ x, f (p x) = p' x := by
  have := h.source.closed.affine_subgroup
  have := h.target.closed.affine_subgroup
  have := h'.target.closed.affine_subgroup
  obtain ⟨f,hf,e⟩ := h.regular.exists_factor h.surjective h'.regular hle
  subst p'
  refine ⟨f, ⟨h.target, hf, RationalOn.of_comp_surjective h'.rational
    h.source.defined h.rational h.surjective, ?_⟩, fun _ => rfl⟩
  intro y
  obtain ⟨x,e⟩ := h'.surjective y
  exact ⟨p x,e⟩

end QSurjection

namespace RationalCover

lemma surjection (h : RationalCover p) : QSurjection p :=
  ⟨⟨h.closed, h.defined, h.connected⟩, h.regular, h.rational, h.surjective⟩

lemma comp {f : G →* G'} (hf : RationalCover f) (h : RationalCover p) :
    RationalCover (f.comp p) :=
  (hf.surjection.comp h.surjection).cover
    (finite_ker_comp h.surjective hf.finite h.finite)

lemma identity (h : QConnected G) : RationalCover (.id G) :=
  (QSurjection.identity h).cover (by simp)

lemma ext_hom (h : RationalCover p) (hc : QConnected H')
    {f g : H' →* H} (hf : Regular f) (hg : Regular g)
    (he : ∀ x, p (f x) = p (g x)) (x) : f x = g x :=
  congrFun (eq_of_same_lift p h.finite hc.connected.univ_subgroup hf hg he 1 (by simp)) x

lemma central (h : RationalCover p) {z} (hz : z ∈ p.ker) (y) : Commute z y := by
  have he : p z = 1 := hz
  have hh := eq_of_same_lift p h.finite h.connected.univ_subgroup
    (regular_const.mul regular_id' : Regular (fun y => z * y))
    (regular_id'.mul regular_const : Regular (fun y => y * z))
    (by simp [he]) 1 (by simp)
  exact congrFun hh y

lemma iso {p' : H' →* G} (h : RationalCover p) (h' : RationalCover p')
    (f : ∃ f : H →* H', QSurjection f ∧ ∀ x, p' (f x) = p x)
    (g : ∃ g : H' →* H, QSurjection g ∧ ∀ x, p (g x) = p' x) :
    ∃! e, IsCoverIso p p' e := by
  obtain ⟨f,hf,ef⟩ := f
  obtain ⟨g,hg,eg⟩ := g
  let e : H ≃* H' := {
    f with
    invFun := g
    left_inv := h.ext_hom hf.source (hg.comp hf).regular
      (QSurjection.identity hf.source).regular (fun x => (eg _).trans (ef x))
    right_inv := h'.ext_hom hg.source (hf.comp hg).regular
      (QSurjection.identity hg.source).regular (fun x => (ef _).trans (eg x))
  }
  refine ⟨e, ⟨hf.regular, hf.rational, hg.regular, hg.rational, ef⟩, ?_⟩
  intro e' he
  exact DFunLike.ext _ _ (h'.ext_hom hf.source (f := e'.toMonoidHom) he.regular hf.regular
    (fun x => (he.over x).trans (ef x).symm))

end RationalCover

/-! ## Universal property

Some short overlap here with internal steps of PiOne.Proof;
here giving public APIs. -/

variable {μ : ℂˣ → GL n ℂ} {π : H →* GL n ℂ} {p' : H' →* G}

lemma HodgeCover.descend (h : HodgeCover G μ π) :
    ∃ p : H →* G, G.subtype.comp p = π :=
  ⟨π.codRestrict G (fun x => h.surjects ▸ ⟨x,rfl⟩),rfl⟩

lemma RationalCover.hodge (h : RationalCover p) (hl : Root.Lifts p μ) :
    HodgeCover G μ (G.subtype.comp p) where
  source := h.closed
  source_rat := h.defined
  connected := h.connected
  regular := h.regular.subtype_val
  rational := h.rational
  surjects := h.surjection.range_eq
  ker_finite := Set.Finite.subset h.finite (fun _ hz => Subtype.ext hz)
  central _ hz := h.central (Subtype.ext hz)
  lifts := hl

namespace IsMaxCover

lemma maximal (h : IsMaxCover p μ) : MaxHodgeCover G μ (G.subtype.comp p) := h

lemma cover (h : IsMaxCover p μ) : RationalCover p where
  closed := h.maximal.source
  defined := h.maximal.source_rat
  connected := h.maximal.connected
  regular := h.maximal.regular.subtype_mk _
  rational := h.maximal.rational
  surjective y := by
    obtain ⟨x,e⟩ : y.val ∈ (G.subtype.comp p).range := h.maximal.surjects.symm ▸ y.prop
    exact ⟨x, Subtype.ext e⟩
  finite := h.maximal.ker_finite.subset (fun _ hz => congrArg Subtype.val hz)

lemma lifts (h : IsMaxCover p μ) : Root.Lifts p μ := h.maximal.lifts

lemma dominates (h : IsMaxCover p μ) (h' : RationalCover p') (hl : Root.Lifts p' μ) :
    ∃ f : H →* H', QSurjection f ∧ ∀ x, p' (f x) = p x := by
  obtain ⟨f,hf,hq,hs,e,-⟩ := h.maximal.dominates _ (h'.hodge hl)
  exact ⟨f, ⟨h.cover.surjection.source,hf,hq,hs⟩, fun x => Subtype.ext (e x)⟩

lemma unique (h : IsMaxCover p μ) (h' : IsMaxCover p' μ) :
    ∃! e, IsCoverIso p p' e :=
  h.cover.iso h'.cover (h.dominates h'.cover h'.lifts) (h'.dominates h.cover h.lifts)

lemma injective (h : IsMaxCover p μ) {e : H' →* H}
    (he : RationalCover e) (hl : Root.Lifts (p.comp e) μ) : Injective e := by
  obtain ⟨f,hf,ef⟩ := h.dominates (h.cover.comp he) hl
  have hleft (x) : e (f x) = x :=
    h.cover.ext_hom hf.source (he.surjection.comp hf).regular
      (QSurjection.identity hf.source).regular ef x
  intro x y
  obtain ⟨x,rfl⟩ := hf.surjective x
  obtain ⟨y,rfl⟩ := hf.surjective y
  rw [hleft, hleft]
  exact congrArg f

lemma transfer (h : IsMaxCover p μ) (h' : RationalCover p')
    {e} (he : IsCoverIso p p' e) : IsMaxCover p' μ := by
  have hl : Root.Lifts p' μ := by
    obtain ⟨ν,hν,eν⟩ := h.lifts
    exact ⟨e.toMonoidHom.comp ν, he.regular.comp hν, fun t =>
      (congrArg Subtype.val (he.over _)).trans (eν t)⟩
  refine (h'.hodge hl).maximal_of_exists ?_
  intro _ _ _ _ q hq
  obtain ⟨f,hf,-,-,ef,-⟩ := h.maximal.dominates q hq
  exact ⟨f.comp e.symm.toMonoidHom, hf.comp he.regular_symm, fun y =>
    (ef _).trans (congrArg Subtype.val ((he.over _).symm.trans (congrArg _ (e.apply_symm_apply y))))⟩

end IsMaxCover

/-! ## Conjugacy invariance -/

lemma HodgeCover.of_conjugate (h : HodgeCover G μ π)
    {ν : ℂˣ → GL n ℂ} {g} (hg : g ∈ G)
    (he : ∀ t, ν t = g * μ t * g⁻¹) :
    HodgeCover G ν π :=
  { h with
    lifts := by
      obtain ⟨x,rfl⟩ : g ∈ π.range := h.surjects.symm ▸ hg
      obtain ⟨f,hf,ef⟩ := h.lifts
      exact ⟨(MulAut.conj x).toMonoidHom.comp f, (regular_const.mul hf).mul regular_const,
        fun t => by simp [he, ef]⟩ }

lemma MaxHodgeCover.of_conjugate (h : MaxHodgeCover G μ π)
    {ν : ℂˣ → GL n ℂ} {g} (hg : g ∈ G)
    (he : ∀ t, ν t = g * μ t * g⁻¹) :
    MaxHodgeCover G ν π where
  toHodgeCover := h.toHodgeCover.of_conjugate hg he
  dominates q hq :=
    h.dominates q (hq.of_conjugate (G.inv_mem hg) (by simp [he, mul_assoc]))

end OAI.NumberTheory.Transcendence.MumfordTate.J
