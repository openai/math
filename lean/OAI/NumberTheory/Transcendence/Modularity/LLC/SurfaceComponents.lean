module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.SurfaceNormalization

/-! # Components and extension -/

public section

open CategoryTheory Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Surface

variable {X Y : Scheme.{0}}

lemma IsNormal.restrict (n : IsNormal X) (i : Y ⟶ X) [IsOpenImmersion i] : IsNormal Y :=
  fun y => (normal_iff i y).mp (n _)

lemma IsNormal.integral (n : IsNormal X) [IrreducibleSpace X] :
    AlgebraicGeometry.IsIntegral X := by
  have (x : X) : _root_.IsReduced (X.presheaf.stalk x) := by
    have := (n x).1
    exact inferInstanceAs (_root_.IsReduced (X.Os x))
  have := isReduced_of_isReduced_stalk X
  exact isIntegral_of_irreducibleSpace_of_isReduced X

lemma exists_components [IsLocallyNoetherian X] (n : IsNormal X) :
    ∃ U : {x : X // IsMax x} → X.Opens, IsIso (Sigma.desc (fun x => (U x).ι)) ∧
    (∀ x, AlgebraicGeometry.IsIntegral (U x).toScheme) ∧
    (∀ x, IsClosedImmersion (U x).ι) ∧ (∀ x, x.val ∈ U x) := by
  let I := {x : X // IsMax x}
  let U (x : I) : X.Opens := ⟨closure {x.val}, (Scheme.isClopen_component
    (fun y => (n y).1) (Scheme.component_iff.mpr ⟨_, x.property, rfl⟩)).isOpen⟩
  refine ⟨U, (Cofan.nonempty_isColimit_iff_isIso_sigmaDesc
    (Cofan.mk X (fun x => (U x).ι))).mp ?_, ?_, ?_, fun x => subset_closure rfl⟩
  · apply nonempty_isColimit_cofanMk_of
    · simp only [Scheme.Opens.opensRange_ι]
      refine top_unique fun x _ => ?_
      obtain ⟨y, h, m⟩ := exists_max x
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨y,m⟩, specializes_iff_mem_closure.mp h⟩
    · simp only [Scheme.Opens.opensRange_ι]
      intro x y hne W hx hy z hz
      have zx : z ≤ x.val := specializes_iff_mem_closure.mpr (hx hz)
      have zy : z ≤ y.val := specializes_iff_mem_closure.mpr (hy hz)
      have := (n z).1
      exact (hne (Subtype.ext (max_eq x.property (Scheme.le_max_of_ge zx zy y.property)))).elim
  · intro x
    have : IrreducibleSpace ↥(U x).toScheme :=
      Subtype.irreducibleSpace isIrreducible_singleton.closure
    exact (n.restrict (U x).ι).integral
  · intro x
    apply IsClosedImmersion.of_isPreimmersion
    rw [Scheme.Opens.range_ι]
    exact isClosed_closure

private lemma llp (n : IsNormal X) (U : X.Opens) [AlgebraicGeometry.IsIntegral U.toScheme]
    (x : X) (m : IsMax x) (hx : x ∈ U) :
    ∃ p : U.toScheme.pt (X.residueField x), U.ι.pt p = X.ptRes x ∧ IntegralLLP p.hom := by
  let p := (X.ptRes x).restrict U (by simpa using hx)
  have e : U.ι.pt p = X.ptRes x := Scheme.pt.pt_restrict ..
  have z : U.ι p.support = x := by rw [← Scheme.pt.support_pt, e]; simp
  have gen := max_generic (max_of_inj U.ι (show IsMax (U.ι p.support) by rwa [z]))
  refine ⟨p, e, generic_llp (n.restrict U.ι) p gen ?_⟩
  rw [gen] at z
  have h := (Scheme.pt.evalOs'_pt U.ι p _ _ gen z).symm
  simp [e] at h
  intro a
  obtain ⟨b, hb⟩ := X.res_surjective x a
  rw [← h] at hb
  exact ⟨_,hb⟩

/-- Extend rational maps that generically lie over a finite morphism. -/
lemma lift {S : Scheme.{0}} [IsLocallyNoetherian X] (n : IsNormal X)
    (f : X ⟶ S) (g : Y ⟶ S) [IsFinite g]
    (F : ∀ x, IsMax x → Y.pt (X.residueField x))
    (h : ∀ x hx, g.pt (F x hx) = f.pt (X.ptRes x)) :
    ∃ a : X ⟶ Y, a ≫ g = f ∧ ∀ x hx, a.pt (X.ptRes x) = F x hx := by
  obtain ⟨U, _, _, -, mem⟩ := exists_components n
  choose p e hp using fun x => llp n (U x) x.val x.property (mem x)
  choose r top bot using fun x => (hp x).lift
    (show (F x.val x.property).hom ≫ g = (p x).hom ≫ (U x).ι ≫ f by
      rw [← Category.assoc]
      exact congrArg Scheme.pt.hom (by rw [h, ← e x] :
        g.pt (F x.val x.property) = f.pt ((U x).ι.pt (p x))))
  let u := Sigma.desc fun x => (U x).ι
  let a := inv u ≫ Sigma.desc r
  have eq : u ≫ a = Sigma.desc r := IsIso.hom_inv_id_assoc ..
  refine ⟨a, ?_, fun x hx => ?_⟩
  · rw [← cancel_epi u, ← Category.assoc, eq]
    refine Sigma.hom_ext _ _ fun x => ?_
    unfold u
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc_assoc, bot]
  · let t : {x : X // IsMax x} := ⟨x,hx⟩
    have et := (congrArg (Sigma.ι _ t ≫ ·) eq)
    rw [← e t]
    unfold u at et
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc] at et
    apply Scheme.pt.ext
    change ((p t).hom ≫ (U t).ι) ≫ a = (F t.val t.property).hom
    rw [Category.assoc, et, top]

lemma finite_max [AlgebraicGeometry.IsNoetherian X] : Finite {x : X // IsMax x} := by
  change Set.Finite {x : X | IsMax x}
  exact (genericPoints.finite TopologicalSpace.NoetherianSpace.finite_irreducibleComponents).subset
    (fun _ hx => Scheme.isMax_iff_generic.mp hx)

end OAI.NumberTheory.Transcendence.Modularity.LLC.Surface
