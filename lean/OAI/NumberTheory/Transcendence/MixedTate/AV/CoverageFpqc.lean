module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageCocycle
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Product
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Flat site lifting

For kernels having special fibers (`FF.Special`), exact left and
middle, and faithfully flat projection, obtain `Extension`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.FF

variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]

section

variable [Module.FaithfullyFlat R B] {X : Scheme.{0}}

private lemma eff : EffectiveEpi (Sp.map (algebraMap R B)) := by
  obtain ⟨_,_⟩ := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr
    (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)
  exact inferInstanceAs (EffectiveEpi (Spec.map (CommRingCat.ofHom (algebraMap R B))))

lemma injective_map :
    Function.Injective (fun x : X.pt R => x.map (algebraMap R B)) := by
  have := eff (R := R) (B := B)
  intro x y h
  exact Scheme.pt.ext ((cancel_epi (Sp.map _)).mp (show _ from congrArg Scheme.pt.hom h))

lemma descend (y : X.pt B)
    (h : y.map (l (R := R)).toRingHom = y.map r.toRingHom) :
    ∃ x, Scheme.pt.map x (algebraMap R B) = y := by
  have := eff (R := R) (B := B)
  refine ⟨⟨EffectiveEpi.desc (Sp.map _) y.hom ?hw⟩, Scheme.pt.ext (EffectiveEpi.fac _ _ ?hw)⟩
  have sq : IsPullback (Sp.map (l (R := R) (B := B)).toRingHom) (Sp.map r.toRingHom)
      (Sp.map (algebraMap R B)) (Sp.map (algebraMap R B)) :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct ..)
  intro Z u v w
  rw [← sq.lift_fst u v w, Category.assoc,
    show Sp.map _ ≫ y.hom = Sp.map _ ≫ y.hom from congrArg Scheme.pt.hom h, sq.lift_snd_assoc]

end

set_option backward.isDefEq.respectTransparency.types false in
lemma liftFF {X Y : Scheme.{0}} (f : Y ⟶ X) [Flat f] [QuasiCompact f] [Surjective f]
    (x : X.pt R) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Module.FaithfullyFlat R B ∧
      ∃ y, f.pt y = x.map (algebraMap R B) := by
  have := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f x.hom)
  let U := (pullback f x.hom).affineCover.finiteSubcover
  let T := Γ(∐ U.X, ⊤)
  let g : Sp T ⟶ pullback f x.hom := (∐ U.X).isoSpec.inv ≫ Sigma.desc U.f
  have : Flat (Sigma.desc U.f) := IsZariskiLocalAtSource.sigmaDesc (fun _ => inferInstance)
  let t : (Sp R).pt T := ⟨g ≫ pullback.snd ..⟩
  let := t.toRingHom.toAlgebra
  have e : Sp.map (algebraMap R T) = g ≫ pullback.snd .. :=
    congrArg Scheme.pt.hom (Sp.pt_toRingHom t)
  refine ⟨T, _, this, ?_, ⟨g ≫ pullback.fst ..⟩, Scheme.pt.ext ?_⟩
  · apply RingHom.faithfullyFlat_algebraMap_iff.mp
    apply (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R T))).mp
    rw [← Sp.map, e]
    exact ⟨inferInstance, inferInstance⟩
  · change (g ≫ _) ≫ _ = Sp.map _ ≫ _
    rw [e, Category.assoc g, Category.assoc g, pullback.condition]

variable {S : Scheme.{0}} (G : AGp S) {H K : AGp S} (s : S.pt R)

section
variable {B' B'' : Type} [CommRing B'] [CommRing B''] [Algebra R B'] [Algebra R B'']

abbrev pts (B : Type) [CommRing B] [Algebra R B] := G.pt (s.map (algebraMap R B))

abbrev push (φ : B →ₐ[R] B') : pts G s B →+ pts G s B' :=
  G.map φ (by rw [Scheme.pt.map_map, φ.comp_algebraMap])

lemma push_push (φ : B →ₐ[R] B') (ψ : B' →ₐ[R] B'') (x : pts G s B) :
    push G s ψ (push G s φ x) = push G s (ψ.comp φ) x :=
  G.map_map ..

variable {G s}

lemma natural_pull (f : G ⟶ H) (φ : B →ₐ[R] B') (x : pts G s B) :
    f.pt _ (push G s φ x) = push H s φ (f.pt _ x) := (f.naturality ..)

end

/-- Vanishing for all FF cocycles at s. -/
def Special : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra R B] [Module.FaithfullyFlat R B]
    (z : pts G s (B ⊗[R] B)),
    push G s p12 z + push G s p23 z = push G s p13 z →
    ∃ b : pts G s B, z = push G s l b - push G s r b

/-- Here: special at all local-ring points. -/
def SpecialLocal : Prop :=
  ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R), Special G s

variable {G}

lemma vector (h : G.IsVector) : Special G s := by
  obtain ⟨ι, _, ⟨c⟩⟩ := h
  intro B _ _ _ z hz
  choose b hb using fun i : ι => add_coboundary (c.pt _ z i) <| by
    have h' := congrArg (fun x => c.pt _ x i) hz
    simpa only [push, map_add, Pi.add_apply, c.naturality] using! h'
  refine ⟨(c.pt _).symm b, (c.pt _).injective (funext fun i => ?_)⟩
  rw [map_sub, Pi.sub_apply]
  unfold push
  rw [c.naturality, c.naturality, AddEquiv.apply_symm_apply]
  exact hb i

lemma torus [IsLocalRing R] (h : G.IsTorus) : Special G s := by
  obtain ⟨ι, _, ⟨c⟩⟩ := h
  intro B _ _ _ z hz
  choose b hb using fun i : ι => mul_coboundary (c.pt _ z i).toMul <| by
    have h' := congrArg (fun x => (c.pt _ x i).toMul) hz
    simp only [map_add, Pi.add_apply, toMul_add, push, c.naturality] at h'
    exact congrArg Units.val h'
  refine ⟨(c.pt _).symm (fun i => .ofMul (b i)), eq_sub_iff_add_eq.mpr
    ((c.pt _).injective (funext fun i => ?_))⟩
  apply Additive.toMul.injective
  unfold push
  rw [map_add, Pi.add_apply, toMul_add, c.naturality, c.naturality, AddEquiv.apply_symm_apply]
  exact Units.ext (hb i)

variable {s}

lemma Special.prod (h : Special G s) (k : Special H s) : Special (G.prod H) s := by
  intro B _ _ _ z hz
  obtain ⟨x,hx⟩ := h B ((G.fst H).pt _ z) (by
    rw [← natural_pull, ← natural_pull, ← map_add, hz, natural_pull])
  obtain ⟨y,hy⟩ := k B ((G.snd H).pt _ z) (by
    rw [← natural_pull, ← natural_pull, ← map_add, hz, natural_pull])
  refine ⟨AGp.pairPt x y, AGp.prod_pt_ext ?_ ?_⟩
  · rw [map_sub, hx, natural_pull, natural_pull, AGp.fst_pairPt]
  · rw [map_sub, hy, natural_pull, natural_pull, AGp.snd_pairPt]

lemma SpecialLocal.vector (h : G.IsVector) : SpecialLocal G :=
  fun _ => FF.vector _ h

lemma SpecialLocal.torus (h : G.IsTorus) : SpecialLocal G :=
  fun _ => FF.torus _ h

lemma SpecialLocal.prod (h : SpecialLocal G) (k : SpecialLocal H) :
    SpecialLocal (G.prod H) := fun _ => (h _).prod (k _)

/-- Exact in left and middle. -/
structure LeftExact (i : G ⟶ H) (p : H ⟶ K) : Prop where
  inj {A : Type} [CommRing A] (s : S.pt A) : Function.Injective (i.pt s)
  exact {A : Type} [CommRing A] (s : S.pt A) : Function.Exact (i.pt s) (p.pt s)

private lemma push_l_r (x : K.pt s) :
    push K s (l (B := B)) (K.map _ rfl x) = push K s r (K.map _ rfl x) := by
  unfold push
  rw [AGp.map_map, AGp.map_map]
  congr 1
  apply AGp.map_congr
  rw [AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]

variable {i : G ⟶ H} {p : H ⟶ K}

lemma lift_of_cover [Module.FaithfullyFlat R B]
    (h : LeftExact i p) (special : Special G s) (x : K.pt s)
    (y : pts H s B) (hy : p.pt _ y = K.map _ rfl x) :
    ∃ y', p.pt s y' = x := by
  obtain ⟨z,hz⟩ := (h.exact _ (push H s l y - push H s r y)).mp (by
    rw [map_sub, natural_pull, natural_pull, hy, push_l_r, sub_self])
  obtain ⟨b,hb⟩ := special B z (by
    have e₁ : (p12 (R := R) (B := B)).comp l = (p13 (R := R) (B := B)).comp l :=
      AlgHom.ext p12_l
    have e₂ : (p12 (R := R) (B := B)).comp r = (p23 (R := R) (B := B)).comp l :=
      AlgHom.ext p12_r
    have e₃ : (p13 (R := R) (B := B)).comp r = (p23 (R := R) (B := B)).comp r :=
      AlgHom.ext p13_r
    apply h.inj
    rw [map_add, natural_pull, natural_pull, natural_pull, hz]
    simp only [map_sub, push_push, e₁, e₂, e₃, sub_add_sub_cancel])
  rw [hb, map_sub, natural_pull, natural_pull] at hz
  let y' := y - i.pt _ b
  have hy' : p.pt _ y' = K.map _ rfl x := by
    unfold y'
    rw [map_sub, hy, (h.exact _ _).mpr ⟨_, rfl⟩, sub_zero]
  have hw : push H s l y' = push H s r y' := by
    unfold y'
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mp hz.symm
  obtain ⟨a,ha⟩ := descend y'.val (R := R) (congrArg AGp.pt.val hw)
  refine ⟨H.mkPt a (injective_map (B := B) (by
    dsimp only
    rw [← Scheme.pt.pt_map, ha, AGp.pt.property])), AGp.pt.ext ?_⟩
  apply injective_map (B := B)
  dsimp only
  rw [← AGp.alg_val, AGp.val_mkPt, ← Scheme.pt.pt_map, ha, AGp.alg_val, hy', AGp.val_map]

lemma LeftExact.surj (h : LeftExact i p) [Flat p.alg.hom] [Surjective p.alg.hom]
    (special : Special G s) :
    Function.Surjective (p.pt s) := by
  intro x
  obtain ⟨B, _, _, _, y, hy⟩ := liftFF p.alg.hom x.val
  refine lift_of_cover (B := B) h special x (H.mkPt y ?_) (AGp.pt.ext ?_)
  · rw [← p.alg.pt_over, hy, Scheme.pt.pt_map, AGp.pt.property]
  · rw [← AGp.alg_val, AGp.val_mkPt, hy, AGp.val_map]

theorem LeftExact.extension (h : LeftExact i p) [Flat p.alg.hom] [Surjective p.alg.hom]
    (special : SpecialLocal G) :
    AGp.Extension i p := ⟨h.inj, h.exact, fun s => h.surj (special s)⟩

end OAI.NumberTheory.Transcendence.FF
