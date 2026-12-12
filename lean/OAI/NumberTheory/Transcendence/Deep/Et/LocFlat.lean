module

public import OAI.NumberTheory.Transcendence.Deep.Et.Loc
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Flatness of strict localization

Via equational criterion and the direct limit presentation.
-/

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry
noncomputable section

namespace OAI.NumberTheory.Transcendence.OverPoint

variable {X Y : Scheme.{0}} (x : X.GeomPt)

instance {i j : x.Idx} (h : i ≤ j) : Etale (x.basis.trans h) := by
  have : Etale (x.basis.trans h ≫ x.basis.map i) := by
    rw [x.basis.trans_map]
    infer_instance
  exact Etale.of_comp _ (x.basis.map i)

lemma flat_stageMap {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).Flat := by
  have : Flat (Sp.map (x.stageMap i j h)) := by
    rw [spMap_stageMap]
    infer_instance
  exact Flat.SpecMap_iff.mp this


private lemma spread_rel (i : x.Idx) {ι : Type} [Fintype ι]
    (f : ι → x.basis.ring i) (v : ι → x.O)
    (h : ∑ n, x.ofStage i (f n) * v n = 0) :
    ∃ k, ∃ e : i ≤ k, ∃ w : ι → x.basis.ring k,
      (∀ n, x.ofStage k (w n) = v n) ∧
      ∑ n, x.stageMap i k e (f n) * w n = 0 := by
  choose l a ha using fun n => x.exists_ofStage (v n)
  obtain ⟨j, hj⟩ := ((Set.finite_range l).insert i).bddAbove
  have e : i ≤ j := hj (Set.mem_insert _ _)
  have e' (n) : l n ≤ j := hj (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  let b (n) := x.stageMap _ _ (e' n) (a n)
  have hv (n) : x.ofStage j (b n) = v n := by simpa [b] using ha n
  have h' : x.ofStage j (∑ n, x.stageMap _ _ e (f n) * b n) = x.ofStage j 0 := by
    simpa [hv]
  obtain ⟨k, d, hk⟩ := x.ofStage_eq h'
  refine ⟨k, e.trans d, fun n => x.stageMap _ _ d (b n), by simp [hv], ?_⟩
  rw [← x.stageMap_comp]
  simpa using hk

lemma flat_ofStage (i : x.Idx) : (x.ofStage i).Flat := by
  let := (x.ofStage i).toAlgebra
  apply Module.Flat.of_forall_isTrivialRelation
  intro n f v h
  obtain ⟨k, e, w, hv, hw⟩ := x.spread_rel i f v h
  let := (x.stageMap _ _ e).toAlgebra
  obtain ⟨m, a, u, h₁, h₂⟩ :=
    (Module.Flat.iff_forall_isTrivialRelation
      (R := x.basis.ring i) (M := x.basis.ring k)).mp
      (x.flat_stageMap e) (f := f) (x := w) hw
  refine ⟨m, a, fun j => x.ofStage k (u j), fun n => ?_, h₂⟩
  rw [← hv n, h₁, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change x.ofStage k (x.stageMap i k e _ * _) = x.ofStage i (a n j) * _
  rw [map_mul, ofStage_stageMap]

instance (i : x.Idx) : Flat (x.proj i) := Flat.SpecMap_iff.mpr (x.flat_ofStage i)

instance : Flat x.locMap := by
  rw [← x.proj_map Classical.ofNonempty]
  infer_instance

lemma isPullback_ofOs :
    IsPullback (𝟙 _) (Sp.map x.ofOs) x.locMap (X.ptOs x.center).hom := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  exact IsPullback.mk' (by simp [w]) (fun _ _ _ h _ => by simpa using h)
    (fun _ a b e => ⟨a, Category.comp_id _, (cancel_mono (X.ptOs x.center).hom).mp
      (by rw [Category.assoc, w, e])⟩)

lemma faithfullyFlat_ofOs : x.ofOs.FaithfullyFlat := by
  have h : Flat (Sp.map x.ofOs) :=
    MorphismProperty.of_isPullback x.isPullback_ofOs inferInstance
  let := x.ofOs.toAlgebra
  have : Module.Flat (X.Os x.center) x.O := Flat.SpecMap_iff.mp h
  have : IsLocalHom (algebraMap (X.Os x.center) x.O) :=
    inferInstanceAs (IsLocalHom x.ofOs)
  exact Module.FaithfullyFlat.of_flat_of_isLocalHom

lemma ofOs_injective : Function.Injective x.ofOs := x.faithfullyFlat_ofOs.injective

lemma germ_eq_iff (s t : Γ(X, ⊤)) :
    x.germ s = x.germ t ↔ X.germOs ⊤ x.center trivial s = X.germOs ⊤ x.center trivial t := by
  rw [← x.ofOs_injective.eq_iff, x.ofOs_germOs_top, x.ofOs_germOs_top]

lemma ext_germ {s t : Γ(X, ⊤)} (h : ∀ x : X.GeomPt, x.germ s = x.germ t) : s = t := by
  apply X.germOs_ext
  intro y _
  obtain ⟨x, rfl⟩ := center_surjective y
  exact (x.germ_eq_iff ..).mp (h x)

lemma fpqc_ofOs : Flat (Sp.map x.ofOs) ∧ Surjective (Sp.map x.ofOs) :=
  (flat_and_surjective_SpecMap_iff _).mpr x.faithfullyFlat_ofOs

lemma ext_locMap {f g : X ⟶ Y}
    (h : ∀ x : X.GeomPt, x.locMap ≫ f = x.locMap ≫ g) : f = g := by
  apply Scheme.Hom.ext_ptOs
  intro y
  obtain ⟨x, rfl⟩ := center_surjective y
  obtain ⟨_, _⟩ := x.fpqc_ofOs
  have := Flat.epi_of_flat_of_surjective (Sp.map x.ofOs)
  apply Scheme.pt.ext
  have e : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  rw [← cancel_epi (Sp.map x.ofOs), Scheme.pt.hom_pt, Scheme.pt.hom_pt,
    ← Category.assoc, ← Category.assoc, e]
  exact h x

lemma range_locMap :
    Set.range x.locMap = {a | a ⤳ x.center} := by
  have w : Sp.map x.ofOs ≫ (X.ptOs x.center).hom = x.locMap :=
    congrArg Scheme.pt.hom x.ptOs_ofOs
  have := x.fpqc_ofOs.2
  rw [← w]
  change Set.range ((X.ptOs x.center).hom ∘ Sp.map x.ofOs) = _
  rw [Set.range_comp, (Sp.map x.ofOs).surjective.range_eq, Set.image_univ]
  exact Scheme.range_fromSpecStalk

section
variable (f : Y ⟶ X) [StrictUniqueLift f]

lemma exists_lift_strict (y : Y) (h : f y = x.center) :
    ∃ t : x.Lift f, t.up.center = y := by
  obtain ⟨p, hp, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := x.hom) y default h
  obtain ⟨p, rfl⟩ := center_surjective p
  let a := p.hom ≫ pullback.fst f x.hom
  let b := p.hom ≫ pullback.snd f x.hom
  obtain ⟨l, w, e⟩ := StrictUniqueLift.exists_lift f b (isStrictCenter_field _)
    x.hom a (by simp [a, b, pullback.condition])
  refine ⟨⟨l, w⟩, ?_⟩
  change l default = _
  rw [Subsingleton.elim (default : Sp x.Ω) (b default), ← Scheme.Hom.comp_apply, e]
  exact hp

lemma nonempty_lift_strict : Nonempty (x.Lift f) ↔ x.center ∈ Set.range f :=
  ⟨fun ⟨t⟩ => ⟨_, t.apply_center_up⟩, fun ⟨y, hy⟩ =>
    ⟨(x.exists_lift_strict f y hy).choose⟩⟩

end

lemma nonempty_lift_locMap (y : X.GeomPt) :
    Nonempty (y.Lift x.locMap) ↔ y.center ⤳ x.center := by
  rw [nonempty_lift_strict, range_locMap]
  rfl

end OAI.NumberTheory.Transcendence.OverPoint
