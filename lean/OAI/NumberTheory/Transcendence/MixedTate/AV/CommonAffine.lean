module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Forget
public import OAI.NumberTheory.Transcendence.Geo.Proj.CommonAffine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Topology.Baire.Lemmas
import OAI.NumberTheory.Transcendence.Geo.Point.Section

/-! # Common affine neighborhoods on algebraic groups

Includes `ratTranslation` for algebraic groups over rings.
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

theorem AlgebraicGeometry.Scheme.exists_dense_affine (X : Scheme) [NoetherianSpace X] :
    ∃ U : X.Opens, IsAffineOpen U ∧ Dense (U : Set X) := by
  obtain ⟨U, ha, hm⟩ := exists_maximal_of_wellFoundedGT
    (fun U : X.Opens => IsAffineOpen U) ⟨⊥, isAffineOpen_bot _⟩
  refine ⟨U, ha, dense_iff_inter_open.mpr ?_⟩
  rintro S hS ⟨x, hx⟩
  by_contra hn
  obtain ⟨V, hv, hxv, hvs⟩ := exists_isAffineOpen_mem_and_subset
    (show x ∈ (⟨S, hS⟩ : X.Opens) from hx)
  have disj : Disjoint U V := disjoint_iff_inf_le.mpr
    fun _ h => (hn ⟨_, hvs h.2, h.1⟩).elim
  have sub := hm (ha.sup_of_disjoint hv disj) le_sup_left
  exact hn ⟨x, hx, sub (Or.inr hxv)⟩

namespace OAI.NumberTheory.Transcendence.AGp

section Translation

variable {R : Type} [CommRing R] (G : AGp (Sp R))
  {A : Type} [CommRing A] {s : (Sp R).pt A}

/-- Translation on G by a rational point. -/
def ratTranslation (a : G.ratPt) : G.alg ⟶ G.alg :=
  G.ofPt (fun x => (G.rawEquiv _).symm x + G.ratMap _ a)
    (fun _ _ => by rw [map_add, map_ratMap, symm_rawEquiv_map])

@[simp] lemma act_ratTranslation (a : G.ratPt) (x : G.pt s) :
    G.act G (G.ratTranslation a) s x = x + G.ratMap s a := by
  rw [ratTranslation, act, run_ofPt, Equiv.symm_apply_apply]

lemma pt_ratTranslation (a : G.ratPt) (x : G.pt s) :
    (G.ratTranslation a).hom.pt x.val = (x + G.ratMap s a).val := by
  rw [← act_val, act_ratTranslation]

lemma ratTranslation_support (a : G.ratPt) [IsLocalRing A] (x : G.pt s) :
    (G.ratTranslation a).hom x.val.support = (x + G.ratMap s a).val.support := by
  rw [← Scheme.pt.support_pt, pt_ratTranslation]

lemma ratTranslation_zero : G.ratTranslation 0 = 𝟙 _ := by
  apply G.act_ext G
  intros
  simp

lemma ratTranslation_add (a b : G.ratPt) :
    G.ratTranslation (a + b) = G.ratTranslation a ≫ G.ratTranslation b := by
  apply G.act_ext G
  intros
  simp [add_assoc]

instance (a : G.ratPt) : IsIso (G.ratTranslation a) :=
  ⟨G.ratTranslation (-a),
    by rw [← ratTranslation_add, add_neg_cancel, ratTranslation_zero],
    by rw [← ratTranslation_add, neg_add_cancel, ratTranslation_zero]⟩

end Translation

variable {k : Type} [Field k] (G : AGp (Sp k))

theorem noetherianSpace : NoetherianSpace G.alg.X := by
  have : IsNoetherian G.alg.X :=
    { LocallyOfFiniteType.isLocallyNoetherian G.alg.π,
      QuasiCompact.compactSpace_of_compactSpace G.alg.π with }
  infer_instance

variable [IsAlgClosed k]

lemma exists_rat_mem {Z : Set G.alg.X} (h : Z.Nonempty) (hc : IsLocallyClosed Z) :
    ∃ a : G.ratPt, a.val.support ∈ Z :=
  SFT.exists_ratPt_mem h hc

lemma exists_specializes_rat (x : G.alg.X) : ∃ a : G.ratPt, x ⤳ a.val.support := by
  simp only [specializes_iff_mem_closure]
  exact G.exists_rat_mem (Set.singleton_nonempty x).closure isClosed_closure.isLocallyClosed

/-- Translate a finite set into a dense open. -/
theorem move_to_dense (U : G.alg.X.Opens) (h : Dense (U : Set G.alg.X))
    (s : Finset G.alg.X) :
    ∃ a, ∀ x ∈ s, (G.ratTranslation a).hom x ∈ U := by
  choose b hb using G.exists_specializes_rat
  let V (x : s) := (G.ratTranslation (b x)).hom ⁻¹ᵁ U
  let T := ⋂ x, (V x : Set G.alg.X)
  have op : IsOpen T := isOpen_iInter_of_finite fun x => (V x).isOpen
  have dens (x : s) : Dense (V x : Set G.alg.X) :=
    h.preimage (G.ratTranslation (b x)).hom.isOpenEmbedding.isOpenMap
  have d : Dense T := by
    rw [show T = ⋂ x, (V x : Set G.alg.X) from rfl, ← Set.sInter_range]
    apply (Set.finite_range _).dense_sInter
    · rintro _ ⟨x, rfl⟩
      exact (V x).isOpen
    · rintro _ ⟨x, rfl⟩
      exact dens x
  have : Nonempty G.alg.X := ⟨(0 : G.ratPt).val.support⟩
  obtain ⟨a, ha⟩ := G.exists_rat_mem d.nonempty op.isLocallyClosed
  refine ⟨a, fun x hx => ((hb x).map (G.ratTranslation a).hom.continuous).mem_open U.isOpen ?_⟩
  have e : (G.ratTranslation (b x)).hom a.val.support ∈ U :=
    Set.mem_iInter.mp ha ⟨x, hx⟩
  rw [ratTranslation_support, ratMap_id] at e ⊢
  rwa [add_comm]

/-- Algebraic groups over an algebraically closed field have property AF. -/
theorem commonAffine : G.alg.X.CommonAffine := by
  have := G.noetherianSpace
  obtain ⟨U, hu, d⟩ := G.alg.X.exists_dense_affine
  intro s
  obtain ⟨a, ha⟩ := G.move_to_dense U d s
  exact ⟨_, hu.preimage_of_isIso (G.ratTranslation a).hom, fun x hx => ha x hx⟩

end OAI.NumberTheory.Transcendence.AGp
