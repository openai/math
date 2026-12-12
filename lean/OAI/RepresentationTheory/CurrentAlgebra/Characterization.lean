import OAI.RepresentationTheory.CurrentAlgebra.AdjointSummand
import OAI.RepresentationTheory.CurrentAlgebra.TwoForms
import OAI.RepresentationTheory.Graded.PhasedWords

/-!
Adjoint cocycles and a nonzero Massey product constrain the bracket relations and characterize the
classical jet model.
-/

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

theorem iteratedBracket_bracket (n : ℕ) (t : Fin (n+1) → TracelessMatrix) :
    (iteratedBracket n t).val = Geometry.ExoticSphere.JetBounds.bracket n t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedBracket, bracket_val, ih]
    rfl

private theorem iteratedBracket_sum (n : ℕ) (z : (Fin (n+1) → TracelessMatrix) →₀ ℂ) :
    (Finsupp.linearCombination ℂ (iteratedBracket n) z).val =
      z.sum (fun t a => a • Geometry.ExoticSphere.JetBounds.bracket n t) := by
  rw [Finsupp.linearCombination_apply]
  change traceless.subtype (∑ t ∈ z.support, z t • iteratedBracket n t) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun t _ => by
    rw [map_smul]
    exact congrArg (fun x => z t • x) (iteratedBracket_bracket n t)

theorem loop_relations : Geometry.ExoticSphere.JetBounds.currentRelations = currentRelations := by
  funext n
  refine Set.ext fun z => ?_
  change _ ↔ Finsupp.linearCombination ℂ (iteratedBracket (n+1)) z = 0
  erw [Subtype.ext_iff, iteratedBracket_sum]
  rfl

theorem loop_model : model Geometry.ExoticSphere.JetBounds.currentRelations = currentCoordinates :=
  loop_relations.symm ▸ model_loop

theorem admissible_currentRelations :
    SaturatedRelations Geometry.ExoticSphere.JetBounds.currentRelations :=
  loop_relations.symm ▸ saturatedRelations_loop

theorem ce_surj {N K : Type} [Group N] [Group K] {R : DilationGroup N} {S : DilationGroup K}
    {p : N →* K} (h : R.DilationMap S p) (surj : Function.Surjective h.reg.pull) :
    Function.Surjective (ceMap h) := by
  have top : (⊤ : Subalgebra ℂ (CE R)) ≤ (ceMap h).range := by
    rw [← R.tau_gen True]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨f, rfl⟩
    obtain ⟨g, rfl⟩ := surj f
    exact ⟨_, ceMap_tau h g⟩
  exact fun y => top (show y ∈ (⊤ : Subalgebra ℂ (CE R)) from trivial)

theorem currentCoordinates_ce_bij : Function.Bijective (ceMap currentCoordinates_arrow) :=
  ⟨separatesPrimitives_jet.ce_inj currentCoordinates_arrow
      (s := equivariantCoordinates_currentCoordinates.generators) (fun _ => rfl),
    ce_surj currentCoordinates_arrow currentCoordinates_bij.2⟩

private theorem exists_jet_equivalence {O : CoordinateRing FreeGroupOnNonzeroMatrices}
    (k : EquivariantCoordinates O) (e : O = currentCoordinates) :
    ∃ h : k.joint.Maps GL2Jet.split.reductiveAction jet (.id _),
      Function.Bijective h.dilationGroup.reg.pull ∧ Function.Bijective (ceMap h.dilationGroup) := by
  subst O
  exact ⟨currentCoordinates_joint, currentCoordinates_bij, currentCoordinates_ce_bij⟩

theorem loop_joint :
    (equivariantCoordinates_model Geometry.ExoticSphere.JetBounds.currentRelations).joint.Maps
      GL2Jet.split.reductiveAction jet (.id _) :=
  (exists_jet_equivalence (equivariantCoordinates_model _) loop_model).choose

theorem loop_ce_bij : Function.Bijective (ceMap loop_joint.dilationGroup) :=
  (exists_jet_equivalence (equivariantCoordinates_model _) loop_model).choose_spec.2

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI.RepresentationTheory.CurrentAlgebra

noncomputable section

open scoped Classical TensorProduct
open Module

open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

namespace EquivariantCoordinates

variable {O P : CoordinateRing FreeGroupOnNonzeroMatrices} (s : EquivariantCoordinates O)
  (t : EquivariantCoordinates P) {m : ℕ}

/-- No second cohomology on adjoint. -/
def AdjointExact : Prop :=
  ∀ m, 1 < m → ∀ l : TracelessMatrix →ₗ[ℂ] CE s.dilationGroup, adj.Intertwines s.formAction l →
    (∀ v, l v ∈ Cycles s.dilationGroup 2 m) → ∀ v, l v ∈ Boundaries s.dilationGroup 2 m

/-- Nonzero second cohomology in weight three. -/
def NonzeroWeightThree : Prop := ¬ Cycles s.dilationGroup 2 3 ≤ Boundaries s.dilationGroup 2 3

abbrev freeProjection :
    equivariantCoordinates_free.dilationGroup.DilationMap s.dilationGroup (.id _) := s.free_arrow

abbrev extend : CE s.dilationGroup →ₗ[ℂ] CE equivariantCoordinates_free.dilationGroup :=
  (ceMap s.freeProjection).toLinearMap

theorem extend_maps : s.formAction.Intertwines equivariantCoordinates_free.formAction s.extend := by
  have j : equivariantCoordinates_free.joint.Maps s.joint (.id _) (.id _) :=
    ⟨s.freeProjection, IsRegular.id, fun _ _ => rfl⟩
  exact j.formMap id

theorem extend_inj : Function.Injective s.extend :=
  s.separatesPrimitives.ce_inj s.freeProjection (equivariantCoordinates_free.pushforward_run s
      s.le_free)

theorem extend_cd (x : CE s.dilationGroup) :
    s.extend (cd s.dilationGroup x) = cd equivariantCoordinates_free.dilationGroup (s.extend x) :=
  (s.freeProjection.dmap id).d x

theorem extend_mul (x y : CE s.dilationGroup) :
    s.extend (x*y) = s.extend x * s.extend y :=
  map_mul (ceMap s.freeProjection) x y

def linearForms (m : ℕ) := (Component s.dilationGroup True 1 m).map s.extend

def extendedBoundaries (m : ℕ) := (Boundaries s.dilationGroup 2 m).map s.extend

def extendedCycles (m : ℕ) := (Cycles s.dilationGroup 2 m).map s.extend

theorem relations_linearForms (n : ℕ) (z : (Fin (n+2) → TracelessMatrix) →₀ ℂ) :
    z ∈ s.relations n ↔
      ∀ x ∈ s.linearForms (n+2), evalForm [equivariantCoordinates_free.generators.bracketSum
          (n+1) z] x = 0 := by
  have val (f : s.dilationGroup.O) :
      evalForm [equivariantCoordinates_free.generators.bracketSum (n+1) z] (s.extend (s.dilationGroup.tau True f)) =
        (s.generators.bracketSum (n+1) z).val f := by
    refine (evalForm_ceMap s.freeProjection ..).trans ?_
    rw [List.map_cons,
      Generators.pushforward_bracketSum s.freeProjection (equivariantCoordinates_free.pushforward_run s s.le_free), List.map_nil,
      evalForm_tau]
  change s.generators.bracketSum (n+1) z = 0 ↔ _
  constructor
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨f, _, rfl⟩ := component_one s.positive hx
    rw [val, h]; rfl
  · intro h
    refine (s.generators.hasWeight_range (n+1) ⟨z, rfl⟩).ext HasWeight.zero fun f hf => ?_
    rw [← val]
    exact h _ ⟨_, component_tau True hf, rfl⟩

private theorem linearForms_in :
    s.linearForms m ≤ Component equivariantCoordinates_free.dilationGroup True 1 m := by
  rintro _ ⟨x, hx, rfl⟩
  exact (s.freeProjection.dmap id).graded hx

private theorem linearForms_small (hm : m ≤ 1) :
    s.linearForms m = Component equivariantCoordinates_free.dilationGroup True 1 m := by
  refine le_antisymm s.linearForms_in ?_
  intro x hx
  by_cases z : x = 0
  · subst x; exact Submodule.zero_mem _
  obtain rfl := le_antisymm hm (component_support equivariantCoordinates_free.positive hx z).1
  obtain ⟨f, hf, rfl⟩ := component_one equivariantCoordinates_free.positive hx
  obtain ⟨v, rfl⟩ := equivariantCoordinates_free.linearCoordinate_surj hf
  exact ⟨_, component_tau True (s.linearCoordinate_weight v), ceMap_tau s.freeProjection _⟩

private theorem extendedBoundaries_eq :
    s.extendedBoundaries m = (s.linearForms m).map
      (cd equivariantCoordinates_free.dilationGroup) := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := mem_boundaries.mp hx
    exact ⟨_, ⟨y, hy, rfl⟩, (s.extend_cd y).symm⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, mem_boundaries.mpr ⟨y, hy, rfl⟩, s.extend_cd y⟩

private theorem linearForms_le_of_boundaries_le (hm : 1 < m) (le : s.extendedBoundaries m ≤
      t.extendedBoundaries m) :
    s.linearForms m ≤ t.linearForms m := by
  rw [s.extendedBoundaries_eq, t.extendedBoundaries_eq] at le
  intro x hx
  obtain ⟨y, hy, e⟩ := le ⟨x, hx, rfl⟩
  have eq : y = x := sub_eq_zero.mp (equivariantCoordinates_free.separatesPrimitives.d_inj hm
    (Submodule.sub_mem _ (t.linearForms_in hy) (s.linearForms_in hx))
    (by rw [map_sub,e,sub_self]))
  rwa [← eq]

private theorem extendedCycles_le (ih : ∀ n < m, s.linearForms n ≤ t.linearForms n) :
    s.extendedCycles m ≤ t.extendedCycles m := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨d, h⟩ := mem_cycles.mp hx
  have g : s.extend x ∈ (Component t.dilationGroup True 2 m).map t.extend := by
    refine component_two s.positive d (P := fun y => s.extend y ∈ _)
      (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun _ _ a b => by rw [map_add]; exact Submodule.add_mem _ a b) ?_
    intro i j hi hj e f hf g hg
    obtain ⟨y, hy, ey⟩ := ih i (by omega) ⟨_, component_tau True hf, rfl⟩
    obtain ⟨z, hz, ez⟩ := ih j (by omega) ⟨_, component_tau True hg, rfl⟩
    exact ⟨y*z, e ▸ component_mul (d := 1) (e := 1) hy hz, by rw [extend_mul, extend_mul, ey, ez]⟩
  obtain ⟨y, hy, ey⟩ := g
  exact ⟨y, mem_cycles.mpr ⟨hy, t.extend_inj (by
    rw [extend_cd, ey, ← extend_cd, h, map_zero, map_zero])⟩, ey⟩

private theorem extendedBoundaries_le : s.extendedBoundaries m ≤ s.extendedCycles m := by
  refine Submodule.map_mono ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := mem_boundaries.mp hx
  exact mem_cycles.mpr ⟨component_d hy, cd_cd _ _⟩

private theorem stable_extendedBoundaries :
    equivariantCoordinates_free.formAction.Stable (s.extendedBoundaries m) := by
  rintro g _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := mem_boundaries.mp hx
  exact ⟨_, mem_boundaries.mpr ⟨_, s.formAction_component g hy, (s.formAction_cd g y).symm⟩,
      s.extend_maps g _⟩

variable {s}

/-- Test on free-image cycles. -/
private theorem AdjointExact.test (hollow : s.AdjointExact) (hm : 1 < m)
    {l : TracelessMatrix →ₗ[ℂ] CE equivariantCoordinates_free.dilationGroup}
      (eqv : adj.Intertwines equivariantCoordinates_free.formAction l)
    (h : ∀ v, l v ∈ s.extendedCycles m) (v : TracelessMatrix) : l v ∈ s.extendedBoundaries m := by
  obtain ⟨r, hr, e⟩ :=
    equivariantCoordinates_free.joint.reductive.retraction s.extend_maps s.extend_inj
  have q (w : TracelessMatrix) :
      r (l w) ∈ Cycles s.dilationGroup 2 m ∧ s.extend (r (l w)) = l w := by
    obtain ⟨x, hx, a⟩ := h w
    rw [← a, show r (s.extend x) = x from LinearMap.congr_fun e x]
    exact ⟨hx, rfl⟩
  exact ⟨r (l v), hollow m hm _ (hr.comp eqv) (fun w => (q w).1) v, (q v).2⟩

private theorem AdjointExact.incl (hollow : s.AdjointExact) (hm : 1 < m)
    (le : equivariantCoordinates_currentCoordinates.extendedCycles m ≤ s.extendedCycles m) :
    equivariantCoordinates_currentCoordinates.extendedBoundaries m ≤ s.extendedBoundaries m := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, rfl⟩ := mem_boundaries.mp hx
  have pos : 0 < m := by omega
  obtain ⟨v, rfl⟩ := dualMode_span pos hy
  have maps :
      equivariantCoordinates_currentCoordinates.formAction.Intertwines
        equivariantCoordinates_currentCoordinates.formAction (cd currentGroup) :=
    fun g z => (equivariantCoordinates_currentCoordinates.formAction_cd g z).symm
  exact hollow.test hm (equivariantCoordinates_currentCoordinates.extend_maps.comp
      (maps.comp (maps_dualMode pos)))
    (fun w => le (equivariantCoordinates_currentCoordinates.extendedBoundaries_le
      ⟨_, mem_boundaries.mpr ⟨_, currentComponent_dualMode m w, rfl⟩, rfl⟩)) v

private theorem match_crowns (hollow : s.AdjointExact) (gl : s.NonzeroWeightThree) (hm : 1 < m)
    (e : s.extendedCycles m = equivariantCoordinates_currentCoordinates.extendedCycles m) :
    s.extendedBoundaries m = equivariantCoordinates_currentCoordinates.extendedBoundaries m := by
  have le := hollow.incl hm e.ge
  let C := (s.extendedBoundaries m).comap equivariantCoordinates_currentCoordinates.extend
  have st : equivariantCoordinates_currentCoordinates.formAction.Stable C := by
    intro g x hx
    change equivariantCoordinates_currentCoordinates.extend _ ∈ s.extendedBoundaries m
    rw [equivariantCoordinates_currentCoordinates.extend_maps g]
    exact s.stable_extendedBoundaries g hx
  have lo : Boundaries currentGroup 2 m ≤ C :=
    fun x hx => le ⟨x, hx, rfl⟩
  have hi : C ≤ Cycles currentGroup 2 m := by
    intro x hx
    obtain ⟨y, hy, q⟩ :=
      e.le (s.extendedBoundaries_le (x := equivariantCoordinates_currentCoordinates.extend x) hx)
    rwa [← equivariantCoordinates_currentCoordinates.extend_inj q]
  rcases highestCoeff_simple C st lo hi with ok | ⟨rfl,bad⟩
  · refine le_antisymm (fun x hx => ?_) le
    obtain ⟨y, _, rfl⟩ := e.le (s.extendedBoundaries_le hx)
    exact ⟨y, ok hx, rfl⟩
  · exfalso
    refine gl ((Submodule.map_le_map_iff_of_injective s.extend_inj _ _).mp ?_)
    change s.extendedCycles 3 ≤ s.extendedBoundaries 3
    rw [e]
    rintro _ ⟨x, hx, rfl⟩
    exact bad hx

theorem detect (hollow : s.AdjointExact) (gl : s.NonzeroWeightThree) :
    s.relations = currentRelations := by
  have eq (m : ℕ) : s.linearForms m = equivariantCoordinates_currentCoordinates.linearForms m := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : m ≤ 1
      · rw [s.linearForms_small hm, equivariantCoordinates_currentCoordinates.linearForms_small hm]
      have gt := lt_of_not_ge hm
      have clouds := le_antisymm
        (s.extendedCycles_le equivariantCoordinates_currentCoordinates (m := m) (fun n h => (ih n h).le))
        (equivariantCoordinates_currentCoordinates.extendedCycles_le s (fun n h => (ih n h).ge))
      have crowns := match_crowns hollow gl gt clouds
      exact le_antisymm (s.linearForms_le_of_boundaries_le _ gt crowns.le)
        (equivariantCoordinates_currentCoordinates.linearForms_le_of_boundaries_le _ gt crowns.ge)
  rw [← relations_currentCoordinates]
  funext n
  exact Set.ext fun z => by rw [relations_linearForms,relations_linearForms,eq]

end EquivariantCoordinates

end

end OAI.RepresentationTheory.CurrentAlgebra

namespace OAI

noncomputable section

open scoped Classical TensorProduct
open Module

namespace RepresentationTheory.CurrentAlgebra
open Algebraic Algebraic.GL2
open OAI.Algebra.BigradedComplex Graded

private abbrev dualPairRep := wordRep Geometry.ExoticSphere.JetBounds.dualPair

private abbrev unitRep := wordRep Geometry.ExoticSphere.AnnularWords.Word.nil

private theorem unitRep_matrix (g : G) : unitRep.m g = 1 := by
  rw [unitRep, wordRep_matrix, act_blank]
  ext i j
  erw [Matrix.one_apply, @Matrix.one_apply _ _ (fun _ _ => Classical.propDecidable _)]
  split_ifs <;> rfl

private def dualPairCoord (i : dualPairRep.indices) : TracelessMatrix :=
  (traceForm_surjective (LinearMap.proj i ∘ₗ pairInc)).choose

private theorem dualPairCoord_at (i : dualPairRep.indices) :
    traceForm (dualPairCoord i) = LinearMap.proj i ∘ₗ pairInc :=
  (traceForm_surjective _).choose_spec

private theorem dualPairCoord_eq (i : dualPairRep.indices) (v : TracelessMatrix) :
    traceForm (dualPairCoord i) v = pairInc v i := by
  rw [dualPairCoord_at]
  rfl

private theorem dualPairCoord_span {W : Submodule ℂ TracelessMatrix}
    (h : ∀ i, dualPairCoord i ∈ W) :
    W = ⊤ := by
  refine Submodule.dualAnnihilator_eq_bot_iff.mp (bot_unique fun f hf => ?_)
  obtain ⟨v, rfl⟩ := traceForm_surjective f
  have z : pairInc v = 0 := by
    ext i
    erw [← dualPairCoord_eq, traceForm_comm]
    exact (Submodule.mem_dualAnnihilator _).mp hf _ (h i)
  rw [← ret_inc v, z, map_zero, map_zero]
  exact Submodule.zero_mem _

private theorem dualPairCoord_act (i : dualPairRep.indices) (g : G) :
    ∑ k, dualPairRep.m g i k • adj g (dualPairCoord k) = dualPairCoord i := by
  refine traceForm_injective (LinearMap.ext fun v => ?_)
  obtain ⟨x, rfl⟩ : ∃ x, adj g x = v :=
    ⟨adj g⁻¹ v, by rw [← adj.mul, mul_inv_cancel, adj.one]⟩
  have e : pairInc (adj g x) = Matrix.toLin' (dualPairRep.m g) (pairInc x) := maps_pairInc g x
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, traceForm_adj,
    dualPairCoord_eq, e]
  rfl

private theorem graded_witness {X : Type} [AddCommGroup X] [Module ℂ X] {D : Complex ℂ X}
    {i : Degree} {x : X} (hx : D.d x = 0) (h : x ∈ D.component (i + step)) (e : classOf D x hx =
        0) :
    ∃ y ∈ D.component i, D.d y = x := by
  obtain ⟨z, rfl⟩ := (classOf_eq_zero hx).mp e
  refine ⟨_, D.mem_component.mpr (D.proj_idempotent i z), ?_⟩
  have p : D.proj (i+step) (D.d z) = D.d (D.proj (i+step-step) z) :=
    (CategoryTheory.BigradedDG.Cochain.bundle D).d_proj _ _
  rwa [add_sub_cancel_right, D.mem_component.mp h, eq_comm] at p

namespace EquivariantCoordinates
variable {O : CoordinateRing FreeGroupOnNonzeroMatrices} (s : EquivariantCoordinates O)

private abbrev equivariantDifferential :
    EquivariantComplex (s.dilationGroup.form True).toComplex s.formAction :=
  (s.joint.equivariantDGA True).equivariantComplex

theorem adjointExact_of_vanishing (h : Geometry.ExoticSphere.JetBounds.SecondDiagonalVanishes
      s.joint.jetModel.dg) :
    s.AdjointExact := by
  intro m hm l eqv hz
  let D := unitRep.cx dualPairRep s.equivariantDifferential
  let X : unitRep.mats dualPairRep (CE s.dilationGroup) := Matrix.of fun i _ => l (dualPairCoord i)
  have hX : X ∈ unitRep.hom dualPairRep s.formAction := by
    rw [MatrixModule.mem_hom]
    intro g
    rw [unitRep_matrix, Entry.right_one]
    refine Matrix.ext fun i j => ?_
    change l (dualPairCoord i) = ∑ k, dualPairRep.m g i k • s.formAction g (l (dualPairCoord k))
    conv_lhs => rw [← dualPairCoord_act i g]
    simp only [map_sum, map_smul, eqv g]
  have cyc : D.d ⟨X, hX⟩ = 0 := Subtype.ext
    (Matrix.ext fun i _ => (mem_cycles.mp (hz (dualPairCoord i))).2)
  have deg :
      (⟨X, hX⟩ : unitRep.hom dualPairRep s.formAction) ∈ D.component (bidegree 1 m + step) := by
    rw [bidegree_step]
    exact (unitRep.mem dualPairRep).mpr fun i _ => (mem_cycles.mp (hz (dualPairCoord i))).1
  obtain ⟨y, hy, e⟩ := graded_witness cyc deg
    (h (bidegree 1 m + step) (by rw [bidegree_step, δ_bidegree]; rfl)
      (by rw [bidegree_step,bidegree_Q]; omega) (classOf D _ cyc) (classOf_degree cyc deg))
  let j : unitRep.indices := Fin.elim0
  have top : (Boundaries s.dilationGroup 2 m).comap l = ⊤ :=
    dualPairCoord_span (fun i => mem_boundaries.mpr
    ⟨y.val i j, (unitRep.mem dualPairRep).mp hy i j, congrArg (fun z => z.val i j) e⟩)
  exact fun v => show v ∈ (Boundaries s.dilationGroup 2 m).comap l from top.symm ▸
    (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ TracelessMatrix))

private theorem exact_of_entries (a b : MatrixModule (coord True)) (d : Degree)
    (h : ∀ X ∈ (a.cx b s.equivariantDifferential).component d,
      ∀ i j, cd s.dilationGroup (X.val i j) = 0 → X.val i j ∈ (cd s.dilationGroup).range)
    (u : Cohomology (a.cx b s.equivariantDifferential)) (hu : u ∈
        (cohomologyGrading (a.cx b s.equivariantDifferential)).component d) :
    u = 0 := by
  obtain ⟨X, hX, hx, rfl⟩ := rep_degree hu
  apply a.entriesOnCohomology_inj b s.equivariantDifferential s.joint.reductive
  rw [map_zero]
  refine Matrix.ext fun i j => ?_
  rw [a.entriesOnCohomology_classOf]
  exact (classOf_eq_zero _).mpr (h X hX i j (congrArg (fun z => z.val i j) hx))

theorem nonzeroWeightThree_of_massey (h : Geometry.ExoticSphere.JetBounds.HasMasseyDegree
      s.joint.jetModel.dg) :
    s.NonzeroWeightThree := by
  intro le
  obtain ⟨u, hu, ne⟩ := h
  refine ne (s.exact_of_entries dualPairRep dualPairRep (bidegree 2 3) ?_ u hu)
  intro X hX i j hx
  obtain ⟨y, -, e⟩ :=
    mem_boundaries.mp (le (mem_cycles.mpr ⟨(dualPairRep.mem dualPairRep).mp hX i j, hx⟩))
  exact ⟨y, e⟩

open OAI.CategoryTheory.BigradedDG in
theorem third_diagonal_vanishes (e : O = currentCoordinates) (d : Degree) (hd : totalDegree d = 3)
    (u : s.joint.jetModel.dg.cohomHom Geometry.ExoticSphere.AnnularWords.Word.nil
        Geometry.ExoticSphere.AnnularWords.Word.nil) (hu : Morita.Homogeneous d u) : u = 0 := by
  suffices k : ∀ X ∈ (unitRep.cx unitRep s.equivariantDifferential).component d,
      ∀ i j, cd s.dilationGroup (X.val i j) = 0 → X.val i j ∈ (cd s.dilationGroup).range from
    s.exact_of_entries unitRep unitRep d k u hu
  clear hu u
  subst O
  rw [show s = equivariantCoordinates_currentCoordinates from rfl]
  intro X hX i j cyc
  by_cases n : X.val i j = 0
  · rw [n]; exact Submodule.zero_mem _
  have hx := (unitRep.mem unitRep).mp hX i j
  obtain ⟨d, m, rfl, _⟩ :=
    positive_component equivariantCoordinates_currentCoordinates.positive True hx n
  rw [δ_bidegree] at hd
  obtain rfl : d = 3 := by omega
  have calm : Invariant (X.val i j) := by
    intro g
    have eq := (unitRep.mem_hom unitRep).mp X.property g
    rw [unitRep_matrix, Entry.right_one, Entry.left_one] at eq
    exact congrArg (fun z => z i j) eq.symm
  obtain ⟨y, -, q⟩ := mem_boundaries.mp (invariant_three_cocycle_exact hx cyc calm)
  exact ⟨y, q⟩

end EquivariantCoordinates
end RepresentationTheory.CurrentAlgebra

namespace Geometry.ExoticSphere.Jet
open OAI.RepresentationTheory.CurrentAlgebra

def classicalModels : JetBounds.CurrentCharacterization where
  Admissible := SaturatedRelations
  admissible_current := admissible_currentRelations
  model r := (equivariantCoordinates_model r).joint.jetModel
  recognize {r} h a b :=
    h.symm.trans ((EquivariantCoordinates.detect ((equivariantCoordinates_model r).adjointExact_of_vanishing a)
      ((equivariantCoordinates_model r).nonzeroWeightThree_of_massey b)).trans loop_relations.symm)
  third_diagonal_vanishes := (equivariantCoordinates_model JetBounds.currentRelations).third_diagonal_vanishes loop_model

end Geometry.ExoticSphere.Jet

end

end OAI
