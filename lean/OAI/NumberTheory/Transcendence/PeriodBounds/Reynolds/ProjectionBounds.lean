module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ReynoldsRealization
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Displacement
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.Orbit
import OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds.ProjectionLimits

/-!
Reynolds: finite groups and fixed sets (§D4).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds

open OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology SurfaceEnergy
open scoped Classical

open OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
open scoped Alphabet

namespace Fan

open Hush

variable [Digit] {A : Arena} {X X' : Type} [AddCommGroup X] [AddCommGroup X']

section

variable (p : Fan X) (u : ℝ)

lemma gusts_move (x : A X) (g h : p.G) :
    run (shear (p.ctl h)) (p.gusts u x g) = p.gusts u x (g + h) := by
  unfold gusts
  rw [← run_trans]
  congr 1
  ext a <;> simp [sub_add_eq_sub_sub]

lemma projects_reindexed {J : Type} [Finite J] [AddCommGroup J] (f : J → p.G)
    (hs : Function.Surjective f) (ha : ∀ i j, f (i+j) = f i + f j) (x : A X) :
    Projects p.fixed (A.anchor p.Y u ⊠ x) (av fun j => p.gusts u x (f j)) := by
  apply av_projects _ (fun g => isometry_run _) (fun j => ⟨f j, rfl⟩)
  rintro g
  obtain ⟨i,rfl⟩ := hs g
  refine ⟨Equiv.addRight i, fun j => ?_⟩
  change run _ (p.gusts u x (f j)) = p.gusts u x (f (j+i))
  rw [ha, gusts_move]

lemma projects (x : A X) :
    Projects p.fixed (A.anchor p.Y u ⊠ x) (p.spin u x) :=
  p.projects_reindexed u id Function.surjective_id (fun _ _ => rfl) x

lemma contains {x : A X} (h : Upper u x) :
    A.anchor p.Y u ⊠ x ∈ p.fixed :=
  fun _ => h _

section Plus

variable {Z Y : Type} [Alphabet Z] (e : Y ≃ Z × p.Y)

lemma isometry_place :
    Isometry (place e u : A (p.Y × X) → A (Y × X)) :=
  (isometry_run _).comp (isometry_pack_left _)

variable [Alphabet Y]

lemma layout_initial (x : A X) :
    run (layout e X) (A.anchor Y u ⊠ x) =
      A.anchor Z u ⊠ A.anchor p.Y u ⊠ x := by
  have h : run (Equiv.refl X) x = x := run_id x
  rw [layout, run_trans, run_prod, A.run_anchor, A.anchor_prod, h]
  exact run_assoc ..

lemma spin_plus (x : A X) :
    (p.plus e).spin u x = place e u (p.spin u x) := by
  rw [spin, spin, isometry_av (p.isometry_place u e)]
  suffices h : ∀ g : p.G, (p.plus e).gusts u x g = place e u (p.gusts u x g) from
    congrArg av (funext h)
  intro g
  unfold place gusts
  apply run_injective (layout e X)
  rw [undo']
  have h := A.run_anchor (Equiv.refl Z) u
  rw [← h, ← run_prod]
  exact run_conjugate (p.layout_initial u e x) (fun _ => rfl)

lemma plus_distance (x y : A X) :
    dist ((p.plus e).spin u x) (A.anchor Y u ⊠ y) =
      dist (p.spin u x) (A.anchor p.Y u ⊠ y) := by
  rw [spin_plus, place, ← dist_run (layout e X), undo', layout_initial, dist_pack_left]

end Plus

section Paired
variable (q : Fan X')

lemma pair_initial (x : A X) (x' : A X') :
    run (Equiv.prodProdProdComm ..)
      ((A.anchor p.Y u ⊠ x) ⊠ (A.anchor q.Y u ⊠ x')) =
        A.anchor (p.Y × q.Y) u ⊠ (x ⊠ x') := by
  rw [A.anchor_prod]
  state_circuit
  exact Equiv.ext fun _ => rfl

lemma paired (x : A X) (x' : A X') :
    (p.pair q).spin u (x ⊠ x') = run (Equiv.prodProdProdComm ..)
      (p.spin u x ⊠ q.spin u x') := by
  have h : av (fun g : p.G × q.G => p.gusts u x g.1) = p.spin u x := by
    rw [eq_project (p.projects_reindexed u _ Prod.fst_surjective (fun _ _ => rfl) x),
      eq_project (p.projects u x)]
  have h' : av (fun g : p.G × q.G => q.gusts u x' g.2) = q.spin u x' := by
    rw [eq_project (q.projects_reindexed u _ Prod.snd_surjective (fun _ _ => rfl) x'),
      eq_project (q.projects u x')]
  rw [← h, ← h', ← av_pack, isometry_av (isometry_run _), spin]
  symm
  apply congrArg av
  funext g
  rw [gusts, gusts, gusts, ← run_prod]
  exact run_conjugate (p.pair_initial u q x x') (fun _ => rfl)

end Paired

lemma sound [Arena.Facts] : Sound A u p where
  projects := p.projects u
  plus e x := p.spin_plus u e x
  distance e x y := p.plus_distance u e x y
  paired q x y := p.paired u q x y
  contains := p.contains u
  lower {l} h {x} hx := by
    have h0 : Lower l (A.anchor p.Y u ⊠ x) :=
      Lower.pack (Lower.mono (lower_anchor A _) h) hx
    exact ⟨fun g => h0.run _, av_mem (isClosed_lower _)
      (fun _ hx _ hy => Lower.chord hx hy) (fun g => h0.run _)⟩

end

lemma fullSound (u : ℝ) [Alphabet X] (Y : Type) [Alphabet Y] :
    FullSound A u X Y := by
  have h (σ : Equiv.Perm Y) (f : Y → X) :
      (shear f).trans (σ.prodCongr (Equiv.refl X)) =
        (σ.prodCongr (Equiv.refl X)).trans (shear (f ∘ σ.symm)) := by
    ext <;> simp
  refine ⟨fun _ => rfl, fun σ x => ?_, h⟩
  apply av_fixed _ _ (isometry_run _)
  refine ⟨Equiv.arrowCongr σ (Equiv.refl X), fun f => ?_⟩
  have d : run (Equiv.refl X) x = x := run_id _
  rw [← run_trans, h, run_trans, run_prod, A.run_anchor, d]
  rfl

section
variable [Facts] (u : ℝ)

lemma cap_projects (x : A X) :
    Projects {z | Upper u z} x (reynolds u x) := by
  let := A.alphabet x
  exact Geoconvex.projects (s := {z : A X | Upper u z})
    (fun _ hx _ hy => Upper.chord hx hy)
    (isClosed_upper u).isComplete ⟨_, upper_anchor A u⟩ x

lemma colder [Alphabet X] {t : ℝ} (h : t ≤ u) (x : A X) :
    Upper u (A.anchor X t) ∧ dist (reynolds u x) (A.anchor X t) ≤ dist x (A.anchor X t) := by
  have ht : Upper u (A.anchor X t) := Upper.mono (upper_anchor A _) h
  refine ⟨ht, (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_⟩
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans ((cap_projects u x).sq_le ht)

open scoped NNReal in
lemma length_le (x : A X) : A.length (reynolds u x) ≤ A.length x := by
  let := A.alphabet x
  rw [A.length_neg, A.length_neg]
  let r := (A.anchorLine X).neg
  apply le_of_tendsto_of_tendsto (r.tendsto_bus _) (r.tendsto_bus _)
  filter_upwards [eventually_ge_atTop (-u).toNNReal] with t ht
  have ht' : -(t : ℝ) ≤ u := by
    rw [neg_le]
    exact (le_max_left (-u) 0).trans (NNReal.coe_le_coe.mpr ht)
  exact mul_le_mul_of_nonneg_left (sub_le_sub (colder u ht' x).2 le_rfl) r.speed_nonneg

end

end Fan

end OAI.NumberTheory.Transcendence.PeriodBounds.Reynolds
