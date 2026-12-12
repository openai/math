module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
public import OAI.NumberTheory.Transcendence.Geo.Cx.ColimitDies

/-!
# Filtered colimits of cell cohomology
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory Opposite Cx

universe u
variable {I : Type*} [Preorder I] {C : Type*} [Category* C]
    (A : Cell C)
    {P : I → Cᵒᵖ ⥤ Cx.{u}} (step : ∀ ⦃i j⦄, i ≤ j → NatX (P i) (P j))

lemma hDies_cohNat
    (t : ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k),
      step (h.trans e) = (step e).comp (step h))
    {n : ℤ}
    (d : ∀ a, HDies (fun _ _ h => (step h).app (op (A.X a))) (n - A.deg a)) :
    HDies (fun _ _ h => A.cohNat (step h)) n := by
  induction A using peelInduction with
  | base A => exact .of_subsingleton (fun _ => A.vanish fun i => isEmptyElim i)
  | peel A a ha ih =>
    let c := A.peel a ha
    refine HDies.of_shortExact (fun h e => by rw [t h e, cohNat_comp])
      (fun i => pull (P i) c.proj) (fun i => pull (P i) c.incl)
      (fun h => cohNat_naturality (step h) _) (fun h => cohNat_naturality (step h) _)
      (fun i => c.shortExact (P i)) ?_ (ih fun b => d b.val)
    intro i x
    obtain ⟨j,h,e⟩ := d a i (A.peelHEquiv (P i) a ha n x)
    refine ⟨j,h,(A.peelHEquiv (P j) a ha n).injective ?_⟩
    rw [peelHEquiv_nat, map_zero]
    exact e

set_option backward.isDefEq.respectTransparency false in
/-- Diagonal vanishing for the fibers. -/
lemma hDies_fiber_cohNat
    {Q : I → Cᵒᵖ ⥤ Cx} (step' : ∀ ⦃i j⦄, i ≤ j → NatX (Q i) (Q j))
    (u : ∀ i, NatX (P i) (Q i))
    (t : ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k),
      step (h.trans e) = (step e).comp (step h))
    (t' : ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k),
      step' (h.trans e) = (step' e).comp (step' h))
    (c : ∀ {i j : I} (h : i ≤ j),
      (u j).comp (step h) = (step' h).comp (u i))
    {n : ℤ}
    (d : ∀ a, HDies (fun _ _ h => (NatX.fiberMap _ _ (c h)).app (op (A.X a)))
      (n - A.deg a)) :
    HDies (fun _ _ h => fiber.map _ _ (A.cohNat_square (c h))) n := by
  apply HDies.of_surjective (fun i => (A.cohFiberIso (u i)).hom)
    (fun h => (A.cohFiberIso_nat (c h)).symm) (fun _ => (iso_qiso _ _).2)
  refine A.hDies_cohNat _ ?_ d
  intro i j k h e
  ext
  simp [t h e, t' h e]
  apply fiber.ext <;> simp

variable [IsDirectedOrder I] [Nonempty I]
    {L : Cᵒᵖ ⥤ Cx} (ι : ∀ i, NatX (P i) L)

/-- Vertexwise colimits on cohomology imply colimits on cell cohomology.
The system of coefficients is required to have strict transition and
cocone identities (not merely identities on cohomology). -/
lemma isHColim_cohNat
    (r : ∀ i, step (le_refl i) = .id _)
    (t : ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k),
      step (h.trans e) = (step e).comp (step h))
    (c : ∀ {i j : I} (h : i ≤ j), (ι j).comp (step h) = ι i)
    (d : ∀ a, IsHColim (fun _ _ h => (step h).app (op (A.X a))) (fun i => (ι i).app _)) :
    IsHColim (fun _ _ h => A.cohNat (step h)) (fun i => A.cohNat (ι i)) := by
  rw [IsHColim.iff_fiberDies
    (fun i => by rw [r, cohNat_id])
    (fun h e => by rw [t h e, cohNat_comp])
    (fun h => by rw [← cohNat_comp, c h])]
  intro n
  exact A.hDies_fiber_cohNat step (Q := fun _ => L) (fun _ _ _ => .id L) ι t
    (fun _ _ => by ext; rfl)
    (fun h => by rw [c h]; ext; rfl)
    (fun a => (d a).fiberDies
      (fun h e => congrArg (fun x => NatX.app x _) (t h e))
      (fun h => congrArg (fun x => NatX.app x _) (c h)) _)

lemma isHColim_cohTrans {L : Cᵒᵖ ⥤ Cx.{u}}
    (step : ∀ ⦃i j⦄, i ≤ j → (P i ⟶ P j)) (ι : ∀ i, P i ⟶ L)
    (r : ∀ i, step (le_refl i) = 𝟙 _)
    (t : ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k), step (h.trans e) = step h ≫ step e)
    (c : ∀ {i j : I} (h : i ≤ j), step h ≫ ι j = ι i)
    (d : ∀ a, IsHColim (fun _ _ h => (step h).app (op (A.X a))) (fun i => (ι i).app _)) :
    IsHColim (fun _ _ h => A.cohTrans (step h)) (fun i => A.cohTrans (ι i)) :=
  A.isHColim_cohNat (fun _ _ h => .ofNatTrans (step h)) (fun i => .ofNatTrans (ι i))
    (fun i => congrArg NatX.ofNatTrans (r i))
    (fun h e => congrArg NatX.ofNatTrans (t h e))
    (fun h => congrArg NatX.ofNatTrans (c h))
    d

end OAI.NumberTheory.Transcendence.Cell
