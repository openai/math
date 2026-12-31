module

public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal

/-!
# Unclip one labelled coordinate from a weave
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Seed

open CategoryTheory.Langlands
open Lab

section
variable {K : LabelKit} {ι : Type*} [Fintype ι] {A : ι → Lab K} {L B : Lab K}
variable (p : Parts L A) (j : ι) [DecidableEq ι] (r : Parts B (fun i : {i // i ≠ j} => A i))



def unclip : Gate L (B.prod (A j)) where
  toEquiv := (p.equiv.trans (Equiv.piSplitAt j _)).trans
    ((Equiv.prodComm ..).trans (Equiv.prodCongr r.equiv.symm (Equiv.refl _)))
  isMap' := by
    refine IsMap.pair (f := fun l => r.equiv.symm (fun i => p.get i l)) ?_ (p.isMap j)
    apply (r.isMap_iff ..).mpr
    intro i
    simp only [Parts.get_equiv_symm]
    exact p.isMap i

lemma weave_unclip {D : Lab K → Type*} (G : Weaver D) (x : ∀ i, D (A i)) :
    G.weave p x = G.act (unclip p j r).symm
      (G.mul (G.weave r (fun i => x i)) (x j)) := by
  apply Weaver.tile_id_eq.mp
  rw [G.tile_weave, G.tile_act, G.tile_mulPayload, G.tile_weave,
    Fintype.prod_eq_mul_prod_subtype_ne _ j, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  congr 1
  funext l
  exact (r.get_equiv_symm i (fun i => p.get i l)).symm

open scoped Ac
variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  (R : KitRep K (FB C))

def clipIso :
    IsoA (R.wire B ⊗ₒ R.wire (A j)) (R.wire L) :=
  (R.tensIso _ _).trans (R.gate (unclip p j r).symm)

lemma fiber_unclip (x : ∀ i, Sb (R.fiber.wire (A i))) :
    R.fiber.sub.weave p x =
      ((gen C).iso (clipIso p j r R)).sub
        ((R.fiber.sub.weave r (fun i => x i)).tensor (x j)) := by
  rw [weave_unclip p j r, R.fiber.sub_act, R.fiber.sub_mul,
    R.fiber_gate, R.fiber_tensIso]
  have h (s : Sb (gen C (R.wire B ⊗ₒ R.wire (A j)))) :
      ((gen C).iso (clipIso p j r R)).sub s =
        ((gen C).iso (R.gate (unclip p j r).symm)).sub
          (((gen C).iso (R.tensIso ..)).sub s) := by
    change ((gen C).map ((R.tensIso _ _).hom ≫ₐ (R.gate _).hom)).push s = _
    rw [AF.map_seq, Mor.seq_push]
    rfl
  exact (h _).symm
end

section
variable {K : LabelKit} {ι : Type*} {A : ι → Lab K} {L : Lab K} {s : Finset ι}
  {g : (∀ i, A i) → L}

private lemma run_congr {D : Lab K → Type*} (G : Weaver D) (z : Weaver.Plan A s L g)
    {x y : ∀ i, D (A i)} (h : ∀ i ∈ s, x i = y i) : G.run x z = G.run y z := by
  induction z with
  | nil => rfl
  | cons i _ _ ih =>
    rw [Weaver.run, Weaver.run, h i (by simp), ih (fun j hj => h j (by simp [hj]))]
  | via _ _ ih => rw [Weaver.run, Weaver.run, ih h]

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C]

lemma Fills.nonempty {I : Type*} [Fintype I] {B : FB C}
    {x : I → Sb (gen C B)} {p : ℝ} (h : Fills x p) (hp : 0 < p) : Nonempty I := by
  by_contra! h'
  have he := h 1 zero_lt_one
  rw [Finset.univ_eq_empty, Finset.sup_empty, Sb.rk_bot, mul_one] at he
  exact hp.not_ge he

variable [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  (R : KitRep K (FB C))
  [Fintype ι] [DecidableEq ι] {J : ι → Type*} [∀ i, Fintype (J i)]

private lemma run_fills
    (hr : len (FG C) (R.fiber.wire K.unit) = 1) (z : Weaver.Plan A s L g)
    (x : ∀ i, J i → Sb (gen C (R.wire (A i)))) (p : ι → ℝ)
    (hx : ∀ i, Fills (x i) (p i)) (hp : ∀ i, 0 < p i) :
    Fills (A := R.wire L) (fun j : ∀ i, J i => R.fiber.sub.run (fun i => x i (j i)) z)
      (∏ i ∈ s, p i) := by
  induction z with
  | nil =>
    have : ∀ i, Nonempty (J i) := fun i => (hx i).nonempty (hp i)
    apply Fills.of_rank Classical.ofNonempty
    rw [Finset.prod_empty, Weaver.run, KitRep.sub_unit, Sb.rk_top]
    exact hr.ge
  | @cons s L g i hi t ih =>
    rw [Finset.prod_cons]
    refine (((hx i).tensor (hp i).le ih).iso (R.tensIso ..)).of_hits ?_
    rintro ⟨a,j⟩
    use Function.update j i a
    have e : R.fiber.sub.run (fun k => x k (Function.update j i a k)) t =
        R.fiber.sub.run (fun k => x k (j k)) t := by
      refine run_congr _ _ (fun k hk => ?_)
      have hne : k ≠ i := by rintro rfl; exact hi hk
      rw [Function.update_of_ne hne]
    rw [Weaver.run, Function.update_self, e, R.fiber.sub_mul, R.fiber_tensIso]
  | via e _ ih =>
    simp only [Weaver.run, R.fiber.sub_act, R.fiber_gate]
    exact ih.iso (R.gate e)

lemma weave_fills
    (hr : len (FG C) (R.fiber.wire K.unit) = 1) (r : Parts L A)
    (x : ∀ i, J i → Sb (gen C (R.wire (A i)))) (p : ι → ℝ)
    (hx : ∀ i, Fills (x i) (p i)) (hp : ∀ i, 0 < p i) :
    Fills (A := R.wire L)
      (fun j : ∀ i, J i => R.fiber.sub.weave r (fun i => x i (j i))) (∏ i, p i) :=
  run_fills R hr (Weaver.plan r) x p hx hp

end

end OAI.NumberTheory.Langlands.LatticeModifications.Seed
