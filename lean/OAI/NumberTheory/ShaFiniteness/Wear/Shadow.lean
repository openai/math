module
public import OAI.NumberTheory.ShaFiniteness.Wear.Clip
public import OAI.NumberTheory.ShaFiniteness.Gauge.LeakLaw

/-!
# Shadow masks at the station
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp)

abbrev shade (M : u.d.R) := u.playX (lip s) (u.d.lift M)

private theorem shade_zero : u.shade s 0 = 0 := by
  simpa [shade] using u.playX_add (u.lip_live s) u.d.rat_zero u.d.rat_zero

private theorem shade_mul {M N : u.d.R} (h : M.Rat u.d.n) (k : N.Rat u.d.n) :
    u.shade s (M*N) = (u.shade s M).comp (u.shade s N) := by
  rw [shade,map_mul]; exact u.playX_mul (u.lip_live s) (u.d.rat_lift h) (u.d.rat_lift k)

variable {ι : Type}

private theorem shade_sum (f : ι → u.d.R) (h : ∀ i, (f i).Rat u.d.n) (t : Finset ι)
    {X Y} (k : ∀ i, (u.shade s (f i)).image X ≤ Y) :
    (u.shade s (∑ i ∈ t, f i)).image X ≤ Y := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, shade_zero, Hom.image_le]
    intro _ _ _; simp
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,shade,map_add,u.playX_add (u.lip_live s) (u.d.rat_lift (h i))
      (u.d.rat_lift (Op.rat_sum fun j _ => h j)),Hom.image_le]
    intro _ x hx
    rw [Hom.mem_preimage,Hom.add_apply]
    exact Y.add_mem (Hom.mem_preimage.mp (Hom.image_le.mp (k i) hx))
      (Hom.mem_preimage.mp (Hom.image_le.mp ih hx))

private theorem shade_image_zero {X Y} : (u.shade s 0).image X ≤ Y := by
  rw [shade_zero,Hom.image_le]
  intro _ _ _; simp

variable {s} (A : Layer u.d s ι) (a : ℕˢ) (p : IPred u.d.S)

private theorem vanish (i : ι) (h : ¬ ∃ x : u.d.S, ★(p x) ∧ A.block x = std i) :
    Op.mask p * Op.block A.block i = (0 : u.d.R) := by
  rw [Op.block, Op.mask_mul, ← Op.mask_false]
  congr 1
  standardize with h
  funext x
  exact propext (iff_false_intro (fun t => h ⟨_,t⟩))

variable [Fintype ι]

def shadow :=
  Finset.univ.sup fun i => (u.shade s (Op.block A.block i)).image
    (u.clip s (depth u.d (std (A.t i))))

theorem shade_dark (h : ∀ x : u.d.S, ★(p x) → a ≤ A.level x) :
    (u.shade s (Op.mask p)).image (u.shadow A) ≤ u.clip s a := by
  rw [Hom.image_le, shadow]
  refine Finset.sup_le fun i _ => ?_
  rw [← Hom.image_le, ←Hom.image_comp, ←u.shade_mul s (Op.rat_mask _) (Op.rat_block ..)]
  by_cases e : ∃ x : u.d.S, ★(p x) ∧ A.block x = std i
  · obtain ⟨x,q,k⟩ := e
    apply (u.clip_maps _ (u.d.rat_lift ((Op.rat_mask _).mul (Op.rat_block ..)))).trans
    exact u.clip_anti s ((h x q).trans_eq (A.hit i x k))
  rw [vanish u A p i e]
  exact u.shade_image_zero _

theorem shade_light (h : ∀ x : u.d.S, ★(p x) → A.level x ≤ a) :
    (u.shade s (Op.mask p)).image (u.clip s a) ≤ u.shadow A := by
  rw [←mul_one (Op.mask p),← Op.sum_block A.block]
  erw [Finset.mul_sum]
  refine u.shade_sum _ _ (fun i => (Op.rat_mask _).mul (Op.rat_block ..)) _ (fun i => ?_)
  by_cases e : ∃ x : u.d.S, ★(p x) ∧ A.block x = std i
  · obtain ⟨x,q,k⟩ := e
    have comm : Commute (Op.mask p) (Op.block A.block i : u.d.R) := Op.mask_commute ..
    rw [comm.eq, u.shade_mul s (Op.rat_block ..) (Op.rat_mask _), Hom.image_comp]
    unfold shadow
    refine Finset.le_sup_of_le (Finset.mem_univ i) (Hom.image_mono _ ?_)
    apply (u.clip_maps _ (u.d.rat_lift (Op.rat_mask _))).trans
    exact u.clip_anti s ((A.hit i x k).symm.trans_le (h x q))
  rw [vanish u A p i e]
  exact u.shade_image_zero _

end OAI.NumberTheory.ShaFiniteness.Init.Play
