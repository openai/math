module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Realize
public import OAI.NumberTheory.Langlands.ChipGlass
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Stack profiles in cells

API for `aux` (defined in Realize): at any fixed cell height h,
the meter profile, when it fits, gives an actual subobject of the
stack dual. We record its operations and the key restrictions.
-/

open OAI.NumberTheory.Langlands.WeightMonodromy

attribute [local instance] MT.Bank.Radial.control MT.Bank.Radial.split

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open ArithmeticGeometry.Langlands

open EN WeightMonodromy.MT Analysis.Langlands.Square MeasureTheory Arrows.Scene.Windows
open scoped Ac

variable [Env] {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime] {m : Mode}
variable (O : Optic B p m) [O.Radial]
variable {A C : Sample p 1} {k l : ℕ} {h : ℝ} {f g : Image}

local notation "S" => B.geo.socket

theorem scan_aux (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    (S).scan h _ (aux O A l h f) = O.stack A l f :=
  (S).scan_load h _ ((O.radial.glass_stack A l).nonneg' hf)
    ((O.radial.glass_stack A l).le_c hf (le_max_left ..) ht)

theorem len_aux (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    (len (S).W.D).sb (aux O A l h f) = l * ∫ x, f x ∂rays := by
  rw [← (S).rk_scan, scan_aux O hf ht]
  exact (O.radial.glass_stack A l).lon_eq hf

theorem aux_zero (A : Sample p 1) (l : ℕ) (h : ℝ) :
    aux O A l h 0 = ⊥ := by
  rw [aux, (O.radial.glass_stack A l).zero, Em.c_zero, ← (S).scan_bot h, (S).load_scan]

theorem aux_congr (h : ℝ) (hf : WFit m A l f) (e : f =ᵐ[rays] g) :
    aux O A l h f = aux O A l h g :=
  congrArg ((S).load h _) ((O.radial.glass_stack A l).congr hf (hf.congr e) e)

theorem aux_mono (hf : WFit m A l f) (hg : WFit m A l g)
    (ht : TopLE g (max 0 h)) (e : f ≤ᵐ[rays] g) :
    aux O A l h f ≤ aux O A l h g := by
  rw [← (S).scan_le_scan, scan_aux O hf (ht.weaken e), scan_aux O hg ht]
  exact (O.radial.glass_stack A l).mono hf hg e

theorem aux_inf (hf : WFit m A l f) (hg : WFit m A l g) (hs : WFit m A l (f ⊔ g))
    (ht : TopLE f (max 0 h)) (ht' : TopLE g (max 0 h)) :
    aux O A l h (f ⊓ g) = aux O A l h f ⊓ aux O A l h g := by
  apply (S).scan_injective
  rw [scan_aux O (hf.inf hg.toFrame) (ht.weaken (Filter.Eventually.of_forall fun _ => inf_le_left)),
    (S).scan_inf, scan_aux O hf ht, scan_aux O hg ht']
  exact (O.radial.glass_stack A l).inf_eq hf hg hs

theorem aux_sup (hf : WFit m A l f) (hg : WFit m A l g) (hs : WFit m A l (f ⊔ g))
    (ht : TopLE f (max 0 h)) (ht' : TopLE g (max 0 h)) :
    aux O A l h (f ⊔ g) = aux O A l h f ⊔ aux O A l h g := by
  apply (S).scan_injective
  rw [scan_aux O hs (ht.sup ht'), (S).scan_sup, scan_aux O hf ht, scan_aux O hg ht']
  exact (O.radial.glass_stack A l).sup_eq hf hg hs

theorem drop_aux {a b t} (st : Step a b t)
    (hf : WFit m A l f) (ht : TopLE f (max 0 a)) :
    (S).W.drop a b t (aux O A l a f) = aux O A l b (peel t f) := by
  refine ((S).load_scan b _ _).symm.trans ?_
  rw [(S).scan_drop _ st, scan_aux O hf ht,
    ← (O.radial.glass_stack A l).peel_eq hf st.1]
  rfl

theorem aux_push (q : Stack p k C →+ Stack p l A)
    (hq : Pulls (O.stack C k g) (O.stack A l f) q)
    (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h q).push (aux O A l h f) = aux O C k h g := by
  refine ((S).load_scan h _ _).symm.trans ?_
  rw [(S).scan_push, scan_aux O hf ht]
  exact congrArg _ ((pulls_iff _ _ _).mp hq)

theorem stable_aux (hf : WFit m A l f) (ht : TopLE f (max 0 h)) (b : Stack p l A) :
    ((S).castAt h (AddMonoidHom.mulLeft b)).push (aux O A l h f) ≤ aux O A l h f := by
  rw [← (S).sees_scan, scan_aux O hf ht]
  exact O.radial.stack_stable A l b hf

theorem spend_aux (hf : WFit m A l f) (ht : TopLE f (max 0 h))
    (c : A) (a : Whole p) (d : ℝ) (ha : Ball.proj p 1 a = A.embed c) (hd : Depth p a d) :
    ((S).castAt h (AddMonoidHom.mulLeft (Stack.teich p l c))).push (aux O A l h f) =
      aux O A l h (spend m p d f) :=
  aux_push O _ (O.radial.stack_spend A l c a d ha hd hf) hf ht

theorem incl_aux (hac : A ≤ C)
    (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.map p l (Sample.incl hac)).toAddMonoidHom).push
      (aux O C l h f) = aux O A l h f :=
  aux_push O _ (O.radial.stack_incl hac l hf) (hf.incl hac) ht

theorem frob_aux (j : ℕ) (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.map p l (iterateFrobenius A p j)).toAddMonoidHom).push
      (aux O A l h f) = aux O A l h (slide (j * Real.log p) f) :=
  aux_push O _ (O.radial.stack_frob A l j hf) hf ht

theorem thicken_aux (q : k ≤ l) (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.thicken q)).push (aux O A l h f) = aux O A k h f :=
  aux_push O _ (O.radial.stack_thicken A q hf) hf ht

theorem trunc_aux (q : k ≤ l) (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((S).castAt h (Stack.trunc q).toAddMonoidHom).push (aux O A k h f) ≤ aux O A l h f := by
  rw [← (S).sees_scan, scan_aux O hf ht, scan_aux O (hf.truncate q) ht]
  exact O.radial.stack_trunc A q hf

theorem monic_incl_aux (hac : A ≤ C)
    (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((aux O C l h f).incl ≫ₐ
      (S).castAt h (Stack.map p l (Sample.incl hac)).toAddMonoidHom).Monic := by
  apply (len_faithful _).monic_of_rk
  change _ = (len _).sb (aux O C l h f)
  rw [Length.rk_incl_seq, incl_aux O hac hf ht, len_aux O hf ht, len_aux O (hf.incl hac) ht]

theorem monic_frob_aux (j : ℕ)
    (hf : WFit m A l f) (ht : TopLE f (max 0 h)) :
    ((aux O A l h f).incl ≫ₐ
      (S).castAt h (Stack.map p l (iterateFrobenius A p j)).toAddMonoidHom).Monic := by
  apply (len_faithful _).monic_of_rk
  change _ = (len _).sb (aux O A l h f)
  rw [Length.rk_incl_seq, frob_aux O j hf ht, len_aux O hf ht,
    len_aux O (hf.frob j) (ht.slide _), integral_slide]

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
