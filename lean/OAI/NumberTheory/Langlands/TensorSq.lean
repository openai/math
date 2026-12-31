module

public import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Tensoring subquotient relations

Tensor the domain presentations (spans). This need *not* coincide with composing
the subquotient relations on the two individual factors in sequence: the latter
can enlarge the kernel and domain.
-/

@[expose] public section

noncomputable section

open OAI.CategoryTheory.Langlands

namespace OAI.NumberTheory.Langlands.Sq
open scoped Ac

variable {C : Ac} [Abel C] {X Y Z W A B X' Y' Z' W' A' B' : C}

theorem span_induction {P : Sq X Y → Prop} (q : Sq X Y)
    (h : ∀ A (i : Mor A X) (p : Mor A Y) (hi : i.Monic) (hp : p.Epic),
      P (span i p hi hp)) :
    P q := by
  rw [← q.span_proj]
  apply h

theorem eq_of_square {q r : Sq X Y} (h : q.Square r (aid X) (aid Y))
    (k : r.Square q (aid X) (aid Y)) : q = r :=
  ext fun _ _ => ⟨fun he => by simpa using h he, fun he => by simpa using k he⟩

theorem Square.span {i : Mor A X} {p : Mor A Y} {hi hp}
    {i' : Mor A' X'} {p' : Mor A' Y'} {hi' hp'}
    {f : Mor X X'} {g : Mor Y Y'}
    (h : (span i p hi hp).Square (span i' p' hi' hp') f g) :
    ∃ m : Mor A A', i ≫ₐ f = m ≫ₐ i' ∧ p ≫ₐ g = m ≫ₐ p' := by
  have hi := h.carries.hi
  rw [span_hi, span_hi, ← Mor.range_seq] at hi
  obtain ⟨m, hm⟩ := hi'.exists_lift _ hi
  refine ⟨m, hm.symm, Mor.ext fun a => ?_⟩
  rw [Mor.seq_apply, Mor.seq_apply]
  apply Sq.uniq _ (h (span_has.mpr ⟨a, rfl, rfl⟩))
  exact span_has.mpr ⟨m a, by rw [← Mor.seq_apply, hm, Mor.seq_apply], rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem refl_as_span (X : C) :
    refl X = span (aid X) (aid X) (IsoA.refl X).hom_monic (IsoA.refl X).hom_epic := by
  ext; simp [span_has]

section

variable [SemTensor C] [TensorExact C]

private theorem tensor_square_span
    {i : Mor A X} {p : Mor A Y} {hi hp}
    {i' : Mor A' X'} {p' : Mor A' Y'} {hi' hp'}
    {f : Mor X X'} {g : Mor Y Y'}
    (h : (span i p hi hp).Square (span i' p' hi' hp') f g)
    {j : Mor B Z} {u : Mor B W} {hj hu}
    {j' : Mor B' Z'} {u' : Mor B' W'} {hj' hu'}
    {a : Mor Z Z'} {b : Mor W W'}
    (k : (span j u hj hu).Square (span j' u' hj' hu') a b) :
    (span (i ⊗ₐ j) (p ⊗ₐ u) (hi.tensor hj) (hp.tensor hu)).Square
      (span (i' ⊗ₐ j') (p' ⊗ₐ u') (hi'.tensor hj') (hp'.tensor hu'))
      (f ⊗ₐ a) (g ⊗ₐ b) := by
  obtain ⟨m, hm, hm'⟩ := h.span
  obtain ⟨n, hn, hn'⟩ := k.span
  apply square_span (m ⊗ₐ n) <;> simp only [tMap_seq_tMap, hm, hn, hm', hn']

/-- Tensor product of subquotient relations, on the rectangle of domains. -/
def tensor (q : Sq X Y) (r : Sq Z W) : Sq (X ⊗ₒ Z) (Y ⊗ₒ W) :=
  span (q.hi.incl ⊗ₐ r.hi.incl) (q.proj ⊗ₐ r.proj)
    (q.hi.incl_monic.tensor r.hi.incl_monic) (q.proj_epic.tensor r.proj_epic)

theorem Square.tensor {q : Sq X Y} {q' : Sq X' Y'} {f : Mor X X'} {g : Mor Y Y'}
    (h : q.Square q' f g)
    {r : Sq Z W} {r' : Sq Z' W'} {a : Mor Z Z'} {b : Mor W W'}
    (k : r.Square r' a b) :
    (q.tensor r).Square (q'.tensor r') (f ⊗ₐ a) (g ⊗ₐ b) := by
  unfold Sq.tensor
  apply tensor_square_span <;> rwa [span_proj, span_proj]

theorem tensor_span {i : Mor A X} {p : Mor A Y} {j : Mor B Z} {u : Mor B W}
    (hi hp hj hu) :
    (span i p hi hp).tensor (span j u hj hu) =
      span (i ⊗ₐ j) (p ⊗ₐ u) (hi.tensor hj) (hp.tensor hu) := by
  unfold tensor
  apply eq_of_square <;> rw [← tMap_aid, ← tMap_aid] <;>
    apply tensor_square_span
  all_goals first | assumption | rw [span_proj]; apply square_aid

variable (q : Sq X Y) (r : Sq Z W)

theorem square_braid :
    (q.tensor r).Square (r.tensor q) (tBraid X Z).hom (tBraid Y W).hom := by
  unfold tensor
  exact square_span _ (tBraid_nat ..) (tBraid_nat ..)

theorem square_assoc (s : Sq A B) :
    ((q.tensor r).tensor s).Square (q.tensor (r.tensor s))
      (tAssoc X Z A).hom (tAssoc Y W B).hom := by
  induction q using span_induction
  induction r using span_induction
  induction s using span_induction
  rw [tensor_span, tensor_span, tensor_span, tensor_span]
  exact square_span _ (tAssoc_nat ..) (tAssoc_nat ..)

theorem square_distrib (s : Sq A B) :
    ((q.prod r).tensor s).Square ((q.tensor s).prod (r.tensor s))
      ((tRight A).bipIso X Z).hom ((tRight B).bipIso Y W).hom := by
  intro x y he
  have hl := (q.square_fst r).tensor s.square_aid he
  have hr := (q.square_snd r).tensor s.square_aid he
  simp only [prod_has, AF.bipIso, bip.lift_apply, bip.fst_pair, bip.snd_pair]
  exact ⟨hl, hr⟩

theorem tensor_refl (Z : C) :
    q.tensor (refl Z) = (tRight_exact Z).sq q := by
  induction q using span_induction
  erw [refl_as_span, tensor_span, AF.Exact.sq_span]
  rfl

theorem refl_tensor (Z : C) :
    (refl Z).tensor q = (tLeft_exact Z).sq q := by
  induction q using span_induction
  erw [refl_as_span, tensor_span, AF.Exact.sq_span]
  rfl

theorem tensor_refl_refl (X Z : C) :
    (refl X).tensor (refl Z) = refl (X ⊗ₒ Z) := by
  rw [tensor_refl, AF.Exact.sq_refl]
  rfl

theorem tensor_hi : (q.tensor r).hi = q.hi.tensor r.hi := by
  rw [tensor, span_hi, Mor.range_tensor, Sb.range_incl, Sb.range_incl]

private theorem pull_cyl (i : Mor A X) (j : Mor B Z) (hj : j.Epic) (U : Sb X) :
    (i ⊗ₐ j).pull (U.tensor ⊤) =
      (i.pull U).tensor ⊤ ⊔ (⊤ : Sb A).tensor j.ker := by
  rw [← wl_seq_wr, Mor.seq_pull]
  have h₁ : (i ▷ₐ Z).pull (U.tensor ⊤) = (i.pull U).tensor ⊤ := by
    rw [Sb.tensor_top, Sb.tensor_top, (tRight_exact Z).sub_pull]
    rfl
  have h₂ : (A ◁ₐ j).push ((i.pull U).tensor ⊤) = (i.pull U).tensor ⊤ := by
    rw [Sb.push_tensor, Mor.aid_push, Mor.push_top, hj.range]
  rw [h₁, ← h₂, Mor.pull_push, Sb.top_tensor, (tLeft_exact A).sub_ker]
  rfl

theorem tensor_pull_cyl (U : Sb Y) :
    (q.tensor r).pull (U.tensor ⊤) =
      (q.pull U).tensor r.hi ⊔ q.hi.tensor r.lo := by
  induction q using span_induction
  induction r using span_induction with
  | h B j u hj hu =>
    rw [tensor_span, span_pull, pull_cyl _ _ hu, Mor.push_sup, Sb.push_tensor, Sb.push_tensor,
      Mor.push_top, Mor.push_top, span_pull, span_hi, span_hi, span_lo]

theorem tensor_lo :
    (q.tensor r).lo = q.lo.tensor r.hi ⊔ q.hi.tensor r.lo := by
  simpa using q.tensor_pull_cyl r ⊥

end

variable [Tensor C] [TensorExact C] (q : Sq X Y)

theorem square_lunit :
    ((refl (tUnit C)).tensor q).Square q (tLUnit X).hom (tLUnit Y).hom := by
  induction q using span_induction
  erw [refl_as_span, tensor_span]
  exact square_span _ (tLUnit_nat _) (tLUnit_nat _)

theorem square_runit :
    (q.tensor (refl (tUnit C))).Square q (tRUnit X).hom (tRUnit Y).hom := by
  induction q using span_induction
  erw [refl_as_span, tensor_span]
  exact square_span _ (tRUnit_nat _) (tRUnit_nat _)

end OAI.NumberTheory.Langlands.Sq


namespace OAI.NumberTheory.Langlands.AF.Exact

open scoped Ac

variable {C D : Ac} [Abel C] [Abel D] [SemTensor C] [SemTensor D]
  [TensorExact C] [TensorExact D]
  {X X' Y Y' : C} {F : STFun C D} (h : F.Exact)
  (q : Sq X Y) (r : Sq X' Y')

theorem square_sq_tensor_hom :
    ((h.sq q).tensor (h.sq r)).Square (h.sq (q.tensor r))
      (F.mul X X').hom (F.mul Y Y').hom := by
  induction q using Sq.span_induction
  induction r using Sq.span_induction
  simp only [Sq.tensor_span, sq_span]
  exact Sq.square_span _ (F.mul_nat ..) (F.mul_nat ..)

theorem square_sq_tensor_inv :
    (h.sq (q.tensor r)).Square ((h.sq q).tensor (h.sq r))
      (F.mul X X').inv (F.mul Y Y').inv := by
  induction q using Sq.span_induction
  induction r using Sq.span_induction
  simp only [Sq.tensor_span, sq_span]
  exact Sq.square_span _ (F.mul_inv_nat ..) (F.mul_inv_nat ..)

end OAI.NumberTheory.Langlands.AF.Exact
