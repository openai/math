module

public import OAI.NumberTheory.Langlands.Recording.Layers
import OAI.NumberTheory.Langlands.AFBasic

public section

namespace OAI.NumberTheory.Langlands.Recording.Layers

open scoped Ac
open Set

variable {C D : Ac} [Abel C] [Abel D] {X : C} {L : Type} [Finite L] (P : Layers X L)

lemma span_le (s : Set L) (T : Sb X) : P.span s ≤ T ↔ ∀ l ∈ s, (P.inc l).range ≤ T := by
  simp [span]

lemma span_mono : Monotone P.span :=
  fun _ _ h => (P.span_le ..).mpr fun _ hx => (P.span_le ..).mp le_rfl _ (h hx)

@[simp] lemma span_empty : P.span ∅ = ⊥ := by
  simp [span]

@[simp] lemma span_singleton (l : L) : P.span {l} = (P.inc l).range := by
  simp [span]

lemma span_insert (l : L) (s : Set L) : P.span (insert l s) = (P.inc l).range ⊔ P.span s := by
  refine eq_of_forall_ge_iff fun _ => ?_
  simp [P.span_le]

lemma span_map {f : AF C D} (hf : f.Exact) (s : Set L) : (P.map f).span s = f.sub (P.span s) := by
  induction s, s.toFinite using Finite.induction_on with
  | empty => simp
  | @insert i t _ _ ih =>
    rw [span_insert, ih, span_insert, hf.sub_sup, hf.sub_range]
    rfl

variable [LinearOrder L]

lemma cut_map {f : AF C D} (hf : f.Exact) (l : L) (S : Sb X) :
    (P.map f).cut l (f.sub S) = f.sub (P.cut l S) := by
  rw [cut, cut, span_map _ hf, hf.sub_push, hf.sub_pull, hf.sub_sup]
  rfl

variable {P}

lemma Valid.map (h : P.Valid) {f : AF C D} (hf : f.Exact) : (P.map f).Valid where
  top := by rw [span_map _ hf, h.top]; simp
  epic l := hf.map_epic (h.epic l)
  kernel l := by
    rw [span_map _ hf]
    change (f.map (P.inc l)).pull _ = (f.map (P.read l)).ker
    rw [← hf.sub_pull, h.kernel, hf.sub_ker]

lemma Valid.cut_top (h : P.Valid) (l : L) : P.cut l ⊤ = ⊤ := by
  simp [cut, (h.epic l).range]

lemma Valid.cut_bot (h : P.Valid) (l : L) : P.cut l ⊥ = ⊥ := by
  simp [cut, h.kernel]

section Two

variable {U V : C} {i : Mor U X} {p : Mor X V}

private lemma iio_true : Iio true = {false} := by
  ext b; cases b <;> simp

lemma valid_two (h : ShortExactA i p) : (two i p).Valid where
  top := by
    rw [show Set.univ = insert true {false} by ext b; cases b <;> simp, span_insert]
    change (aid X).range ⊔ _ = _
    simp
  epic
    | false => by change (aid U).Epic; exact fun x => ⟨x, by simp⟩
    | true => h.epic
  kernel
    | false => by
      rw [show Iio false = ∅ from Iio_bot, span_empty]
      change i.pull ⊥ = (aid U).ker
      simp [h.monic.ker]
    | true => by
      rw [iio_true, span_singleton]
      change (aid X).pull i.range = p.ker
      simp [h.exact.range]

lemma cut_two_false (S : Sb X) : (two i p).cut false S = i.pull S := by
  rw [cut, show Iio false = ∅ from Iio_bot, span_empty, sup_bot_eq]
  change (aid U).push (i.pull S) = i.pull S
  simp

lemma cut_two_true (h : ShortExactA i p) (S : Sb X) :
    (two i p).cut true S = p.push S := by
  rw [cut, iio_true, span_singleton]
  change p.push ((aid X).pull (S ⊔ i.range)) = _
  simp [h.exact.range, Mor.push_sup]

end Two

end OAI.NumberTheory.Langlands.Recording.Layers
