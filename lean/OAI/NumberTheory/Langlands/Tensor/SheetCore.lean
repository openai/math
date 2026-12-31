module

public import OAI.NumberTheory.Langlands.Tensor.SFormat
public import Mathlib.Basic.Countable.Basic
import Mathlib.Logic.Small.Basic

/-!
# Countable scored sheets

`Sheet X A` packages a countable placed tensor, in sparse format,
with entries in `A` and an additive real score. It is quotiented
only by relabeling (not by zero padding). This supports arbitrary
manipulation of the entries: in particular the use of sheet tensor
products with algebra or operator coefficients in preparing readings.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

variable {X A α β γ : Type}

/-- Relabeling a scored sheet preserves site data, score and entries. -/
public structure SheetRel
    (s : SFormat X α) (v : α → A)
    (t : SFormat X β) (w : β → A) (e : α ≃ β) : Prop where
  fmt : ∀ x i j, t.fmt.eqAt x (e i) (e j) ↔ s.fmt.eqAt x i j
  score : ∀ i, t.score (e i) = s.score i
  val : ∀ i, w (e i) = v i

namespace SheetRel

public theorem refl (s : SFormat X α) (v : α → A) :
    SheetRel s v s v (.refl α) :=
  ⟨fun _ _ _ => .rfl, fun _ => rfl, fun _ => rfl⟩

variable {s : SFormat X α} {v : α → A} {t : SFormat X β} {w : β → A}
  {e : α ≃ β} {r : SFormat X γ} {u : γ → A} {f : β ≃ γ}

public theorem symm (h : SheetRel s v t w e) : SheetRel t w s v e.symm where
  fmt x i j := by rw [← h.fmt, e.apply_symm_apply, e.apply_symm_apply]
  score i := by rw [← h.score, e.apply_symm_apply]
  val i := by rw [← h.val, e.apply_symm_apply]

public theorem trans (h : SheetRel s v t w e) (k : SheetRel t w r u f) :
    SheetRel s v r u (e.trans f) :=
  ⟨fun x i j => (k.fmt x _ _).trans (h.fmt x i j),
   fun i => (k.score _).trans (h.score i), fun i => (k.val _).trans (h.val i)⟩

end SheetRel

private structure Box (X A : Type) where
  {idx : Type}
  [c : Countable idx]
  shape : SFormat X idx
  val : idx → A

private def boxRel (X A : Type) : Setoid (Box X A) where
  r a b := ∃ e, SheetRel a.shape a.val b.shape b.val e
  iseqv := ⟨fun _ => ⟨_, .refl ..⟩, fun ⟨_,h⟩ => ⟨_, h.symm⟩, fun ⟨_,h⟩ ⟨_,k⟩ => ⟨_, h.trans k⟩⟩

private instance smallBox : Small.{0} (Quotient (boxRel X A)) := by
  let q : (Σ I : Set ℕ, SFormat X I × (I → A)) → Quotient (boxRel X A) :=
    fun d => Quotient.mk _ (.mk d.2.1 d.2.2)
  apply small_of_surjective (f := q)
  intro x
  induction x using Quotient.ind with
  | _ s =>
    let := s.c
    obtain ⟨f, hf⟩ := Countable.exists_injective_nat s.idx
    let e := (Equiv.ofInjective f hf).symm
    exact ⟨⟨_, s.shape.pull e.toEmbedding, s.val ∘ e⟩,
      Quotient.sound ⟨e, fun _ _ _ => .rfl, fun _ => rfl, fun _ => rfl⟩⟩

/-- Countable scored sheets in sites `X`, with entries in `A`. -/
public def Sheet (X A : Type) : Type := Shrink.{0} (Quotient (boxRel X A))

namespace Sheet

private def rep : Quotient (boxRel X A) ≃ Sheet X A := equivShrink _

public def mk [Countable α] (s : SFormat X α) (v : α → A) : Sheet X A :=
  rep (Quotient.mk _ (.mk s v))

@[elab_as_elim]
public theorem inductionOn {motive : Sheet X A → Prop}
    (x : Sheet X A)
    (mk : ∀ {α} [Countable α] (s : SFormat X α) (v : α → A), motive (mk s v)) :
    motive x := by
  obtain ⟨q, rfl⟩ := rep.surjective x
  induction q using Quotient.ind with
  | _ b => exact @mk _ b.c b.shape b.val

public theorem mk_eq_mk [Countable α] [Countable β]
    {s : SFormat X α} {v : α → A} {t : SFormat X β} {w : β → A} :
    mk s v = mk t w ↔ ∃ e, SheetRel s v t w e :=
  rep.injective.eq_iff.trans Quotient.eq


public theorem reindex [Countable α] [Countable β]
    {s : SFormat X α} {v : α → A} {t : SFormat X β} {w : β → A} (e : α ≃ β)
    (fmt : ∀ x i j, t.fmt.eqAt x (e i) (e j) ↔ s.fmt.eqAt x i j)
    (score : ∀ i, t.score (e i) = s.score i)
    (val : ∀ i, w (e i) = v i) :
    mk s v = mk t w :=
  mk_eq_mk.mpr ⟨e, fmt, score, val⟩

private def out (x : Sheet X A) : Box X A := (rep.symm x).out

public def idx (x : Sheet X A) : Type := x.out.idx
public instance (x : Sheet X A) : Countable x.idx := x.out.c
public def shape (x : Sheet X A) : SFormat X x.idx := x.out.shape
public def val (x : Sheet X A) : x.idx → A := x.out.val

@[simp] public theorem mk_out (x : Sheet X A) : mk x.shape x.val = x := by
  change rep (Quotient.mk _ ((rep.symm x).out)) = x
  rw [Quotient.out_eq, rep.apply_symm_apply]

public theorem rel [Countable α] {x : Sheet X A} {s : SFormat X α} {v : α → A}
    (h : mk s v = x) : ∃ e, SheetRel x.shape x.val s v e :=
  mk_eq_mk.mp ((mk_out x).trans h.symm)

end Sheet
end OAI.NumberTheory.Langlands.Tensor
