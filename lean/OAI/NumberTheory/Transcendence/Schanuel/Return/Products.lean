module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Projection
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Blocks
public import OAI.Analysis.QuasiAdditivePi
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Contractions

/-!
# Products for the return projector

The obvious horizontal product rules also have an important vertical converse:
if a twin state is fixed by a vertical **reflection**, it splits, i.e. is
itself a vertical product. This file proves this for the bus at any bit-width
over a mantle. The obstruction before passing to the mesoscopic scale is that
the doubled coordinate projection, rather than the projection itself,
preserves the state.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth LimitState Register Filter
open scoped Alphabet

variable {ι α β : Type} {B : ScaledFamily ι} {n : ι → ℕ}

namespace Return

/-! ## Horizontal products of fixed states -/

variable [StateSpace.Facts] [Finite α] [Finite β]
variable {s : RotationTree ι GaussianGL → Prop}
local notation "X" => Register B n (α ⊕ α)
local notation "Y" => Register B n (β ⊕ β)

theorem MetricFixed.reindex {x : X} (hx : MetricFixed s x) (e : α ≃ β) :
    MetricFixed s (Register.reindex (e.sumCongr e) x) := by
  intro p hp
  rw [paint_reindex, Register.reindex, Register.reindex, sq_relabel (.addEquiv _)]
  exact hx p hp

theorem sq_braid (x x' : X) (y y' : Y) :
    sq (braid x y) (braid x' y') = sq x x' + sq y y' := by
  rw [braid_rel, braid_rel, sq_relabel (.addEquiv _), sq_pack]

theorem MetricFixed.braid {x : X} {y : Y} (hx : MetricFixed s x) (hy : MetricFixed s y) :
    MetricFixed s (Return.braid x y) := by
  intro p hp
  rw [paint_braid, sq_braid, hx p hp, hy p hp, add_zero]

theorem braid_pair (x x' : Register B n α) (y y' : Register B n β) :
    braid (pair x x') (pair y y') = pair (pair x y) (pair x' y') :=
  reindex_shuffle_pair ..

theorem MetricFixed.hpair {x x' : Register B n α} {y y' : Register B n β}
    (hx : MetricFixed s (pair x x')) (hy : MetricFixed s (pair y y')) :
    MetricFixed s (pair (pair x y) (pair x' y')) := by
  rw [← braid_pair]
  exact hx.braid hy

end Return

/-! ## Dropping the 2 -/

namespace Bits

/-- Bit rotation to the left: a permutation near doubling. -/
def rol : (n : ℕ) → Equiv.Perm (Bits n)
  | 0 => Equiv.refl _
  | m+1 =>
    ((chart m 1 rfl).trans (Equiv.prodComm ..)).trans (chart 1 m (Nat.add_comm ..)).symm

theorem rol_succ (m : ℕ) (x : Bits (m+1)) :
    rol (m+1) x = (cut m 1 x).val + (x + x) := by
  rw [rol, Equiv.trans_apply, chart_symm_apply]
  change place 0 _ (cut m 1 x) + high _ (low _ x) = _
  rw [place, pow_zero, one_mul]
  congr 1
  obtain ⟨z, rfl⟩ : ∃ z : ℤ, (z : Bits (m+1)) = x :=
    ⟨x.val, by simp⟩
  rw [map_intCast, high_intCast, show m + 1 - m = 1 by omega, pow_one, two_mul]

theorem rol_near (M : DigitScale ι) (n : ι → ℕ) :
    M.Near (fun i => (rol (n i) : Bits (n i) → _)) (fun _ x => x + x) := by
  apply Scale.Thin.of_encard_bound (fun _ => 2) (M.eval_const _).le
  have bd (k) :
      (Set.range (fun x : Bits k => rol k x - (x + x))).encard ≤ ↑(2 : ℕ) := by
    refine le_trans (Set.encard_mono (b := Set.range (fun b : Bits 1 => (b.val : Bits k))) ?_) ?_
    · rintro _ ⟨x, rfl⟩
      cases k with
      | zero => exact ⟨0, Subsingleton.elim (α := ZMod 1) ..⟩
      | succ m => exact ⟨cut m 1 x, by simp [rol_succ]⟩
    · rw [← Set.image_univ]
      refine le_trans (Set.encard_image_le ..) ?_
      simp [Bits]
  exact .of_forall fun _ => bd _

end Bits

namespace ComplexDigits

def rol (n : ℕ) (α : Type) : Equiv.Perm (ComplexDigits n α) :=
  Equiv.piCongrRight fun _ => (Bits.rol n).prodCongr (Bits.rol n)

theorem rol_near (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :
    M.Near (fun i => (rol (n i) α : ComplexDigits (n i) α → _)) (fun _ x => x + x) :=
  .pi fun a =>
    ((Bits.rol_near M n).comp_right (fun i (x : ComplexDigits (n i) α) => (x a).1)).pair
    ((Bits.rol_near M n).comp_right (fun i (x : ComplexDigits (n i) α) => (x a).2))

end ComplexDigits

variable [StateSpace.Facts]

theorem Register.map_add_self_iff (M : DigitScale ι) [Finite α]
    {X : ι → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    {a : LimitState M.toScaledFamily X} {b : Register M.toScaledFamily n α} {f : ∀ i, X i → ComplexDigits (n i) α} :
    Map (fun i x => f i x + f i x) a b ↔ Map f a b := by
  refine ⟨fun h => ?_, fun h => h.add h⟩
  have hn := ComplexDigits.rol_near M n α
  have hr := ((map_self b).add (map_self b)).of_near hn.symm
  have he : M.QuasiAdditiveEquiv (fun i => ComplexDigits.rol (n i) α) := hr.quasi
  have h₁ := h.of_near (hn.symm.comp_right f)
  rw [← relabel_eq_of_length he hr le_rfl, map_to_relabel he] at h₁
  simpa only [Equiv.symm_apply_apply] using h₁

/-! ## Reflection and splitting -/

namespace Growth.LimitState

variable {X Q K : ι → Type}
  [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Q i)] [∀ i, AddCommGroup (K i)]
  [∀ i, Alphabet (X i)] [∀ i, Alphabet (Q i)] [∀ i, Alphabet (K i)]

/-- Splitting by a projector. -/
theorem eq_pack_grade {a : LimitState B X} (e : ∀ i, X i ≃+ Q i × K i)
    (h : Map (fun i x => (e i).symm ((e i x).1, 0)) a a) :
    relabel (fun i => (e i).symm.toEquiv)
      (pack (gradeQuotient (fun i => (e i).toEquiv) a) (gradeKernel (fun i => (e i).toEquiv) a)) = a := by
  have ht : Tile (fun i => (e i).toEquiv) := fun _ => GoodChart.of_addEquiv _
  refine relabel_eq_of_length (.addEquiv _) ?_ ?_
  · rw [map_from_pack (Scale.QuasiAdditiveEquiv.addEquiv _).quasi]
    exact ⟨(map_gradeQuotient ht).mpr h, map_incl ht a⟩
  · rw [length_pack, length_grade ht]

end Growth.LimitState

namespace Return

variable [Finite α] (M : DigitScale ι)

/-- A dimer is a vertical product iff it is fixed by the reflection. -/
theorem reflect_iff (x : Register M.toScaledFamily n (α ⊕ α)) :
    paint (.const (phase (-1) 1)) x = x ↔ ∃ a b, pair a b = x := by
  refine ⟨fun h => ?_, ?_⟩
  · rw [paint_const] at h
    have hr : Map (fun i => rotorAct (n i) α (phase (-1) 1)) x x :=
      (le_relabel (.addEquiv (fun i => rotorAdd _ _ _))).mp h.ge
    refine ⟨_, _, eq_pack_grade (fun i => ComplexDigits.binary (n i) α α) ?_⟩
    refine (map_add_self_iff M).mp (((map_self x).sub hr).congr ?_)
    intro i p
    apply (ComplexDigits.binary (n i) α α).injective
    rw [map_sub, id_eq, binary_phase, map_add, AddEquiv.apply_symm_apply]
    apply Prod.ext <;> simp [ComplexDigits.slotPhase_neg_one]
  · rintro ⟨a,b,rfl⟩
    rw [paint_phase, dye_neg_one, dye_one]

theorem Firm.exists_pair {s : RotationTree ι GaussianGL → Prop} (hs : Charged s)
    {x : Register M.toScaledFamily n (α ⊕ α)} (h : Firm s x) :
    ∃ a b, pair a b = x :=
  (reflect_iff M _).mp (h _ hs.reflect_ok)

theorem pair_fit_iff (s : RotationTree ι GaussianGL → Prop) (r : Register M.toScaledFamily n (α ⊕ α))
    (x y : Register M.toScaledFamily n α) :
    pair (fit s r x y).1 (fit s r x y).2 = press s r (pair x y) ↔
      paint (.const (phase (-1) 1)) (press s r (pair x y)) = press s r (pair x y) := by
  rw [reflect_iff M]
  constructor
  · exact fun h => ⟨_,_,h⟩
  rintro ⟨a,b,e⟩
  unfold fit
  split
  · rename_i h
    exact h.choose_spec
  · rename_i h
    exact (h ⟨⟨a,b⟩, e⟩).elim

/-! ## Further squared distance laws -/

local notation "X" => Register B n (α ⊕ α)

theorem sq_paint (p : RotationTree ι GaussianGL) (x y : X) :
    sq (paint p x) (paint p y) ≤ sq x y := by
  rw [← (paint_represents p x.represents).sq_eq (paint_represents p y.represents),
      ← sq_rep x]
  exact p.sq_applyRaw ..

variable {s : RotationTree ι GaussianGL → Prop}

theorem MetricFixed.congr {x y : X} (hx : MetricFixed s x) (h : sq x y = 0) : MetricFixed s y :=
  fun p hp => sq_trans
    (le_antisymm ((sq_paint p y x).trans_eq ((sq_comm y x).trans h)) (sq_ge_zero ..))
    (sq_trans (hx p hp) h)

theorem MetricFixed.shift {x : X} (hx : MetricFixed s x) (t : ℝ) : MetricFixed s (x.shift t) := by
  intro p hp
  rw [paint_shift, sq_shift_shift]
  exact hx p hp

end Return

end OAI.NumberTheory.Transcendence.Schanuel
