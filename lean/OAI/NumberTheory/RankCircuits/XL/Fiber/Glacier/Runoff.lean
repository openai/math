module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Tests
public import OAI.NumberTheory.RankCircuits.XL.Auto.FixedAdd
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}

section Inert
omit [DistribMulAction GA M]

lemma Inert.zero : Inert q (0 : M) := by intro _ _; simp

lemma Inert.add (hx : Inert q x) (hy : Inert q y) : Inert q (x+y) := by
  intro t ht
  rw [smul_add, hx _ ht, hy _ ht]

lemma Inert.neg (hx : Inert q x) : Inert q (-x) := by
  intro t ht
  rw [smul_neg, hx _ ht]

lemma Inert.sub (hx : Inert q x) (hy : Inert q y) : Inert q (x-y) := by
  intro t ht
  rw [smul_sub, hx _ ht, hy _ ht]

lemma Inert.localGal (hx : Inert q x) (u : GLoc q) : Inert q (loc q u • x) := by
  intro t ht
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul, ← map_inv, ← map_mul, ← map_mul]
  apply hx
  simpa [mul_assoc] using (inferInstance : (inertia q).Normal).conj_mem t ht u⁻¹

end Inert

lemma Inert.shift [SMulCommClass GA GQ M] (hx : Inert q x) (g : GA) :
    Inert q (g • x) := by intro t ht; rw [← smul_comm g, hx _ ht]

namespace Alt

lemma diff {g : GA} (e : evG q g = 1) (d : ∀ r, (evG r g).det = 1)
    (hx : Inert q x) : g • x - x ∈ Alt q M :=
  AddSubgroup.subset_closure ⟨g, e, d, x, hx, rfl⟩

lemma induction {P : M → Prop} (mem : x ∈ Alt q M)
    (diff : ∀ (g : GA), evG q g = 1 → (∀ r, (evG r g).det = 1) →
      ∀ x, Inert q x → P (g • x - x))
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y)) (neg : ∀ x, P x → P (-x)) :
    P x := by
  refine AddSubgroup.closure_induction (p := fun x _ => P x) ?_ zero
    (fun x y _ _ => add x y) (fun x _ => neg x) mem
  rintro _ ⟨_, e, d, _, hx, rfl⟩
  exact diff _ e d _ hx

lemma map {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (mem : x ∈ Alt q M) (f : F)
    (a : ∀ (g : GA) x, f (g • x) = g • f x)
    (b : ∀ (s : GQ) x, f (s • x) = s • f x) :
    f x ∈ Alt q N := by
  refine induction (P := fun z => f z ∈ _) mem ?_ ?_ ?_ ?_
  · intro g e d _ hx
    rw [map_sub, a]
    exact diff e d (by intro _ ht; rw [← b, hx _ ht])
  · simp
  · intro _ _; rw [map_add]; exact (Alt q N).add_mem
  · intro _; rw [map_neg]; exact (Alt q N).neg_mem

variable [SMulCommClass GA GQ M]

lemma inert (mem : x ∈ Alt q M) : Inert q x :=
  induction mem
    (fun _ _ _ _ hx => (hx.shift _).sub hx)
    Inert.zero (fun _ _ => Inert.add) (fun _ => Inert.neg)

lemma shift (mem : x ∈ Alt q M) (g : GA) : g • x ∈ Alt q M := by
  refine induction (P := fun z => g • z ∈ _) mem ?_ ?_ ?_ ?_
  · intro k e d x hx
    have s := diff (g := g * k * g⁻¹) (by simp [e]) (by intro; simp [d]) (hx.shift g)
    rw [← mul_smul, inv_mul_cancel_right, mul_smul] at s
    rwa [smul_sub]
  · simp
  · intro _ _; rw [smul_add]; exact (Alt q M).add_mem
  · intro _; rw [smul_neg]; exact (Alt q M).neg_mem

lemma localGal (mem : x ∈ Alt q M) (u : GLoc q) :
    loc q u • x ∈ Alt q M := by
  refine induction (P := fun z => loc q u • z ∈ _) mem ?_ ?_ ?_ ?_
  · intro k e d x hx
    rw [smul_sub, ← smul_comm k]
    exact diff e d (hx.localGal u)
  · simp
  · intro _ _; rw [smul_add]; exact (Alt q M).add_mem
  · intro _; rw [smul_neg]; exact (Alt q M).neg_mem

end Alt

namespace Shallow

lemma zero : Shallow q (0 : M) :=
  ⟨(Alt q M).zero_mem, .zero⟩

lemma add (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x+y) :=
  ⟨(Alt q M).add_mem hx.alt hy.alt, hx.fixed.add hy.fixed⟩

lemma neg (hx : Shallow q x) : Shallow q (-x) :=
  ⟨(Alt q M).neg_mem hx.alt, hx.fixed.neg⟩

lemma sub (hx : Shallow q x) (hy : Shallow q y) : Shallow q (x-y) :=
  ⟨(Alt q M).sub_mem hx.alt hy.alt, hx.fixed.sub hy.fixed⟩

variable (q M) in
def group : AddSubgroup M where
  carrier := {x | Shallow q x}
  add_mem' := add
  zero_mem' := zero
  neg_mem' := neg

lemma nsmul (hx : Shallow q x) (n : ℕ) : Shallow q (n • x) :=
  (group q M).nsmul_mem hx n

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    Shallow q (∑ i ∈ s, x i) :=
  (group q M).sum_mem hx

lemma away [SMulCommClass GA GQ M] (hx : Shallow q x)
    {g} (e : evG q g = 1) : Shallow q (g • x) :=
  ⟨Alt.shift hx.alt g, hx.fixed.shift_of_one e⟩

end Shallow

namespace Runoff

variable {f : M → M} (h : Runoff q f)
include h

lemma zero : f 0 = 0 :=
  add_eq_right.mp ((h.add .zero .zero).symm.trans (congrArg f (add_zero _)))

lemma neg (hx : Shallow q x) : f (-x) = - f x := by
  rw [eq_neg_iff_add_eq_zero, ← h.add hx.neg hx, neg_add_cancel, h.zero]

lemma sub (hx : Shallow q x) (hy : Shallow q y) :
    f (x-y) = f x - f y := by
  rw [sub_eq_add_neg, h.add hx hy.neg, h.neg hy, ← sub_eq_add_neg]

lemma nsmul (n : ℕ) (hx : Shallow q x) : f (n • x) = n • f x := by
  induction n with
  | zero => rw [zero_smul, h.zero, zero_smul]
  | succ n ih => rw [succ_nsmul, h.add (hx.nsmul _) hx, ih, ← succ_nsmul]

lemma sum {ι : Type*} {x : ι → M} {s : Finset ι}
    (hx : ∀ i ∈ s, Shallow q (x i)) :
    f (∑ i ∈ s, x i) = ∑ i ∈ s, f (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | @insert a s ha ih =>
    rw [Finset.forall_mem_insert] at hx
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add hx.1 (Shallow.sum hx.2), ih hx.2]

end Runoff
