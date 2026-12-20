module

public import OAI.NumberTheory.ShaFiniteness.Seed.Marks
public import OAI.NumberTheory.ShaFiniteness.Section.Basic
public import OAI.NumberTheory.ShaFiniteness.Adelic.Covariant
import OAI.NumberTheory.ShaFiniteness.Section.Monomials
import OAI.NumberTheory.ShaFiniteness.Section.Pencil
import OAI.Algebra.Order.MultiplicationBounds

/-!
# Cheap sections and a disk condition

We replace high powers of marking ideals by a simple bound on qualified
disks. The bound need not apply in the whole open residue disk.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

variable {ι : Type*} {E : Geo} {p : Nat.Primes} {K L : Amb}
  {A : Pad p → ι → Pt} {k d : ℕ} {C H H' : ℝ} {f : Pt → ℂ}

abbrev OnField (E : Geo) (K : Amb) (f : Pt → ℂ) :=
  Covariant (fun g => E.auto g) K f

lemma fee_iso {e e' : Pad p} (hf : OnField E K f)
    {g : AutC} (hg : Fixes g K) (hi : PadIso e e' g) (d : ℕ) (P : Pt) :
    feeS E 1 d (.fin e') f (E.auto g P) = feeS E 1 d (.fin e) f P := by
  rw [feeS,feeS,hf _ hg,one_smul,one_smul,hi.green,World.v_fin,World.v_fin,hi]

structure Cheap (E : Geo) (K : Amb) (d : ℕ) (H : ℝ) (f : Pt → ℂ) : Prop where
  mem : f ∈ Sects E 1 d
  cov : OnField E K f
  fin {q : Nat.Primes} (e : Pad q) (P) : feeS E 1 d (.fin e) f P ≤ 1
  arch (g : AutC) (P) : feeS E 1 d (.inf g) f P ≤ exp H

structure Tight (E : Geo) (K : Amb) (A : Pad p → ι → Pt) (k d : ℕ) (H : ℝ) (f : Pt → ℂ) : Prop
    extends Cheap E K d H f where
  disk (e : Pad p) (i P) : dst E e P (A e i) ≤ rad p → feeS E 1 d (.fin e) f P ≤ rad p ^ k

lemma Cheap.mono (h : Cheap E K d H f) (hKL : K ≤ L) (hle : H ≤ H') : Cheap E L d H' f where
  mem := h.mem
  cov := Covariant.mono h.cov hKL
  fin := h.fin
  arch g P := (h.arch g P).trans (exp_le_exp.mpr hle)

lemma Tight.mono (h : Tight E K A k d H f) (hKL : K ≤ L) (hle : H ≤ H') :
    Tight E L A k d H' f where
  toCheap := h.toCheap.mono hKL hle
  disk := h.disk

lemma Tight.mul (h : Tight E K A k d H f) {n : ℕ} {g : Pt → ℂ} (h' : Cheap E K n H' g) :
    Tight E K A k (d+n) (H+H') (f*g) where
  mem := Sects.mul h.mem h'.mem
  cov := Covariant.mul h.cov h'.cov
  fin e P := by
    rw [feeS_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (h.fin e P) (feeS_nonneg ..) (h'.fin e P)
  arch σ P := by
    rw [feeS_mul,exp_add]
    exact mul_le_mul (h.arch σ P) (h'.arch σ P) (feeS_nonneg ..) (exp_pos _).le
  disk e i P hp := by
    rw [feeS_mul]
    exact (mul_le_of_le_one_right (feeS_nonneg ..) (h'.fin e P)).trans (h.disk e i P hp)

/-- Uniform exponential-in-degree cost of spanning. -/
structure CheapSpan (E : Geo) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  span (K : Amb) (d : ℕ) :
    Submodule.span ℂ {f | Cheap E K d (C*d) f} = Sects E 1 d

lemma exists_cheapSpan (E : Geo) : ∃ C, CheapSpan E C := by
  obtain ⟨C,hC,h⟩ := cheap_span_Sects E
  refine ⟨C,hC,fun K d => le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.mpr (fun _ hf => Cheap.mem hf)
  rw [← h d]
  apply Submodule.span_mono
  rintro f ⟨hf,hcov,hfin,harch⟩
  exact ⟨hf,Covariant.mono hcov bot_le,fun e => hfin _ e, harch⟩

lemma CheapSpan.free (h : CheapSpan E C) (K : Amb) (hd : 2 ≤ d) (P : Pt) :
    ∃ f, Cheap E K d (C*d) f ∧ f P ≠ 0 :=
  Sects.free_of_span (h.span K d) (by simpa) P

def TightSpan (E : Geo) (K : Amb) (A : Pad p → ι → Pt) (k d : ℕ) (H : ℝ) : Prop :=
  Submodule.span ℂ {f | Tight E K A k d H f} = Sects E 1 d

private lemma tightSpan_mk
    (h : Sects E 1 d ≤ Submodule.span ℂ {f | Tight E K A k d H f}) :
    TightSpan E K A k d H :=
  le_antisymm (Submodule.span_le.mpr fun _ hf => (Tight.toCheap hf).mem) h

lemma TightSpan.mono (h : TightSpan E K A k d H) (hle : H ≤ H') :
    TightSpan E K A k d H' := by
  apply tightSpan_mk
  rw [← h]
  exact Submodule.span_mono fun _ hf => Tight.mono hf le_rfl hle

/-- Ordinary spanning, by multiplying through by a scalar. -/
lemma CheapSpan.trivial (h : CheapSpan E C) (K : Amb) (A : Pad p → ι → Pt) (k d : ℕ) :
    TightSpan E K A k d (k * log p.val + C*d) := by
  apply tightSpan_mk
  rw [← h.span K d, Submodule.span_le]
  intro f hf
  change Cheap E K d (C*d) f at hf
  have hp : 0 < (p.val:ℝ) := Nat.cast_pos.mpr p.property.pos
  have hne : (p.val : ℂ)^k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne')
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hne]
  refine Submodule.subset_span ?_
  refine ⟨⟨Submodule.smul_mem _ _ hf.mem,
    Covariant.smul hf.cov (K.pow_mem (K.natCast_mem p.val) k), ?_, ?_⟩, ?_⟩
  · intro q e P
    rw [feeS_smul,map_pow]
    have hn : (World.fin e).v (p.val : ℂ) ≤ 1 := by mist only
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (pow_le_one₀ ((World.fin e).v.nonneg _) hn) (feeS_nonneg ..) (hf.fin e P)
  · intro σ P
    rw [feeS_smul,map_pow,World.inf_nat,exp_add,exp_nat_mul,exp_log hp]
    exact mul_le_mul_of_nonneg_left (hf.arch σ P) (pow_nonneg hp.le _)
  · intro e i P _
    rw [feeS_smul,map_pow,World.v_p]
    exact mul_le_of_le_one_right (pow_nonneg (rad_pos p).le _) (hf.fin e P)

/-- Grow a free subsystem to a spanning set in a higher degree. -/
lemma CheapSpan.pencil (h : CheapSpan E C)
    (hfree : ∀ P, ∃ f, Tight E K A k d H f ∧ f P ≠ 0)
    {n : ℕ} (hd : 0 < d) (hn : d < n) :
    TightSpan E K A k (d+n) (H + C*n) := by
  apply tightSpan_mk
  rw [← Sects.pencil_span {f | Tight E K A k d H f} _
    (fun _ hf => (Tight.toCheap hf).mem) hfree (h.span K n) (by simpa) hn]
  apply Submodule.span_mono
  rintro _ ⟨f,hf,g,hg,rfl⟩
  exact Tight.mul hf hg

end Seed
end OAI.NumberTheory.ShaFiniteness
