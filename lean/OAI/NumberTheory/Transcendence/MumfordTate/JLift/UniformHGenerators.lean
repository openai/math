module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import OAI.NumberTheory.Transcendence.Shared.BilinearHopf
import Mathlib.Algebra.Polynomial.Basis

/-!
# Multiplicative generation by a linear system

For a function field of one variable over an algebraically closed field,
some finite-dimensional vector space multiplicatively generates it.

Argument: filter by degree in a fixed function (and a fixed basis over
its rational function field). For f of degree n sufficiently large,
we can solve fa = bc, with a,b,c nonzero of degree less than n.
Indeed bc ∈ f · (lower degree block) is a bilinear system with
few enough equations, by the linear growth of blocks.
-/

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H

open Module Polynomial

variable {k L : Type*} [Field k] [Field L] [Algebra k L]

/-- Multiplicative generation, as an induction principle. -/
@[expose] public def Generates (V : Submodule k L) : Prop :=
  ∀ P : L → Prop, (∀ f ∈ V, P f) →
    (∀ f g, P f → P g → P (f * g)) → (∀ f, P f → P f⁻¹) → ∀ f, P f

noncomputable section

open IntermediateField

variable {ι : Type*} {x : L} (b : Basis ι k⟮x⟯ L)

private def block (n : ℕ) : Submodule k L :=
  .span k (Set.range fun i : Fin n × ι => x ^ (i.1 : ℕ) * b i.2)

private lemma mem_block (i : ι) {s n : ℕ} (hs : s < n) :
    x ^ s * b i ∈ block b n :=
  Submodule.subset_span ⟨(⟨s, hs⟩, i), rfl⟩

private lemma block_mono : Monotone (block b) := by
  intro m n h
  rw [block, Submodule.span_le]
  rintro _ ⟨⟨s,i⟩, rfl⟩
  exact mem_block b i (s.isLt.trans_le h)

private lemma shift {f : L} {n : ℕ} (h : f ∈ block b n) (s : ℕ) :
    x ^ s * f ∈ block b (s+n) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨j,i⟩, rfl⟩ := h
    rw [← mul_assoc, ← pow_add]
    exact mem_block b i (Nat.add_lt_add_left j.isLt s)
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [mul_add]; exact add_mem h₁ h₂
  | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih

private lemma block_rank [Fintype ι] (hx : Transcendental k x) (n : ℕ) :
    finrank k (block b n) = n * Fintype.card ι := by
  let p (s : ℕ) : k⟮x⟯ := ⟨x ^ s, pow_mem (mem_adjoin_simple_self k x) s⟩
  have hp : LinearIndependent k p := by
    apply LinearIndependent.of_comp k⟮x⟯.val.toLinearMap
    convert! (basisMonomials k).linearIndependent.map' (aeval x).toLinearMap
        (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx)) using 1
    ext i
    simp [p, coe_basisMonomials]
  have h := linearIndependent_smul
    (hp.comp (Fin.val : Fin n → ℕ) Fin.val_injective) b.linearIndependent
  rw [block, finrank_span_eq_card]
  · simp
  · exact h

private instance block_finite [Fintype ι] (n : ℕ) :
    FiniteDimensional k (block b n) :=
  FiniteDimensional.span_of_finite _ (Set.finite_range _)
private def blocks : Submodule k L := ⨆ n, block b n

private lemma mem_blocks {f : L} :
    f ∈ blocks b ↔ ∃ n, f ∈ block b n :=
  Submodule.mem_iSup_of_directed _ (block_mono b).directed_le

private lemma poly_mul {f : L} (h : f ∈ blocks b) (p : k[X]) :
    aeval x p * f ∈ blocks b := by
  induction p using Polynomial.induction_on' with
  | add _ _ hp hq => rw [map_add, add_mul]; exact add_mem hp hq
  | monomial s c =>
    obtain ⟨n, hn⟩ := (mem_blocks b).mp h
    rw [aeval_monomial, mul_assoc, ← Algebra.smul_def]
    exact (blocks b).smul_mem c ((mem_blocks b).mpr ⟨_, shift b hn s⟩)

private lemma clear_one (f : L) :
    ∃ p : k[X], aeval x p ≠ 0 ∧ aeval x p * f ∈ blocks b := by
  have hf : f ∈ Submodule.span k⟮x⟯ (Set.range b) := by simp
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨i,rfl⟩ := h
    refine ⟨1, by simp, (mem_blocks b).mpr ⟨1, ?_⟩⟩
    simpa using mem_block b i Nat.zero_lt_one
  | zero => exact ⟨1, by simp, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p,hp,hf⟩ := hf
    obtain ⟨q,hq,hg⟩ := hg
    refine ⟨p*q, ?_⟩
    rw [map_mul, mul_add]
    refine ⟨mul_ne_zero hp hq, add_mem ?_ ?_⟩
    · rw [mul_comm (aeval x p), mul_assoc]; exact poly_mul b hf q
    · rw [mul_assoc]; exact poly_mul b hg p
  | smul c f _ hf =>
    obtain ⟨r,s,h⟩ := (mem_adjoin_simple_iff k (c:L)).mp c.property
    change ∃ p, _ ∧ _ * ((c:L) * f) ∈ _
    rw [h]
    by_cases hs : aeval x s = 0
    · exact ⟨1, by simp, by simp [hs]⟩
    obtain ⟨p,hp,hf⟩ := hf
    refine ⟨p*s, ?_⟩
    rw [map_mul, mul_assoc, ← mul_assoc (aeval x s), mul_div_cancel₀ _ hs,
      mul_left_comm (aeval x p)]
    exact ⟨mul_ne_zero hp hs, poly_mul b hf r⟩

private lemma clear_many (S : Set L) (hS : S.Finite) :
    ∃ d : L, d ≠ 0 ∧ ∀ f ∈ S, d * f ∈ blocks b := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | @insert f S _ _ ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨p,hp,hf⟩ := clear_one b (d * f)
    refine ⟨_, mul_ne_zero hp hd, fun g hg => ?_⟩
    rw [mul_assoc]
    rcases hg with rfl|hg
    · exact hf
    · exact poly_mul b (h g hg) p
private lemma mul_blocks [_root_.Finite ι] :
    ∃ (d : L) (C : ℕ), d ≠ 0 ∧ ∀ (n : ℕ) (f g : L),
      f ∈ block b n → g ∈ block b n → d * (f * g) ∈ block b (2*n+C) := by
  let p (i : ι × ι) := b i.1 * b i.2
  obtain ⟨d,hd,h⟩ := clear_many b _ (Set.finite_range p)
  choose m hm using fun i => (mem_blocks b).mp (h _ (Set.mem_range_self i))
  obtain ⟨C,hC⟩ := Finite.exists_le m
  refine ⟨d,C,hd,fun n _ _ hf hg => ?_⟩
  induction hf, hg using Submodule.span_induction₂ with
  | mem_mem _ _ hf hg =>
    obtain ⟨⟨s,i⟩, rfl⟩ := hf
    obtain ⟨⟨t,j⟩, rfl⟩ := hg
    rw [mul_mul_mul_comm, mul_left_comm d, ← pow_add]
    exact block_mono b (by dsimp; specialize hC (i,j); omega)
      (shift b (hm (i,j)) _)
  | zero_left | zero_right => simp
  | add_left | add_right =>
    simp only [add_mul, mul_add]
    exact add_mem ‹_› ‹_›
  | smul_left =>
    rw [smul_mul_assoc, mul_smul_comm]
    exact Submodule.smul_mem _ _ ‹_›
  | smul_right =>
    rw [mul_smul_comm, mul_smul_comm]
    exact Submodule.smul_mem _ _ ‹_›

private lemma factor [IsAlgClosed k] (V W : Submodule k L)
    [FiniteDimensional k V] [FiniteDimensional k W]
    (size : finrank k W + 1 < 3 * finrank k V)
    (d f : L) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : ∀ a ∈ V, d * (f * a) ∈ W)
    (h' : ∀ a ∈ V, ∀ b ∈ V, d * (a * b) ∈ W) :
    ∃ a b c : V, f = b * (c:L) * (a:L)⁻¹ := by
  let i : V →ₗ[k] W :=
    { toFun a := ⟨d * (f * a), h a a.property⟩
      map_add' _ _ := Subtype.ext (by simp [mul_add])
      map_smul' _ _ := Subtype.ext (by simp) }
  have hi : Function.Injective i := fun _ _ e =>
    Subtype.ext (mul_left_cancel₀ hf (mul_left_cancel₀ hd (congrArg Subtype.val e)))
  let m : V →ₗ[k] V →ₗ[k] W :=
    { toFun a :=
        { toFun b := ⟨_, h' a a.property b b.property⟩
          map_add' _ _ := Subtype.ext (by simp [mul_add])
          map_smul' _ _ := Subtype.ext (by simp) }
      map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp [add_mul,mul_add])
      map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp) }
  have := i.range.finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj hi] at this
  have : Nontrivial V := finrank_pos_iff (R := k) |>.mp (by omega)
  by_contra bad
  refine (not_le_of_gt (by omega)) (Shared.hopf_bound (m.compr₂ i.range.mkQ) ?_)
  intro b c hbc
  obtain ⟨a,ha⟩ : m b c ∈ i.range := Submodule.Quotient.mk_eq_zero _ |>.mp hbc
  have e : f * a = b * (c:L) :=
    mul_left_cancel₀ hd (congrArg Subtype.val ha)
  by_cases hz : (a:L) = 0
  · rw [hz, mul_zero] at e
    simpa using mul_eq_zero.mp e.symm
  · exact (bad ⟨a,b,c,by rw [← e, mul_inv_cancel_right₀ hz]⟩).elim

private lemma gen_aux [Fintype ι] [Nonempty ι] [IsAlgClosed k]
    (hx : Transcendental k x) :
    ∃ n : ℕ, Generates (block b n) := by
  obtain ⟨d,C,hd,hm⟩ := mul_blocks b
  refine ⟨C+4, fun P h hmul hinv => ?_⟩
  have suff : ∀ n : ℕ, ∀ f ∈ block b n, P f := by
    intro n
    induction n with
    | zero => exact fun f hf => h f (block_mono b (Nat.zero_le _) hf)
    | succ n ih =>
      intro f hf
      by_cases small : n+1 ≤ C+4
      · exact h f (block_mono b small hf)
      by_cases hz : f = 0
      · exact hz.symm ▸ h 0 (zero_mem _)
      let W := block b (2*(n+1)+C)
      have size : finrank k W + 1 < 3 * finrank k (block b n) := by
        rw [block_rank b hx, block_rank b hx, ← mul_assoc]
        have e := Nat.mul_le_mul_right (Fintype.card ι) (show 2*(n+1)+C+2 ≤ 3*n by omega)
        rw [add_mul] at e
        have : 0 < Fintype.card ι := Fintype.card_pos
        omega
      have step := block_mono b (Nat.le_succ n)
      obtain ⟨a,r,s,rfl⟩ := factor _ W size d f hd hz
        (fun _ ha => hm _ _ _ hf (step ha)) (fun _ ha _ hb => hm _ _ _ (step ha) (step hb))
      exact hmul _ _ (hmul _ _ (ih _ r.property) (ih _ s.property)) (hinv _ (ih _ a.property))
  intro f
  obtain ⟨q,hq,h⟩ := clear_many b {1, f} (by simp)
  obtain ⟨n,hn⟩ := (mem_blocks b).mp (h 1 (by simp))
  obtain ⟨m,hm⟩ := (mem_blocks b).mp (h f (by simp))
  rw [mul_one] at hn
  simpa only [inv_mul_cancel_left₀ hq] using hmul _ _ (hinv _ (suff _ _ hn)) (suff _ _ hm)

/-- Multiplicative generation by a finite-dimensional system. -/
public theorem exists_generates [IsAlgClosed k] (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ L] :
    ∃ V : Submodule k L, FiniteDimensional k V ∧ Generates V := by
  have : Nonempty (Fin (finrank k⟮x⟯ L)) := ⟨⟨0,finrank_pos⟩⟩
  obtain ⟨n,h⟩ := gen_aux (finBasis k⟮x⟯ L) hx
  exact ⟨_, inferInstance, h⟩

end

end OAI.NumberTheory.Transcendence.MumfordTate.JLift.Uniform.H
