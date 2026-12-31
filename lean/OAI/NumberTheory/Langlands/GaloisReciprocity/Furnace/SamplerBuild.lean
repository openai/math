module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Sampler
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Threshold
import OAI.NumberTheory.Langlands.FinLaw.Pi

/-!
# Building a finite sampler
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
open Classical

variable {ι : Type} {Ω : ι → Type} [Finite ι]

private theorem replaces_pi (p : ∀ i, FinLaw (Ω i)) : Replaces (FinLaw.pi p) := by
  intro i f
  have h := FinLaw.expect_update_pi p i (p i)
  rw [Function.update_eq_self] at h
  simp_rw [fun w => FinLaw.expect_eval_pi p i (fun x => f x w)]
  simp_rw [fun v => FinLaw.expect_eval_pi p i (fun x => f (v i) (Function.update v i x))]
  rw [h]
  conv => rhs; rw [h]
  simp only [Function.update_self, Function.update_idem]
  exact FinLaw.expect_congr _ (fun _ _ => FinLaw.expect_comm _ _ _)

private theorem shift_pi (p : ∀ i, FinLaw (Ω i))
    (g : ∀ i, Equiv.Perm (Ω i)) (hg : ∀ i x, p i (g i x) = p i x) (r) :
    (FinLaw.pi p).expect (fun w => r fun i => g i (w i)) =
      (FinLaw.pi p).expect r := by
  let := Fintype.ofFinite ι
  let G := Equiv.piCongrRight g
  have he : (FinLaw.pi p).map G = FinLaw.pi p := by
    apply FinLaw.ext
    intro w
    obtain ⟨v,rfl⟩ := G.surjective w
    rw [FinLaw.map_equiv_apply, G.symm_apply_apply, FinLaw.pi_apply, FinLaw.pi_apply]
    exact Finset.prod_congr rfl fun i _ => (hg i _).symm
  simpa [he] using! (FinLaw.expect_map (FinLaw.pi p) G r).symm

public theorem exists_sampler {K : Sky} {S : Static} {F : Surface K S}
    {A : Alphabet} {P : F.Plan A} {δ : ℝ} (h : P.Valid δ) :
    Nonempty (Sampler P δ) := by
  have hd : 0 < δ^4 := pow_pos h.pos _
  obtain ⟨n,hn⟩ := exists_nat_gt (2/δ^4)
  have hp : 0 < (n : ℝ) := (by positivity : 0 < 2/δ^4).trans hn
  have : NeZero n := ⟨by exact_mod_cast hp.ne'⟩
  have hm : 2*(n:ℝ)⁻¹ ≤ δ^4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, mul_comm, ← div_le_iff₀ hd]
    exact hn.le
  choose x c lev bill rent rep using fun i a =>
    thresholds hm h.radius (h.range i a) _ (h.toll i a)
  let q := FinLaw.unif (Fin n)
  let p i := (P.law i).prod q
  exact ⟨{
    valid := h
    J := Fin n
    q := q
    cut := x
    level := lev
    cost := c
    bill := bill
    rent := rent
    represents := rep
    p := FinLaw.pi p
    replaces := replaces_pi p
    coord i r := (FinLaw.expect_eval_pi p i (fun z => r z.1 z.2)).trans
      (FinLaw.expect_prod _ _ _)
    mem w hw i := (Finset.mem_product.mp ((FinLaw.mem_support_pi p w).mp hw i)).1
    shift g hg := shift_pi p (fun i => Equiv.prodCongr (g i) (Equiv.refl _))
      (fun i a => congrArg (· * q a.2) (hg i a.1))
  }⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
