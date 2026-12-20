module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Transport
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Primary
public import OAI.NumberTheory.RankCircuits.XL.Auto.Localized
/- Following Taylor–Wiles et al. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber
open Auto North
open Nat (Primes)
open Filter
open scoped Topology

/-! Lowering map preserves Hecke localization. -/

variable {p q : Primes}
variable {M : Type} [AddCommGroup M] [DistribMulAction GA M] [DistribMulAction GQ M]
variable {N : Type} [AddCommGroup N] [DistribMulAction GA N] [DistribMulAction GQ N]
variable {x y : M}


lemma Shallow.hec [SMulCommClass GA GQ M]
    (hx : Shallow q x) {l} (ne : q ≠ l) :
    Shallow q (Hec l x) := by
  rw [Hec_formula]
  exact sum fun _ _ => hx.away (evG_hereG_ne ne _)

lemma Runoff.hec [SMulCommClass GA GQ M] {f : M → M} (h : Runoff q f)
    {l} (ne : q ≠ l) (hx : Shallow q x) :
    f (Hec l x) = Hec l (f x) := by
  rw [Hec_formula, Hec_formula, h.sum (fun _ _ => hx.away (evG_hereG_ne ne _))]
  exact Finset.sum_congr rfl fun _ _ => h.away (evG_hereG_ne ne _) hx

section

open Analytic.Primary

variable [Module ℤ_[p] M] {f : M → M}
variable (tor : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0)
include tor

lemma Shallow.smul (hx : Shallow q x) (a : ℤ_[p]) : Shallow q (a • x) := by
  obtain ⟨k,h⟩ := tor x
  rw [smul_eq_residue a h]
  exact hx.nsmul _

lemma Runoff.smul (h : Runoff q f) (a : ℤ_[p]) (hx : Shallow q x) :
    f (a • x) = a • f x := by
  obtain ⟨k,e⟩ := tor x
  rw [smul_eq_residue a e, h.nsmul _ hx]
  exact (smul_eq_residue a (by rw [← h.nsmul _ hx, e, h.zero])).symm

lemma Runoff.localized [SMulCommClass GA GQ M] [SMulCommClass GA ℤ_[p] M]
    (h : Runoff q f) (hx : Shallow q x)
    {t} (hl : Localized p t x) :
    Localized p t (f x) := by
  filter_upwards [hl, eventually_cofinite_ne q] with l hz ne
  have step (n : ℕ) : Shallow q ((deviation p t l ^ n) x) ∧
      f ((deviation p t l ^ n) x) = (deviation p t l ^ n) (f x) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      have hy := ih.1.hec ne.symm
      have hz := ih.1.smul tor (t l)
      simp only [pow_succ', Module.End.mul_apply, deviation_apply]
      refine ⟨hy.sub hz, ?_⟩
      rw [h.sub hy hz, h.hec ne.symm ih.1, h.smul tor _ ih.1, ih.2]
  obtain ⟨n, hn⟩ := hz
  exact ⟨n, by rw [← (step n).2, hn, h.zero]⟩

end

variable {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
variable (j : F)
variable (aj : ∀ (g : GA) (x : M), j (g • x) = g • j x)
variable (gj : ∀ (s : GQ) (x : M), j (s • x) = s • j x)


include aj gj in
lemma Case.submodule
    [SMulCommClass GA GQ M] [SMulCommClass GA GQ N]
    [Module ℤ_[p] N] [SMulCommClass GA ℤ_[p] N]
    (tor : ∀ x : N, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0)
    (hj : Function.Injective j)
    {t} (ran : ∀ y, y ∈ Set.range j ↔ Centered y ∧ Localized p t y)
    {b} (h : Case q N b) :
    Case q M b := by
  refine h.pull j aj gj hj ?_
  intro f hf x hx
  obtain ⟨hc, hl⟩ := (ran (j x)).mp ⟨x, rfl⟩
  have hs := hx.map j aj gj
  exact (ran _).mpr ⟨hf.centered hs hc, hf.localized tor hs hl⟩
