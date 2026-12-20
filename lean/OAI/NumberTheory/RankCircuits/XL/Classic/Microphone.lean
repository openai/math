module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Echo
public import OAI.NumberTheory.RankCircuits.XL.Classic.Sheet
public import OAI.NumberTheory.RankCircuits.XL.Classic.Sturm

/-! A note as a linear combination of periods. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic
open Nat (Primes)
open Filter Auto

private theorem record {ι V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (l : ι → (V →ₗ[ℂ] ℂ)) (sep : ∀ v, (∀ i, l i v = 0) → v = 0) (z : V →ₗ[ℂ] ℂ) :
    ∃ (s : Finset ι) (c : s → ℂ), ∀ v, z v = ∑ i : s, c i * l i v := by
  classical
  obtain ⟨s,h⟩ := finite_tests l sep
  let f := LinearMap.pi (fun i : s => l i)
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr
    fun v hv => h v (fun i hi => congrFun hv ⟨i,hi⟩))
  refine ⟨s, fun i => z (g (Pi.single i 1)), fun v => ?_⟩
  have e : f v = ∑ i : s, l i v • Pi.single i (1:ℂ) := by
    ext; simp [Pi.single_apply, f]
  conv => lhs; rw [← show g (f v) = v from DFunLike.congr_fun hg v, e]
  simp [mul_comm]

namespace Music
open CongruenceSubgroup

open North

theorem microphone {p : Primes} (N : ℕ) [NeZero N] (l : Ear p) :
    ∃ (ι : Type) (_ : Fintype ι) (ls : ι → Ear p)
      (d : ι → Symb (Divs p) →ₗ[ℤ_[p]] Divs p),
    ∀ f : Music, Sheet N f → Cusp f →
      ∑ i, d i (echo (ls i) f) = listen l (note 1 f) := by
  let V := Tone.stage (Gamma1 N) ⊓ Tone.cuspSpace
  have := Tone.finite (Gamma1 N)
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective _
    (Submodule.inclusion_injective (show V ≤ _ from inf_le_left))
  let test (i : P × P) : V →ₗ[ℂ] ℂ := {
    toFun t := Tone.bars t.val i.1 i.2
    map_add' := by intros; simp
    map_smul' := by intros; simp }
  have sep (t : V) (h : ∀ i, test i t = 0) : t = 0 :=
    Subtype.ext (Tone.Cusp.bars_detect t.2.2 (Paths.ext fun x y => h (x,y)))
  obtain ⟨s,c,h⟩ := record test sep (LinearMap.proj 1 ∘ₗ Tone.notes ∘ₗ V.subtype)
  let ls (i : s) : Ear p := l ∘ₗ LinearMap.mulLeft ℤ_[p] (beam p (c i))
  refine ⟨s,inferInstance,ls, fun i => Symb.value ℤ_[p] 1 i.val.1 i.val.2, fun f hf hc => ?_⟩
  specialize h ⟨f 1,hf.tone,hc 1⟩
  change note 1 f = _ at h
  rw [h,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Symb.value_apply, echo, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe,
    Symb.push_apply, hc.periods_apply]
  change _ = l (beam p (_ * _))
  rw [map_mul]; rfl

end Music
end OAI.NumberTheory.RankCircuits.XL.Classic
