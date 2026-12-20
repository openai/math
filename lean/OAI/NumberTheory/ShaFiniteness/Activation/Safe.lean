module

public import OAI.NumberTheory.ShaFiniteness.FS.BranchAPI
public import OAI.NumberTheory.ShaFiniteness.Op.Division

/-! Gate-supported, locally integral rational branch operators. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Script

open OAI.NumberTheory.RankCircuits NSA

variable {D : Script} {q : Nat.Primes} {u : FinEmb D.K q}
  {H : Subgroup Gate} {A B : D.Bop}

def Bop.Safe (A : D.Bop) (H : Subgroup Gate) : Prop :=
  ∀ σ, (A σ).Supported H

/-- Specializable at a horizontal place, also with modifications adapted to H. -/
structure Bop.Valid (A : D.Bop) (u : FinEmb D.K q) (H : Subgroup Gate) : Prop where
  rat : A.Rat
  integral : A.IntegralAt u
  safe : A.Safe H

namespace Bop

lemma safe_top (A : D.Bop) : A.Safe ⊤ := by
  intro σ
  change (A σ).Supported Set.univ
  standardize; simp

lemma Pure.safe (h : A.Pure) (H) : A.Safe H :=
  fun σ => Op.Supported.mono (h σ) (Set.singleton_subset_iff.mpr H.one_mem)

lemma Safe.mul (a : A.Safe H) (b : B.Safe H) : (A*B).Safe H := by
  intro σ
  apply ((a σ).mul (b σ)).mono
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact H.mul_mem hx hy

lemma Safe.add (a : A.Safe H) (b : B.Safe H) : (A+B).Safe H :=
  fun σ => (a σ).add (b σ)

lemma Safe.sub (a : A.Safe H) (b : B.Safe H) : (A-B).Safe H :=
  fun σ => (a σ).sub (b σ)


lemma Valid.add (a : A.Valid u H) (b : B.Valid u H) : (A+B).Valid u H :=
  ⟨a.rat.add b.rat, fun σ => (a.integral σ).add (b.integral σ), a.safe.add b.safe⟩

lemma Valid.mul (a : A.Valid u H) (b : B.Valid u H) : (A*B).Valid u H :=
  ⟨a.rat.mul b.rat, fun σ => (a.integral σ).mul (b.integral σ), a.safe.mul b.safe⟩

lemma Valid.sub (a : A.Valid u H) (b : B.Valid u H) : (A-B).Valid u H :=
  ⟨a.rat.sub b.rat, fun σ => (a.integral σ).sub (b.integral σ), a.safe.sub b.safe⟩

lemma Good.valid (a : A.Good) (h : A.Safe H) (u : FinEmb D.K q) : A.Valid u H :=
  ⟨a.rat,a.integralAt u,h⟩

lemma Valid.zero : (0 : D.Bop).Valid u H :=
  Good.valid (fun _ => Op.good_zero) (Pure.safe (fun _ => Op.pure_zero) _) _

lemma Valid.one : (1 : D.Bop).Valid u H :=
  Good.valid (fun _ => Op.good_one) (Pure.safe (fun _ => Op.pure_one) _) _

lemma Valid.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, (f i).Valid u H) : (∑ i ∈ s, f i).Valid u H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using Valid.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)


variable {d : ℝ}

lemma DivAt.mul_left (a : A.DivAt u d) (b : B.IntegralAt u) : (B*A).DivAt u d :=
  fun σ => (a σ).mul_left (b σ)

lemma DivAt.mul_right (a : A.DivAt u d) (b : B.IntegralAt u) : (A*B).DivAt u d :=
  fun σ => (a σ).mul_right (b σ)

lemma DivAt.sum {ι : Type*} (s : Finset ι) {f : ι → D.Bop}
    (h : ∀ i ∈ s, (f i).DivAt u d) : (∑ i ∈ s, f i).DivAt u d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact fun _ => Op.divAt_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact fun σ => (h.1 σ).add (ih h.2 σ)

lemma Valid.scale (a : A.Valid u H) (b : A.DivAt u d) :
    (D.lift (D.pow q (-d)) * A).Valid u H :=
  ⟨(D.rat_lift (D.rat_pow ..)).mul a.rat, b,
    (Pure.safe (fun _ => (D.scalar_pow ..).pure) H).mul a.safe⟩

end Bop

lemma valid_vert {A : D.R} (a : A.Good D.n) (p : A.Pure) : (D.lift A).Valid u H :=
  (D.good_lift a).valid (Bop.Pure.safe (fun _ => p) H) u

lemma valid_mask (f : IPred D.S) : (D.lift (Op.mask f)).Valid u H :=
  valid_vert (Op.good_mask _) (Op.pure_mask _)

end OAI.NumberTheory.ShaFiniteness.Script
