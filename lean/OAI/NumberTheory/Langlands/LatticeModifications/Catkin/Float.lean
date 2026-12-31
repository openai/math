module

import OAI.NumberTheory.Langlands.LatticeModifications.Take.Hats
public import OAI.NumberTheory.Langlands.LatticeModifications.Catkin.Program
public import OAI.NumberTheory.Langlands.LatticeModifications.CampusTake
import OAI.NumberTheory.Langlands.LatticeModifications.Frac

/-!
# Deletion builds paired stock

Take every deleted worker of the station. Delete simultaneously at
all shops, hence no choices depend on the individual order (or ballot).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Catkin

open Link Tags.String MGL Filter Insertion FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {L : Patch l} {h : L.Fit} {K : Type*} {M : Program h K}
  {I : Type*} {U : UFrame I} {q : ℕ → S.QuakeShape} {r : Station I l q}
  {A : Badges} {d δ : ℝ} {a : L.Around d δ r A}
  {Ω : Set (Offset S.n F)} {ρ : ℝ}

open Rates Engine _root_.Topology Patch

variable {t : ℝ} (D : L.Deletion r A δ t)

def batch : Take where
  badges := D.core
  workers b j := !(D.keep b j)

lemma split : (batch D).Splits A ⊤ D.keep where
  sub := D.sub
  either_iff b _ j := by
    change true = true ↔ (b ∈ D.core ∧ (!(D.keep b j)) = true) ∨ _
    by_cases hb : b ∈ D.core
    · cases D.keep b j <;> simp [hb]
    · rw [D.outside _ hb]
      exact iff_of_true rfl (.inr rfl)
  exclusive b _ j := by
    change (!(D.keep b j)) = true → _
    cases D.keep b j <;> simp

lemma width_batch (b) : WorkerSet.width ((batch D).workers b) =
    1 - WorkerSet.width (D.keep b) := by
  let f := D.keep b
  let g : WorkerSet := fun j => !(f j)
  have e : g ⊔ f = ⊤ := by
    funext j; change (!(f j)) ⊔ f j = true; cases f j <;> rfl
  change WorkerSet.width g = 1 - WorkerSet.width f
  rw [eq_sub_iff_add_eq, ← WorkerSet.width_sup, e, WorkerSet.width_top]
  exact fun j => by simp [g]

abbrev stock (m : Micro) := (batch D).stock r.x m

abbrev tag (h : L.Fit) (m : Micro) : (stock D m).Leaf → L.Shop :=
  fun i => route h i.1.val.col

lemma batch_total (h : L.Fit) (e : L.Shop) :
    ∑ b : D.core with route h b.val.col = e,
      ((r.x b).width * WorkerSet.width ((batch D).workers b)) / Fintype.card S.clock.Variant =
    t * L.till e := by
  rw [← Finset.sum_div, till, ← mul_div_assoc, ← D.deletes_shop h e]
  simp_rw [width_batch D]
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_attach D.core]
  simp

lemma microphone (h : L.Fit) (p : 0 < t) (hr : r.Valid U A) :
    ∃ m : I → Micro, BigMicro U m ∧ ∀ i, (batch D).Uniform (r.lens i) (m i) := by
  have ne : D.core.Nonempty := by
    have e := D.deletes_shop h (center h false)
    by_contra! hem
    simp [hem,p.ne', (shop_pos _).ne'] at e
  obtain ⟨b,hb⟩ := ne
  exact ⟨fun i => r.micro i b, hr.flight.big b (D.sub hb), fun i c hc => D.micro c hc b hb i⟩

namespace Program

/-- On-site spending, still using ideal width totals. -/
structure Afloat (M : Program h K) (B : ℝ) : Prop where
  regular (k i) : (M.o k i).Regular p M.D M.L₀ B
  sum (k) : ∑ i, (M.o k i).dose ≤ B
  spends (k e) :
    (1+B⁻¹) * ∑ i, (M.o k i).dose * (M.o k i).use e < (1-M.a)*L.till e.1

lemma Good.afloat [Finite K] (g : M.Good) :
    ∀ᶠ B in atTop, M.Afloat B := by
  have reg : ∀ᶠ B in atTop, ∀ k i, (M.o k i).Regular p M.D M.L₀ B := by
    refine eventually_all.mpr fun k => eventually_all.mpr fun i => ?_
    obtain ⟨B,p,r⟩ := g.regular k i
    exact (eventually_ge_atTop B).mono fun _ le => {
      nonneg := r.nonneg
      tax := Set.Icc_subset_Icc (by simpa [one_div] using one_div_le_one_div_of_le p le) le r.tax
      range := r.range
      pad := r.pad
      limit := fun j => Set.Icc_subset_Icc_right le (r.limit j)
    }
  have s : ∀ᶠ B in atTop, ∀ k, ∑ i, (M.o k i).dose ≤ B :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  have spend : ∀ᶠ B in atTop, ∀ k e,
      (1+B⁻¹) * ∑ i, (M.o k i).dose * (M.o k i).use e < (1-M.a)*L.till e.1 :=
    eventually_all.mpr fun k => eventually_all.mpr fun e =>
      ((tendsto_const_nhds.add tendsto_inv_atTop_zero).mul tendsto_const_nhds).eventually
        (gt_mem_nhds (by simpa using g.spend k e))
  filter_upwards [reg,s,spend] with _ a b c
  exact ⟨a,b,c⟩

lemma Afloat.requests {v : PieSeason} (af : M.Afloat v.B)
    {m : I → Micro} (big : BigMicro U m)
    (D : L.Deletion r A δ (1-M.a)) (k) :
    ∀ᶠ i in U.f, Tiara.Request p M.D v M.L₀ (tag D h (m i)) (M.o k) := by
  have c : ∀ᶠ i in U.f, ∀ e,
      (1+v.B⁻¹) * ∑ j, (M.o k j).dose * (M.o k j).use e ≤
        capacity S.clock (tag D h (m i)) e.1 := by
    refine eventually_all.mpr fun e =>
      ((batch D).capacity_tends r.x big S.clock (fun b => route h b.val.col) e.1).eventually
        (le_mem_nhds ?_)
    exact (af.spends k e).trans_eq (batch_total D h e.1).symm
  filter_upwards [(batch D).often_few r.x big,c] with i f ca
  exact ⟨f, af.regular k, af.sum k, ca⟩

end Program
end OAI.NumberTheory.Langlands.LatticeModifications.Catkin
