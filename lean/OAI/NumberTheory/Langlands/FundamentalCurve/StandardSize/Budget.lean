module

public import OAI.NumberTheory.Langlands.ShadowBase
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
import all OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Padding
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Size

/-!
# The pre-duplication palette inventory

The cardinal convention of fc:stack:chart counts colors and finite-word rings before
duplicating rows (it cannot count all duplicate row-indexed words separately and
still be strictly dominated). Take every ordered color list and the ring elements of
one realizing word, in addition to all colors themselves. Any two realizations
are interchangeable under row symmetries; the ring is nonempty so the σ-type counts
the words too.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Cardinal Shadow

variable {k W : Type} [CommRing k] {P : Pool W}
variable {M : Type} {m : M → Model k P} (A : Stage m) {n : ℕ}

def realize (t : Fin n → Token m) : Shadow.Place t A.color :=
  Classical.choice (Shadow.Place.nonempty_of_large _ _ (fun q => by
    rw [A.full]
    exact mk_le_aleph0.trans (aleph0_le_continuum.trans P.large.le)))

/-- Colors and elements of rings of finite words (one realization per color list). -/
def Inventory : Type :=
  Token m ⊕ (Σ n, Σ t : Fin n → Token m, A.word (Finset.univ.map (realize A t).emb))

/-- Match two realizations by a color-preserving row permutation, carrying one
word algebra onto the other (and the row map is injective). -/
theorem realize_compare {t : Fin n → Token m} (p q : Shadow.Place t A.color) :
    ∃ e : A.Rowsˣ, (∀ i, e.val (p i) = q i) ∧
      Function.Injective (A.rowMap e.val) ∧
      (A.word (Finset.univ.map p.emb)).map (A.rowMap e.val) =
        A.word (Finset.univ.map q.emb) := by
  let s := Finset.univ.map p.emb
  let f := Function.extend p q id
  have h (i : Fin n) : f (p.emb i) = q.emb i := p.injective.extend_apply ..
  obtain ⟨e,he⟩ := Shadow.Place.exists_unit A.color s f
    (by
      intro x hx y hy
      obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hy
      rw [h,h]
      intro k
      rw [q.injective k])
    (by
      intro x hx
      obtain ⟨i,-,rfl⟩ := Finset.mem_map.mp hx
      rw [h, p.keeps, q.keeps])
  have k i : e.val (p i) = q i := (he _ (Finset.mem_map.mpr ⟨i,by simp,rfl⟩)).trans (h i)
  refine ⟨e,k,A.rowMap_injective _,?_⟩
  have : Finset.univ.map q.emb = s.map e.val.emb := by
    have r : p.emb.trans e.val.emb = q.emb := by ext; exact k _
    rw [← r, ← Finset.map_map]
  rw [this]
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact A.rowMap_mem hx _
  · intro y hy
    refine ⟨_,?_,show A.rowMap e.val (A.rowMap e⁻¹.val y) = y from by
      rw [← A.rowMap_mul]; simp⟩
    have m := A.rowMap_mem hy e⁻¹.val
    rw [Shadow.Place.map_inv_val_val] at m
    exact m

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end

/-!
# Using the logarithmic cardinal bound behind the pool
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Shadow Cardinal
open scoped Ac

variable (B : Base)

/-- Logarithm of the capacity. -/
def root : Cardinal.{0} :=
  max (max 𝔠 #(B.R.C → ℝ)) (max #B.Live #(Σ X : B.R.NG, Mor X X))

theorem continuum_root : 𝔠 ≤ root B :=
  (le_max_left ..).trans (le_max_left ..)

theorem points_root : #(B.R.C → ℝ) ≤ root B :=
  (le_max_right ..).trans (le_max_left ..)

theorem live_root : #B.Live ≤ root B :=
  (le_max_left ..).trans (le_max_right ..)

theorem end_root (X : B.R.NG) : #(Mor X X) ≤ root B :=
  (mk_le_of_injective (sigma_mk_injective (β := fun X => Mor X X) (i := X))).trans
    ((le_max_right ..).trans (le_max_right ..))

theorem pow_root : 2 ^ root B = B.capacity := le_antisymm le_rfl le_rfl

theorem root_capacity : root B ≤ B.capacity := (cantor _).le

theorem capacity_large : ℵ₀ ≤ B.capacity :=
  aleph0_le_continuum.trans ((continuum_root B).trans (root_capacity B))

theorem capacity_lt : B.capacity < B.pool.κ :=
  (cantor B.capacity).trans_le (Padding.power_le_pool B.Live B.R.NG #(B.R.C → ℝ))

theorem word_end [B.R.NeutralTensor] (s) :
    ∃ X : B.R.NG, #(B.model.onWord s) ≤ #(Mor X X) := by
  obtain ⟨w,rfl⟩ := Shadow.Pool.exists_word _ s
  let g f : B.model.onWord w.rows := ⟨B.console.put w f,B.console.mem w f⟩
  refine ⟨w.baseObj,mk_le_of_surjective (f := g) ?_⟩
  rintro ⟨x,hx⟩
  obtain ⟨f,rfl⟩ := B.console.exists_put w hx
  exact ⟨f,rfl⟩

theorem word_root [B.R.NeutralTensor] (s) : #(B.model.onWord s) ≤ root B := by
  obtain ⟨X,h⟩ := word_end B s
  exact h.trans (end_root B X)

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end

/-!
# Inventory bound
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Topology.Langlands

open Shadow Cardinal

variable {B : Base} {M : Type}

theorem budget_sum (hM : #M ≤ B.capacity) {f : M → Cardinal}
    (hf : ∀ i, f i ≤ B.capacity) : sum f ≤ B.capacity := by
  refine (sum_le_sum _ _ hf).trans ?_
  rw [sum_const,lift_id,lift_id]
  exact mul_le_of_le (capacity_large B) hM le_rfl

private theorem budget_pi (hM : #M ≤ root B) {F : M → Type}
    (hf : ∀ i, #(F i) ≤ B.capacity) : #(∀ i, F i) ≤ B.capacity := by
  rw [mk_pi]
  refine (prod_le_prod _ _ hf).trans ?_
  rw [prod_const, lift_id, lift_id, ← pow_root, ← power_mul]
  exact power_le_power_left (by simp) (mul_le_of_le
    (aleph0_le_continuum.trans (continuum_root B)) le_rfl hM)

theorem inventory_budget {m : M → Model B.k B.pool} (A : Stage m)
    (hM : #M ≤ root B) (hw : ∀ i s, #((m i).onWord s) ≤ root B) :
    #(Inventory A) ≤ B.capacity := by
  have ht : #(Token m) ≤ B.capacity := by
    rw [← pow_root]
    exact token_bound (aleph0_le_continuum.trans (continuum_root B))
      (live_root B) ((root_capacity B).trans (capacity_lt B).le) hM hw
  have hn := capacity_large B
  rw [Inventory, mk_sum,lift_id,lift_id]
  refine add_le_of_le hn ht (Size.sigma_bound hn (mk_le_aleph0.trans hn)
    fun n => Size.sigma_bound hn (budget_pi (mk_le_aleph0.trans
      (aleph0_le_continuum.trans (continuum_root B))) (fun _ => ht))
      fun _ => ?_)
  suffices ∀ s, #(A.word s) ≤ B.capacity from this _
  intro s
  let g (x : A.word s) i : (m i).onWord s :=
    ⟨A.read i x.val, Stage.Obs.supp x.property i⟩
  have j : Function.Injective g := fun _ _ h =>
    Subtype.ext (Stage.Chart.ext fun i => congrArg Subtype.val (congrFun h i))
  exact (mk_le_of_injective j).trans
    (budget_pi hM (fun i => (hw i s).trans (root_capacity B)))

open TopologicalSpace

/-- Ordinary curve: each second-countable T₀ pose space fits, regardless
of what background operators are used. -/
theorem ordinary [B.R.NeutralTensor] [TopologicalSpace M]
    [SecondCountableTopology M] [T0Space M]
    (A : Stage (fun _ : M => B.model)) : #(Inventory A) ≤ B.capacity :=
  inventory_budget A ((small_space M).trans (continuum_root B)) (fun _ => word_root B)

end OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize
end
end
