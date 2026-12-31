module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger

/-!
# Conservation on arbitrary row tests from conservation on clipping pairs
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Brooke

private lemma spread_sum {I : Type*} [Fintype I] (a f : I → ℝ) (s : Finset ℝ)
    (h : ∀ i, a i ∈ s) :
    ∑ i, a i * f i = ∑ r ∈ s, r * (∑ i ∈ Finset.univ.filter (a · = r), f i) := by
  simp only [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [h]

private lemma spread_eq {I J : Type*} [Fintype I] [Fintype J]
    (a : I → ℝ) (b : J → ℝ) (f : I → ℝ) (g : J → ℝ)
    (h : ∀ r, ∑ i ∈ Finset.univ.filter (a · = r), f i =
      ∑ j ∈ Finset.univ.filter (b · = r), g j) :
    ∑ i, a i * f i = ∑ j, b j * g j := by
  let s := Finset.univ.image a ∪ Finset.univ.image b
  rw [spread_sum a f s, spread_sum b g s]
  · exact Finset.sum_congr rfl fun r _ => by rw [h]
  · exact fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  · exact fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))

variable {R : Roster} {S : Shape R} {O O' : Layer S}
variable {M : Farm O} {N : Farm O'} {d : ℕ}

private def dyes (M : Farm O) (T : (VDivR M.param → ℝ) → ℝ) (r : ℝ) :=
  {x | ∃ a : M.param.Touch, a.center = ptMap M.spIncl x ∧ T a.eval = r}

variable [RowsAPI R.k]

private lemma dyes_iff (h : M.Fertile d) {x} (hx : HasDim x (O.fdim d))
    {a : M.param.Touch} (ha : a.center = ptMap M.spIncl x)
    (T : (VDivR M.param → ℝ) → ℝ) (r : ℝ) :
    x ∈ dyes M T r ↔ T a.eval = r := by
  refine ⟨?_, fun e => ⟨a,ha,e⟩⟩
  rintro ⟨b,hb,e⟩
  rw [(h.root hx).eval_unique h.chart h.normal h.good.dense ha hb]
  exact e

private lemma dyes_match (h : M.Fertile d) (h' : N.Fertile d)
    (f : N.Map M) (he : f.layer.e = 1) (T : (VDivR M.param → ℝ) → ℝ)
    (r : ℝ) (y) (hy : HasDim y (O'.fdim d))
    (hx : HasDim (ptMap f.special.map y) (O.fdim d)) :
    ptMap f.special.map y ∈ dyes M T r ↔
      y ∈ dyes N (fun g => T (fun w => g (f.transplant.fee w))) r := by
  obtain ⟨a,ha⟩ := (h'.root hy).touch h'.chart h'.normal h'.good.dense
  let b : M.param.Touch :=
    ⟨a.A, f.map.app a.x, f.away.ne a.A a.hx, by
      rw [f.param_eq,he,PNat.one_coe,pow_one]; exact a.norm⟩
  have hb : b.center = ptMap M.spIncl (ptMap f.special.map y) := by
    change ptMap f.map a.center = _
    rw [ha, ← ptMap_comp, ← ptMap_comp, f.comm]
  have eq : (b.eval : _ → ℝ) = fun w => a.eval (f.transplant.fee w) :=
    funext fun _ => (VDivR.eval_pull ..).symm
  rw [dyes_iff h hx hb, dyes_iff h' hy ha, eq]

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k]
variable {θ : M.Current d} {μ : O.Tax} {C : M.Crop}
variable {θ' : N.Current d} {ν : O'.Tax} {D : N.Crop}

private lemma dyes_cost (h : C.Minted d θ μ)
    (T : (VDivR M.param → ℝ) → ℝ) (r : ℝ)
    (ls) (hl : ls.length = d) :
    ∑ i ∈ Finset.univ.filter (fun i => T (C.row i).eval = r), C.mass ls i =
      μ.cup.app M.special.gd M.special.map ls (ECy.clip (dyes M T r) (M.deposit d θ)) /
        d.factorial := by
  apply h.cost ls hl
  intro i x e
  obtain ⟨y,ey,hy⟩ := h.top i
  obtain rfl := h.fertile.inj (e.trans ey.symm)
  simp [dyes_iff h.fertile hy e.symm]

lemma spread (h : C.Minted d θ μ) (h' : D.Minted d θ' ν)
    (f : N.Map M) (he : f.layer.e = 1)
    (hc : ∀ (ls : List (EPicR M.special.gd)), ls.length = d →
      ∀ (s : Set M.special.space.Pt) (s' : Set N.special.space.Pt),
      (∀ y, HasDim y (O'.fdim d) → HasDim (ptMap f.special.map y) (O.fdim d) →
        (ptMap f.special.map y ∈ s ↔ y ∈ s')) →
      ν.cup.app N.special.gd N.special.map (ls.map (EPicR.pull f.special.gdMap))
        (ECy.clip s' (N.deposit d θ')) =
      μ.cup.app M.special.gd M.special.map ls (ECy.clip s (M.deposit d θ)))
    (r : ℝ) :
    f.transplant.Preserves r r C D := by
  intro ls test
  by_cases hl : ls.length = d
  · let T : (VDivR M.param → ℝ) → ℝ := fun g => test (fun w => r * g w)
    let T' : (VDivR N.param → ℝ) → ℝ := fun g => T (fun w => g (f.transplant.fee w))
    refine spread_eq (fun j => T' (D.row j).eval) (fun i => T (C.row i).eval)
      (D.mass (ls.map (EPicR.pull f.special.gdMap))) (C.mass ls) (fun z => ?_)
    rw [dyes_cost h T z ls hl, dyes_cost h' T' z _ (by simpa)]
    congr 1
    exact hc ls hl _ _ (dyes_match h.fertile h'.fertile f he T z)

  · have a : ls.length ≠ C.dim := by rwa [h.dim]
    have b : (ls.map (EPicR.pull f.transplant.map)).length ≠ D.dim := by simpa [h'.dim]
    simp [h.vanishes a, h'.vanishes b]

end Brooke
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
