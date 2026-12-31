module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Cool

/-!
# Cooling matched cubes
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln
open Filter Topology Supply Vacuum Fire Cube Mirror
open scoped Ac

variable {n : ℕ}

private lemma matched {K N : Ac.{0}} [Tensor K] [Tensor N] (F : TFun K N)
    {X : Vtx n → K} {Y : Vtx n → N} {p : ∀ v, Mor (F (X v)) (Y v)}
    {f : ∀ v w, Edge v w → Mor (X v) (X w)}
    {g : ∀ v w, Edge v w → Mor (Y v) (Y w)}
    (h : ∀ v w e, F.Matches (p v) (p w) (f v w e) (g v w e)) (k) :
    F.Matches (F.sumWire (fun i : Layer n k => p i)) (F.sumWire (fun i : Layer n (k+1) => p i))
      (diff X f k) (diff Y g k) := by
  apply TFun.Matches.sum_in
  intro w
  apply TFun.Matches.sum_out
  intro v
  rw [← bipro.entry,← bipro.entry]
  rw [entry_diff,entry_diff]
  by_cases e : Edge v.val w.val
  · rw [inc_edge e,inc_edge e]
    generalize sign _ _ = z
    induction z using Int.induction_on with
    | zero =>
      simp only [zero_smul]
      exact .zero ..
    | succ _ ih =>
      simp only [add_smul, one_smul]
      exact ih.add (h _ _ _)
    | pred _ ih =>
      simp only [sub_smul,one_smul]
      exact ih.sub (h _ _ _)
  · rw [inc_zero e,inc_zero e]
    exact .zero ..

namespace Stove

variable {s : Stove} {M : s.Press}
  {X : Vtx n → s.Wire} {A : Vtx n → Badges}
  (f : ∀ v w, Edge v w → Mor (X v).v (X w).v)
  {g : ∀ v w, Edge v w → Mor (X v).a (X w).a}
  {y : ∀ i v w, Edge v w → Mor ((X v).b i) ((X w).b i)}

lemma error_nonneg (s : Stove) (B i) : 0 ≤ s.error B i :=
  div_nonneg dist_nonneg (s.A i).c.pos.le

lemma errors_nonneg (i) : 0 ≤ s.errors A i :=
  Finset.sum_nonneg fun _ _ => error_nonneg ..

def layer (X : Vtx n → s.Wire) (k : ℕ) := Wire.bundle (fun i : Layer n k => X i)

lemma layer_read (h : ∀ v, (X v).Read M (s.error (A v))) (k) :
    (layer X k).Read M (s.errors A) := by
  have r := Wire.Read.bundle (fun i : Layer n k => h i)
  obtain ⟨t,v,p⟩ := r.shows
  refine ⟨r.full,t,v,p.mono fun i z => z.trans ?_⟩
  classical
  exact le_trans (Finset.sum_image (f := fun x => s.error (A x) i)
      Subtype.val_injective.injOn).ge
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => error_nonneg ..))

lemma under_balance
    (r : ∀ v, (X v).Read M (s.error (A v)))
    (h : ∀ v w e, (X v).Tracks (X w) (f v w e) (g v w e) (fun i => y i v w e)) (k) :
    Under s.V (s.triple A) (fun _ => balance s.G.counter _ g k)
      (fun i => balance (s.c i).counter _ (y i) k) := by
  have t (l) : (layer X l).Tracks (layer X (l+1))
      (diff _ f l) (diff _ g l) (fun i => diff _ (y i) l) := by
    constructor
    · exact matched _ (fun v w e => (h v w e).a) _
    · filter_upwards [eventually_all.mpr fun v => eventually_all.mpr fun w =>
        eventually_all.mpr fun e => (h v w e).b] with i hi
      exact matched _ hi _
  have rd := layer_read r
  have cost k := (t k).cost (rd k).full (rd (k+1)).shows
  refine Under.sub (Under.sub (rd k).rank.2 ?_) (cost k)
  cases k with
  | zero => exact .of_eventually (.of_forall fun _ => le_add_of_nonneg_right (errors_nonneg _))
  | succ k => exact cost k

end Stove
end OAI.NumberTheory.Langlands.LatticeModifications.Kiln
