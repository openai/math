module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.License
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard.Safety
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Box.Moves
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
# A unary blade: packets and paths

Part of the grid construction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

/-- All parameters of a single axis. -/
structure Blade (e : Edict M D ι) (n : ℕ) where
  g : Grid M n
  θ : ℚ →+ Entry I D
  r : Region M
  lic : g.Licit e.loom θ r
  fee : e.GridFee θ

lemma year (θ : ℚ →+ Entry I D) (t : ℚ) (i : I) :
    (θ t).year i = t • (θ 1).year i := by
  let f : ℚ →+ (Col → ℚ) := {
    toFun t := (θ t).year i
    map_zero' := by simp
    map_add' := by simp
  }
  change f t = t • f 1
  simpa using map_rat_smul f t 1

section bag

variable {i : I} {J : Type} (a : Rack M i J)

lemma bag_all [Fintype J] (w : Finset J) : a.bag w ⊆ a.all :=
  Finset.biUnion_subset_biUnion_of_subset_left a.word (Finset.subset_univ w)

variable [DecidableEq J]

lemma bag_disjoint (h : a.Sound) {w v : Finset J} (d : Disjoint w v) :
    Disjoint (a.bag w) (a.bag v) := by
  rw [Rack.bag, Rack.bag, Finset.disjoint_biUnion_left]
  simp only [Finset.disjoint_biUnion_right]
  intro j hj l hl
  exact h.disj (by rintro rfl; exact Finset.disjoint_left.mp d hj hl)

lemma bag_width (h : a.Sound) {c : Col → ℚ} (hc : ∀ j, (a.word j).width = c)
    (w : Finset J) : (a.bag w).width = (w.card : ℚ) • c := by
  unfold Rack.bag
  induction w using Finset.induction_on with
  | empty => simp [Tokens.width_empty]
  | @insert j w hj ih =>
    have d : Disjoint (a.word j) (w.biUnion a.word) :=
      (Finset.disjoint_biUnion_right ..).mpr fun l hl => h.disj (by rintro rfl; contradiction)
    rw [Finset.biUnion_insert, Tokens.width_union d, hc, ih, Finset.card_insert_of_notMem hj,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul, add_comm]

end bag

namespace Blade

variable (b : Blade e n) (t : ℚ)

@[instance_reducible]
def sheet : Sheet M.N D := ⟨b.g.box t, b.θ t⟩

lemma footprint (i : I) : (b.g.box t).use i ⊆ b.g.whole i := by
  apply Batch.use_subset
  intro x
  exact Finset.Subset.trans undeg_subset
    (Finset.union_subset Finset.subset_union_right ((bag_all ..).trans Finset.subset_union_left))

lemma total_width : ∀ᶠ i in e.st.U.f, ∀ x : Box.idx n (b.g.k i) t,
    (b.g.anchor i).width + ((b.g.rack i).bag (Box.keys n _ t x)).width = (b.θ t).year i := by
  filter_upwards [b.lic.sound, b.lic.width, b.lic.compensates,
    b.lic.grows.eventually (Box.total_exact t),
    b.lic.grows.eventually (Box.keys_card n t)] with i hs hw hc ht hk
  have num : t * (b.g.k i).factorial * mesh (b.g.k i) = t := by
    have : ((b.g.k i).factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    unfold mesh; field_simp
  intro x
  rw [bag_width _ hs hw, hk, ht, add_smul, ← add_assoc, Nat.cast_smul_eq_nsmul,
    hc, zero_add, smul_smul, num, ← year]

lemma weight_one : Tendsto (weight M (b.g.box t)) e.st.U.f (𝓝 1) := by
  have h := ((Box.ratio n t).comp b.lic.grows).pow n
  rw [one_pow] at h
  refine h.congr' ?_
  filter_upwards [b.lic.sound, b.lic.rank] with i hs hr
  have card : Fintype.card (Box.idx n (b.g.k i) t) = Box.width n (b.g.k i) t ^ n := by
    rw [Fintype.card_congr (Box.chart ..)]
    simp
  change ((Box.width n (b.g.k i) t:ℝ) / side n _) ^ n =
    ∑ _ : Box.idx n (b.g.k i) t, (M.bench i).rank (b.g.aux i ⊗ₒ (b.g.rack i).ped)
  simp [hs.rank, hr, card, mul_pow, inv_pow, div_eq_mul_inv]

lemma ok : e.program.ok (b.sheet t) := by
  have hu : Usage e.st.U e.st.K e.st.F e.roles (b.sheet t).box.use :=
    (b.lic.usage.union b.lic.anchor).mono (Eventually.of_forall (b.footprint t))
  refine ⟨{
    approaches := b.fee t
    allowed := hu.toAllowed
    term := ?_
    usage := hu
    bound := bounded_above (b.weight_one t)
  }, trivial⟩
  filter_upwards [b.lic.disj, b.total_width t] with i hd hw
  intro x
  let u := Box.keys n _ t x
  have d : Disjoint (b.g.anchor i) ((b.g.rack i).bag u) :=
    hd.symm.mono_right (bag_all ..)
  have degs : deg _ = ((b.sheet t).box i |>.term x).g := deg_union d
  dsimp only
  rw [word_of degs, Tokens.width_union d]
  exact ⟨degs, hw x⟩

lemma rank_one : rank M e.st.U (b.g.box t) = 1 :=
  (b.weight_one t).limUnder_eq

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon

open Supply Filter
open scoped Ac Topology

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {e : Edict M D ι} {n : ℕ}

variable {i : I} {t s r : ℚ} {v w : Fin (n+1) → ℚ}

/-- The motion of a cell between prescribed indices. -/
def skip (g : Grid M n) (j : M.Mask i)
    (x : Box.idx n (g.k i) t) (y : Box.idx n (g.k i) s) :
    Ent (M.R i) (M.bench i).A ((g.box t i).term x) ((g.box s i).term y) :=
  ((g.rack i).walk j (Box.keys n _ t x) (Box.keys n _ s y)).wl ⟨_, g.aux i⟩

lemma path_at (g : Grid M n) (j : M.Mask i)
    (x : Box.idx n (g.k i) t) (y : Box.idx n (g.k i) s) (v : Fin (n+1) → ℚ) :
    letI := Classical.propDecidable
    ((g.path t s v).val i j).at x y = if Box.Shifts _ _ v x y then skip g j x y else 0 :=
  rfl

lemma path_rows (g : Grid M n) (j : M.Mask i)
    (f : Box.idx n (g.k i) t → Box.idx n (g.k i) s)
    (h : ∀ x, Box.Shifts _ _ v x (f x)) :
    (g.path t s v).val i j = Mat.rows f (fun x => skip g j x (f x)) := by
  apply Mat.eq_rows
  · intro x
    rw [path_at, ite_eq_left (h x)]
  · intro x y ne
    rw [path_at, ite_eq_right]
    exact fun hx => ne ((h x).right_unique hx)

lemma guarded_walk {J : Type} [DecidableEq J] (a : Rack M i J) (j : M.Mask i)
    {G : Guard M} (h : G.Coherent i) (hg : ∀ w, G.accepts i (a.grab j w))
    (u v : Finset J) (z : Atom (M.N i) Grade) :
    G.accepts i ((a.walk j u v).wl z) := by
  refine Guard.accepts_regrade (h.whisk ?_ _) _
  unfold Rack.walk Rack.take
  split
  · exact Guard.accepts_regrade (hg _) _
  · exact h.zero ..

namespace Blade

variable (b : Blade e n)

lemma uses (t s : ℚ) (v : Fin (n+1) → ℚ) :
    (b.g.path t s v).Uses e.st.U b.r := by
  filter_upwards [b.lic.support] with i hi
  have h : (Guard.ofRegion b.r).Coherent i := Guard.coherent_ofRegion _
  intro j x y
  rw [path_at]
  split
  · exact guarded_walk _ _ h (hi j) ..
  · exact h.zero ..

lemma path_zero (t : ℚ) : (b.g.path t t 0).Same e.st.U (.id _ _) := by
  filter_upwards [b.lic.sound] with i hi
  intro j
  rw [path_rows _ _ _ (fun x => .refl x)]
  change _ = Mat.rows _ _
  congr 1
  funext x
  rw [skip, hi.id, Ent.wl_id]
  rfl

lemma path_seq (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j)
    (hs : t + ∑ j, v j = s) (hr : s + ∑ j, w j = r) :
    (b.g.path t r (v+w)).Same e.st.U ((b.g.path t s v).seq (b.g.path s r w)) := by
  filter_upwards [b.lic.sound, b.lic.grows.eventually (Box.moves hv hs),
    b.lic.grows.eventually (Box.moves hw hr),
    b.lic.grows.eventually (Box.moves_seq hv hw t s r)] with i hi h₁ h₂ h
  intro j
  choose f hf using h₁
  choose g hg using h₂
  change _ = ((b.g.path t s v).val i j).seq _
  rw [path_rows _ _ f hf, path_rows _ _ g hg, Mat.rows_seq_rows,
    path_rows _ _ _ (fun x => h (hf x) (hg _))]
  congr 1
  funext x
  unfold skip
  rw [← Ent.wl_seq, hi.seq _ (hf x).keys (hg _).keys]

end Blade

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Grid.Noon
