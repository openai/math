module

public import OAI.NumberTheory.Langlands.Search.Tile.Tube.Quotes
public import OAI.NumberTheory.Langlands.Search.Tile.Income

/-!
# Physical roster

A marker shape prescribed for each block. This doesn't mention the scale at
which the search will be performed: we can compute prices even before the
mesh is chosen.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile
open scoped BigOperators

def Shape.erase (r : Shape) : Shape := { r with height := 0 }

/-- Number of repetitions within a block. -/
def Shape.count {g : ℕ} (r : Shape) (n k : ℕ) (a : Ax g) : ℕ :=
  ⌊hi k / r.charge n a⌋₊

variable {g n k : ℕ} {a : Ax g}

/-- Block of repeats (using empty stamps in remaining positions). -/
def Shape.repeatAt (r : Shape) (k : ℕ) (a : Ax g) (o : Pos g n) : Shape :=
  if o.val < r.count n k a then r else r.erase

@[simp] lemma Shape.erase_area (r : Shape) : r.erase.area = 0 :=
  mul_zero _

@[ext] structure Roster (k : ℕ) where
  order : Fin (k+1) → Shape

variable {L : Type} [CompleteLattice L]

namespace Roster

variable (R : Roster k)

def seat (a : Ax g) (d : Dock g n k) : Shape :=
  (R.order d.1).repeatAt k a d.2

def Runs (z : Zoom g n a) (P : Panel g n k a) : Prop :=
  ∀ d, z.shape (P.stamp d) = R.seat a d

variable (p : Tube g n L) (w : World g n L) (c : Paint g n k a)

/-- Position after j blocks of marker rectangles. -/
def front (j : ℕ) : L :=
  p.bot ⊔ ⨆ (d : Dock g n k) (_ : d.1.val < j) (θ : Θ n),
    p.piece w (c.mark d θ) (R.seat a d)

lemma bot_le (j) : p.bot ≤ R.front p w c j := le_sup_left

lemma front_mono : Monotone (R.front p w c) := by
  intro i j h
  exact sup_le_sup le_rfl (iSup_mono fun _ =>
    iSup_le fun he => le_iSup_of_le (lt_of_lt_of_le he h) le_rfl)

variable {c}

lemma front_congr {j} {S : Roster k} {c' : Paint g n k a}
    (ho : ∀ i, i.val < j → R.order i = S.order i)
    (hm : ∀ d : Dock g n k, d.1.val < j → c.mark d = c'.mark d) :
    R.front p w c j = S.front p w c' j := by
  refine congrArg (p.bot ⊔ ·) (iSup_congr fun d => iSup_congr fun h => ?_)
  simp only [seat, hm d h, ho _ h]

variable [Ranked L]
variable {p w}

lemma le_top (hp : p.OK w a) (j) : R.front p w c j ≤ p.top :=
  sup_le p.le (iSup_le fun _ => iSup_le fun _ =>
    iSup_le fun _ => le_sup_of_le_right (hp.piece_le ..))

variable [CutOK L] {R}
variable {z : Zoom g n a} {P : Panel g n k a}
variable (h : R.Runs z P) (hp : p.OK w a) (hz : z.OK w.c) (hP : P.OK z)
include h hp hz hP

lemma Runs.front (c : Paint g n k a) (j) :
    R.front p w c j = p.acc w z (P.through c j) := by
  apply le_antisymm
  · refine sup_le (p.bot_le_acc ..) (iSup_le fun d => iSup_le fun hd => iSup_le fun θ => ?_)
    have he : (P.stamp d).dots (c.mark d θ) ⊆ P.through c j :=
      fun _ hv => Set.mem_iUnion₂.mpr ⟨d.1, hd, Set.mem_iUnion₂.mpr ⟨d.2,θ,hv⟩⟩
    refine le_trans ?_ (p.acc_mono w z he)
    rw [hp.acc_stamp hz (hP.stamp d), h d]
    exact le_sup_right
  · refine p.acc_le w z (R.bot_le ..) fun q hq => ?_
    obtain ⟨i,hi,hq⟩ := Set.mem_iUnion₂.mp hq
    obtain ⟨o,θ,hq⟩ := Set.mem_iUnion₂.mp hq
    apply (p.tip_le_acc w z hq).trans
    rw [hp.acc_stamp hz (hP.stamp _), h]
    exact sup_le (R.bot_le ..) (le_sup_of_le_right
      (le_iSup_of_le (i,o) (le_iSup_of_le hi (le_iSup_of_le θ le_rfl))))

lemma Runs.invest (hc : c.OK) (J : Meter L) (i : Fin (k+1)) :
    ∑ o, (R.seat a (i,o)).area *
      (∑ θ, p.ask w J (R.front p w c i) (c.mark (i,o) θ) (R.order i))
    ≤ p.value J (R.front p w c (i.val+1)) - p.value J (R.front p w c i) := by
  let f (j : Pos g n × Θ n) := (P.stamp (i,j.1)).dots (c.mark (i,j.1) j.2)
  have disj : Pairwise (Function.onFun Disjoint f) := by
    rintro ⟨o,θ⟩ ⟨o',θ'⟩ ne
    apply Set.disjoint_left.mpr
    rintro q ⟨he,-⟩ ⟨he',-⟩
    have := hc.label (he.symm.trans he')
    apply ne
    simpa using this
  have sub (j) : f j ⊆ P.marks c i :=
    fun _ hx => Set.mem_iUnion₂.mpr ⟨j.1,j.2,hx⟩

  have g := hp.credit_group J hz (hP.tight hp hz hc)
    (P.through_down c i) (P.through_sub ..) f (fun _ => Stamp.down ..)
    (fun j => (sub j).trans (P.marks_sub ..)) disj Finset.univ
  simp only [h.front hp hz hP]
  refine le_trans (le_trans ?_ g) ?_
  · apply le_of_eq
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    dsimp only [f]
    rw [hp.credit_add J hz (hP.stamp _), h]
    dsimp only [seat, Shape.repeatAt]
    split <;> simp
  · refine sub_le_sub (p.value_mono J (p.acc_mono w z ?_)) le_rfl
    exact Set.union_subset
      (Set.iUnion₂_subset fun _ hi _ hx =>
        Set.mem_iUnion₂.mpr ⟨_,Nat.lt_succ_of_lt hi,hx⟩)
      (Set.iUnion₂_subset fun j _ _ hx => Set.mem_iUnion₂.mpr ⟨i,Nat.lt_succ_self _,sub j hx⟩)

end Roster
end OAI.NumberTheory.Langlands.Search.Tile
