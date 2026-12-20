module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Joule
public import OAI.NumberTheory.RankCircuits.Harp.Heading

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive) [z.Ukulele]

open scoped Square.CastFees
local notation "ρ" => topS.res

open Harp Sync
open scoped Cabinet

local notation "C" => z.harpCab
local notation "R" => z.harpRotor
local notation "G" => z.main.G
local notation "g" => gS.v

open MatTrop
open Igneous.Freeze (colK snap)

def spool (c : ℝˢ) := 2*hlog (columnBase*c)

private theorem spool_eq {c} (h : 0 < c) : (colK (spool c))⁻¹ = c := by
  unfold spool
  have p : 0 < columnBase := by trop
  standardize with h p
  rw [neg_div,mul_div_cancel_left₀ _ (by norm_num),Real.exp_neg,Real.exp_log (mul_pos p h)]
  field_simp

def offsetTime (r : Row) (t : ℝˢ) :=
  spool (hsqrt (Igneous.rowPrice z.E r t) / hsqrt harpPrice)

theorem offset_eq (r t) :
    (colK (z.offsetTime r t))⁻¹ =
      hsqrt (Igneous.rowPrice z.E r t) / hsqrt harpPrice :=
  spool_eq (by trop [rowPrice_pos z.E r t])

def Bearing (r : Row) (t : ℝˢ) (u : Rod z.E) (x : Vec) :=
  ∃ v, oneRow z.E r v = u ∧ Freeze.Tracks (z.offsetTime r t) v x

variable {r : Row} {t : ℝˢ} {x y : Vec}

theorem wind (h : |t| ≤ clockCap) (m : gS.Mod (hvnorm x)) :
    ∃ u, z.Bearing r t u x := by
  refine ⟨_,snap (z.offsetTime r t) x,rfl,.all m (fun b => ?_)⟩
  trop only [Freeze.snap_error (z.offsetTime r t) x b,z.offset_eq r t,clock_bound h]

open scoped Igneous.Freeze

private theorem row_add (E : EC.Env) (r : Row) (a b : Cols) :
    oneRow E r (a+b) = oneRow E r a + oneRow E r b := by
  rw [oneRow,oneRow,oneRow,← recall_add]
  congr 1
  standardize
  funext i j
  simp only [Rack.insertCord,Pi.add_apply]
  split
  · rfl
  · simp

private theorem row_smul (E : EC.Env) (r : Row) (k : ℤˢ) (a : Cols) :
    oneRow E r (k • a) = k • oneRow E r a := by
  rw [oneRow,oneRow,← recall_smul]
  congr 1
  standardize
  funext i j
  simp only [Rack.insertCord,Pi.smul_apply]
  split
  · rfl
  · simp

variable {z} {u v : Rod z.E}

theorem Bearing.add (p : z.Bearing r t u x) (q : z.Bearing r t v y) :
    z.Bearing r t (u+v) (x+y) :=
  let ⟨i,e,a⟩ := p
  let ⟨j,f,b⟩ := q
  ⟨_, (row_add _ _ i j).trans (by rw [e,f]), a.add b⟩

theorem Bearing.smul (p : z.Bearing r t u x) (k : ℤˢ) (m : gS.Mod k) :
    z.Bearing r t (k • u) ((k:ℝˢ) • x) :=
  let ⟨_,e,a⟩ := p
  ⟨_, (row_smul ..).trans (by rw [e]), a.smul k m⟩

theorem Bearing.neg (p : z.Bearing r t u x) :
    z.Bearing r t (-u) (-x) := by
  have one : ((-1:ℤˢ) : ℝˢ) = -1 := by standardize; simp
  have h := p.smul (-1) (by rw [one]; trop)
  rwa [one,show (-1:ℤˢ) • u = -u by standardize; simp,
    show (-1:ℝˢ) • x = -x by standardize; simp] at h

theorem Bearing.sub (p : z.Bearing r t u x) (q : z.Bearing r t v y) :
    z.Bearing r t (u-v) (x-y) := by
  rw [show u-v = u + -v by standardize; exact sub_eq_add_neg ..,sub_eq_add_neg]
  exact p.add q.neg

theorem Bearing.nsmul (p : z.Bearing r t u x) {j : ℕˢ} (m : gS.Mod j) :
    z.Bearing r t (j • u) ((j:ℝˢ) • x) := by
  let k : ℤˢ := j
  have e : (k:ℝˢ) = j := by unfold k; standardize; simp
  rw [show j • u = k • u by unfold k; standardize; simp,← e]
  exact p.smul k (e.symm ▸ m)

theorem Bearing.points (p : z.Bearing r t u x) :
    ∃ v, oneRow z.E r v = u ∧ Points z.E gS r t v harpPrice x := by
  obtain ⟨v,e,a⟩ := p
  refine ⟨v,e,z.harpPrice_fine,a.dir,?_⟩
  simpa only [heading,← z.offset_eq,Freeze.beam] using a.most

end Archive
end OAI.NumberTheory.RankCircuits
