module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Parlor.Glow

/-!
# Loss rates along a book motion
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D}
variable {m d : Machine D.P} {E G : N} {A : Shape}
variable {T U : Rule m E} {X : M.Sq m.A.pos}
variable {J : Shape} {δ q H : ℝ} {n : ℕ} {F : M.Rect m.A.pos J.pos}
open Voice Arc Filter Topology
variable {R ε μ : ℝ}

variable {ι κ : Type} [Fintype ι] [Fintype κ] {g : Gallery D}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]
variable {P : Parlor g V ι E L} {α : L}


variable {K l u w r : ℝ}
variable {C : Type} [Fintype C]

namespace Book

/-- Loss rate bounded by w. -/
def Walk (B : Book g ι m) (T : Rule m E) (Y : M.Sq ι) (w : ℝ) :=
  D.Pace B.X T (M.sandwich B.aim Y) w

variable {Y : M.Sq ι} {B : Book g ι m}

lemma swing_smul (B : Book g ι m) (Y : M.Sq ι) (z : ℝ) :
    B.swing (z • Y) = B.X + z • M.sandwich B.aim Y := by rw [swing,map_smul]

lemma swing_legal (B : Book g ι m) (p : M.PSD Y) :
    D.Legal m (B.swing Y) :=
  B.legal.mono (by rw [swing,add_sub_cancel_left]; exact p.sandwich _)

lemma walk_iff :
    B.Walk T Y w ↔ ∀ᶠ z in 𝓝[>] (0 : ℝ),
      D.mass T B.X - D.mass T (B.swing (z • Y)) ≤ z*w := by
  simp only [Walk,Pace,swing_smul]

lemma Walk.widen (h : B.Walk T Y w) (d : w ≤ u) : B.Walk T Y u :=
  Pace.widen h d

lemma Walk.smul (h : B.Walk T Y w) {r : ℝ} (hr : 0 < r) :
    B.Walk T (r • Y) (r*w) := by
  rw [Walk,map_smul]; exact Pace.smul h hr

variable [SurfaceTheorem]

lemma Walk.extend (h : B.Walk T Y w) (ht : D.Formula T) (p : M.PSD Y)
    {B' : Book g ι d} {e} (he : B.Into B' e) : B'.Walk (T.extend e) Y w := by
  rw [walk_iff]
  filter_upwards [walk_iff.mp h,self_mem_nhdsWithin] with z h (hz : 0 < z)
  rwa [B'.legal.mass_extend he.free ht, (B'.swing_legal (p.smul hz.le)).mass_extend he.free ht,
    he.swing,he.X]

lemma exists_walk (B : Book g ι m) (ht : D.Formula T) (p : M.PSD Y) :
    ∃ w, B.Walk T Y w := by
  let Z := M.sandwich B.aim Y
  obtain ⟨K,s,n,lip⟩ := D.surface.lip ht B.legal
  refine ⟨K * ‖Z‖,?_⟩
  have t : Tendsto (fun z => B.X + z • Z) (𝓝[>] (0:ℝ)) (𝓝[{X| D.Legal m X}] B.X) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (eventually_nhdsWithin_of_forall fun _ hz => B.legal.move (p.sandwich _) hz.le)
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0)
      (show ContinuousAt (fun z => B.X + z • Z) (0:ℝ) by fun_prop).tendsto
  unfold Walk Pace
  filter_upwards [t.eventually n,self_mem_nhdsWithin] with z h (hz : 0 < z)
  have d := lip.dist_le_mul _ (mem_of_mem_nhdsWithin B.legal n) _ h
  rw [Real.dist_eq,dist_comm,dist_self_add_left,norm_smul,Real.norm_of_nonneg hz.le] at d
  exact (le_abs_self _).trans (d.trans_eq (by ring))

end Book
namespace Parlor

variable [SurfaceTheorem] [PriceTheorem] [GrowthTheorem]
lemma walk_charge (v : V.Resident) {B : Book g ι m} (ht : D.Formula T)
    {x : M.Rect ι κ} (h : B.Walk T (x*xᴴ) w) (hr : 0 ≤ r) :
    P.charge x r r (P.view B T) ≤ w := by
  rw [← charge_eq B ht]
  refine Pace.taxes ?_ B.stack v B.legal ht hr
  simpa only [Book.Walk, ModeAlg.sandwich_apply,conjTranspose_mul,Matrix.mul_assoc] using h

variable [MetricSpace L]

lemma Plain.clear (v : V.Resident) (p : P.Plain α) : P.Clear α := by
  refine ⟨p.seen,fun z => ?_⟩
  obtain ⟨_,B,T,ht,rfl⟩ := p
  obtain ⟨w,h⟩ := B.exists_walk ht (M.psd_gram (M.col z))
  obtain ⟨k,q,_⟩ := Quoted.ofBound (P := P) (fun _ => walk_charge v ht h)
  exact q.finite ()

lemma clear (P : Parlor g V ι E L) (v : V.Resident) (B : Book g ι m) (ht : D.Formula T) :
    P.Clear (P.view B T) := (P.plain B ht).clear v

lemma walk_bound [RankMetric L] (v : V.Resident) {B : Book g ι m} (ht : D.Formula T)
    {Y} (p : M.PSD Y) (h : B.Walk T Y w) :
    -P.glow Y (P.view B T) ≤ w := by
  obtain ⟨x,rfl⟩ := p.gram
  exact ((P.clear v B ht).quote_glow v x).le_of_bound (fun _ => walk_charge v ht h)

end Parlor
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
