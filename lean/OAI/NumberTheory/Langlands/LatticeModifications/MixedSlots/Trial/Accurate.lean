module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Profiles
import OAI.Geometry.Langlands.DisplacementConv
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Drawers
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Recorder
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Receipt
import OAI.NumberTheory.Langlands.LMS.Embedding

/-!
# Tracking from budget receipts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open ArithmeticIntersections Arith Duration EN

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

namespace Trial

open Geometry.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}] [SlopeTensor B.R] [NeutralTensor B.R]
  [(B.prime p).Central]
variable (a : Trial w) (t : w.Tree) (τ : a.Times)

local notation "meter₀" => a.assay f t τ

/-- The rectangle pays for its recession cut within proportionate error. -/
def Paid (i : a.I) (x : a.Pose i) (e : EncoreSeat (B.prime p)) (δ : ℝ) :=
  ∃ l, l = (1 - δ/2) * a.mass i ∧ l ≤ rk (a.cut (vox f e) i x) ∧
    Pays f e (a.W i) (a.rect f t τ i x) (a.cut (vox f e) i x)
      l (l + δ * a.mass i)

/-- Eventual payment throughout any tier. -/
def Accurate :=
  ∀ δ, 0 < δ → δ ≤ 1 → ∀ n, ∀ᶠ i in a.U.f, ∀ x, a.Allows n i x →
    ∀ e, a.Paid f t τ i x e δ

variable (e : a.I → EncoreSeat (B.prime p))

def seated : Audition a (f.fleet p) where
  C i := (e i).C
  vox i := vox f (e i)
  has i := ⟨inferInstance, (e i).s, (e i).actual, rfl⟩

variable [B.R.Complete]

lemma comparison (b : Price a.Pose) (z : Sample a.Pose) (i : a.I)
    {k H δ : ℝ} (hH : 0 ≤ H) (hs : H ≤ a.W i)
    (δ0 : 0 ≤ δ) (budget : (z i).card * a.mass i ≤ k * a.scale f i)
    (hb : ∀ x, b ⟨i,x⟩ ≤ H)
    (h : ∀ x ∈ z i, a.Paid f t τ i x (e i) δ) :
    |(meter₀).total b z i (e i).s.e - (a.seated f e).capsule.cost a.viewport b z i| ≤
      k * H * δ := by
  let Y (x) := read f (e i) (a.rect f t τ i x)
  let row := singRow f (e i) (a.lab R i)
  have dim : row.dim = 1 := ((e i).s.rows.row_dim _).trans (f.lift.dim ..)
  have bill := invoice (s := z i) (A := row) Y (a.cut (vox f (e i)) i)
    (fun x => b ⟨i,x⟩) (fun _ => δ * a.mass i) hH hs (by
      intro x hx
      obtain ⟨l,_,lo,pay⟩ := h x hx
      exact ⟨hb x, mul_nonneg δ0 (a.mass_pos i).le, l,
        by rwa [dim, inv_one, one_mul], a.W i, hs, pay.2⟩)
  rw [dim, inv_one, one_mul, Finset.sum_const, nsmul_eq_mul] at bill
  have total : (meter₀).total b z i (e i).s.e =
      gap (choosePile 0 (z i) Y (fun x => b ⟨i,x⟩)) 0 / a.scale f i := by
    let g := (e i).s.emb
    simp only [assay]
    rw [← g.gap_map, eval_offer, choosePile_map _ g.map_sup g.map_shift, g.map_zero]
    rfl
  have pos : 0 < a.scale f i := a.unit_pos ..
  have unit : (a.seated f e).capsule.unit i = a.scale f i := rfl
  have width : a.viewport.width i = 1 := rfl
  rw [total, Capsule.cost, width, one_mul, unit, ← sub_div, abs_div,
      abs_of_pos pos, div_le_iff₀ pos]
  simp only [Capsule.item, width, one_mul]
  apply bill.trans
  calc
    _ = ((z i).card * a.mass i) * H * δ := by ring
    _ ≤ k * a.scale f i * H * δ := by gcongr
    _ = _ := by ring

variable {a f t τ}

lemma Accurate.tracks (h : a.Accurate f t τ) :
    Tracks meter₀ (fun i => (e i).s.e) (a.seated f e) := by
  rintro b ⟨M,bound⟩ ⟨z,n,k,budget⟩
  let H := max M 0
  refine Metric.tendsto_nhds.mpr fun ε pos => ?_
  obtain ⟨δ,hδ,le,small⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ k * H * δ < ε := by
    have : ContinuousAt (fun δ => k * H * δ) 0 := by fun_prop
    have : ∀ᶠ δ in nhds 0, k * H * δ < ε :=
      this.eventually (gt_mem_nhds (by simpa))
    exact ((eventually_mem_nhdsWithin (s := Set.Ioi (0:ℝ))).and
      (((ge_mem_nhds zero_lt_one).and this).filter_mono nhdsWithin_le_nhds)).exists
  filter_upwards [budget, a.grows.eventually (eventually_ge_atTop H),
    h δ hδ le n] with i B wide good
  rw [Real.dist_eq, sub_zero]
  exact (a.comparison f t τ e b z i (le_max_right ..) wide hδ.le B.2
    (fun _ => le_max_of_le_left (le_of_abs_le (bound _)))
    (fun _ hx => good _ (fun c => (B.1 _ hx c).1) _)).trans_lt small

lemma Accurate.recordable (h : a.Accurate f t τ) (g : Encore (B.prime p)) :
    Recordable meter₀ (f.fleet p) :=
  ⟨a.meter f t τ, rfl, rfl, rfl, fun e => by
    have he : (fun i => (g.seat (e i)).s.e) = e := funext (fun _ => g.agrees _)
    exact ⟨a.seated f _, he ▸ h.tracks _⟩⟩

omit [B.R.Complete] in
lemma Accurate.profile (h : a.Accurate f t τ) (g : Encore (B.prime p)) :
    a.Profile f t τ := by
  intro δ pos le n
  filter_upwards [h δ pos le n] with i hi x hx e
  obtain ⟨e,rfl⟩ : ∃ s : EncoreSeat (B.prime p), s.s.e = e := ⟨_,g.agrees e⟩
  intro z
  obtain ⟨l,rfl,_,_,_,lower,y,_,gt,small,upper⟩ := hi x hx e
  let u := e.s.emb
  change u z ≤ y at gt
  have dist : displacement 0 (u z) = displacement 0 z := by
    rw [← u.map_zero]
    refine displacement_of_gap (fun t => ?_)
    rw [← u.map_shift, LMS.Embedding.gap_map]
  refine ⟨u.map_le_map.mp ((gt.trans small).trans_eq (u.map_zero _).symm),?_,?_⟩
  · rw [Duration.face,← dist]; exact lower
  · rw [ceil,← dist,← ceil,ceil_eq]
    rw [ceil_eq] at upper
    exact (profit_mono gt _).trans (upper.trans_eq (by ring))

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
