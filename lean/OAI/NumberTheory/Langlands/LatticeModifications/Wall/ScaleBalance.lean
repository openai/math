module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleAudit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord.Studio

/-!
# Comparing the prices

`Accord.balance` puts the chamber and joint calculations together.
See `Channel.reaudit` and `Channel.square` to compute both prices on
genuine high rigs using the same invoices (any valid realizations).
`Balance.correction` for the vertical interpretation, `Offset.check_out`
for reading on sheets.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Lab Film AG Space _root_.Filter Ordnance ChartBook
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {b : B.ChartBook τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}


/-- Fees of order j, financed from aperture in direction y. -/
def faceValue (q : Counter S σ) (j : ℕ) (y : σ → ℝ) : Submodule ℂ (Meter q → ℂ) :=
  Submodule.span ℂ {r | ∃ s, r = chip s ∧ q.dir.Eligible s ∧
    ∃ (t : RateTag) (a : ℝ), t.j = j ∧ q.dir.Cheap s t a (q.dir.old.vec y)}

section
omit [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)] [ChowBM R.k] [Biv (Space R.k)]
  [ChowCharge R.k] [ReelBase R] [ReelLegend R]

variable {s : A.ChartBook σ} {X : A.Rig} {Y : B.Rig}
    {x : s.shelf.Active X} {y : b.shelf.Active Y} {z : σ → ℝ}

lemma Invoice.face {D : Setting R} {P : D.Batch} {k} {l : Allowance j} {due t}
    (h : Invoice P k l x z due t) (c) :
    record x (due c) ∈ faceValue (s.q X) j z := by
  rw [h.bill]
  refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span ⟨_,rfl,h.eligible n,_,_,l.order,h.cheap n⟩

lemma paidFace (w : Freighter f x y) :
    faceValue (s.q X) j z ≤ (faceValue (b.q Y) j (rx f.width z)).comap w.paidMore := by
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl,ht,m,r,g,cheap⟩
  change w.paidMore (chip t) ∈ faceValue _ _ _
  rw [w.chip_more]
  exact Submodule.subset_span ⟨_,rfl,ht.pass w.pass,m,r,g,cheap.pass_old w.pass⟩

def gradePrice (s : A.ChartBook σ) (j : ℕ) (z : σ → ℝ) : Submodule ℂ s.Prices where
  carrier := {v | ∀ᶠ X : A.Rig in atTop, ∀ x : s.shelf.Active X,
    record x v ∈ faceValue (s.q X) j z}
  zero_mem' := .of_forall fun _ _ => by rw [map_zero]; exact Submodule.zero_mem _
  add_mem' h k := (h.and k).mono fun _ ⟨h,k⟩ x => by
    rw [map_add]; exact Submodule.add_mem _ (h x) (k x)
  smul_mem' _ _ h := h.mono fun _ h x => by
    rw [map_smul]; exact Submodule.smul_mem _ _ (h x)

lemma paidGrade {r : Freight s b f} {v m}
    (h : r.Carries v m) (g : s.Scaffold) (rg : r.Good)
    (hv : v ∈ s.purse) (hu : v ∈ gradePrice s j z) :
    m ∈ gradePrice b j (rx f.width z) := by
  have := g.ample
  change ∀ᶠ _ : A.Rig in atTop, _ at hu
  obtain ⟨X,x,hX,k⟩ := (g.active.and (hu.and (h.square g rg hv).curry)).exists
  refine (k.and (rg.launch x)).mono fun _ ⟨read,launch⟩ y => ?_
  obtain ⟨w,r⟩ := launch y
  rw [read w r]
  exact paidFace w (hX x)

end

variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

theorem Compact.gradePrice_mem (h : Compact A d i j e) (g : (A.alcove d).Scaffold)
    (z) : measure A d i j e z ∈ gradePrice (A.alcove d) j 1 := by
  have e : (gradePrice (A.alcove d) j 1).mkQ ∘ₗ measure A d i j e = 0 := by
    refine MarkCH.inject_ext _ fun _ W w => (Submodule.Quotient.mk_eq_zero _).mpr ?_
    obtain ⟨u⟩ := h.plans W
    obtain ⟨l,hl⟩ := h.allowance u
    obtain ⟨P,c,rfl,m⟩ := h.menus u w
    refine ((h.cooks u m).and (h.house_invoice g hl m)).mono fun _ ⟨k,r⟩ x => ?_
    obtain ⟨t⟩ := k x
    exact (r t).face c
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun e z)

theorem Channel.gradePrice_mem (h : Channel p i j e) (z) :
    shipped p i j e z ∈ gradePrice b j (rx f.width 1) :=
  paidGrade (h.compact.shipped h.sa h.pg z) h.sa h.pg (h.compact.purse z)
    (h.compact.gradePrice_mem h.sa z)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance

open Lab _root_.Filter

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}


namespace ChartBook

variable {X : A.Rig}

/-- Two real prices, both sides ripe; discrepancy in loss; both paid
records in the face-value grade (respective apertures). -/
structure Balance (x : b.shelf.Active X) (I : Interval) (j : ℕ)
    (z w : σ → ℝ) (u v : b.Prices) : Prop where
  ripe_left : u ∈ ripe x
  ripe_right : v ∈ ripe x
  face_left : record x u ∈ WT.faceValue (b.q X) j z
  face_right : record x v ∈ WT.faceValue (b.q X) j w
  gap : record x u - I.ratio • record x v ∈ I.loss (b.q X)

variable {x : b.shelf.Active X} {I : Interval} {j : ℕ}
    {z w : σ → ℝ} {u v : b.Prices}

lemma Close.balance (h : b.Close I u v) (g : b.Scaffold)
    (hu : u ∈ b.purse) (hv : v ∈ b.purse)
    (l : u ∈ WT.gradePrice b j z) (r : v ∈ WT.gradePrice b j w) :
    ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, Balance x I j z w u v := by
  rw [recorded hu,recorded hv] at h
  change ∀ᶠ _ : A.Rig in atTop, _ at l r
  filter_upwards [ripening g hu,ripening g hv,l,r,h.rig] with X a b c d e x
    using ⟨a x,b x,c x,d x,e x⟩

namespace Balance

variable (h : Balance x I j z w u v)
include h

lemma flat (e : I ≠ .wall) :
    record x u = I.ratio • record x v := by
  have k := h.gap
  rw [Interval.loss_bot e] at k
  exact sub_eq_zero.mp k

lemma comparison (p : Paper (b.q X))
    (free : I ≠ .wall ∨ p.vertical_free) :
    checkOut x p u = I.ratio • checkOut x p v :=
  p.sketch_paid (record_mem _ _) (record_mem _ _) h.gap free

lemma correction : ∃ D, Offset D (record x (u - I.ratio • v)) := by
  rw [map_sub,map_smul]
  exact Interval.loss_vertical h.gap

end Balance
end Wall.Ordnance.ChartBook

namespace Wall.WT

open AG _root_.Filter Lab Setting Lamp Mint Ordnance

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a b : ℕ} {d : Dial S σ} {d' : Dial T τ}
    {i : R.I}
    {E : B.Edition ρ}
    {f : Chord (A.usingLabels B.D) σ B ρ} {g : (τ → ℚ) →ₗ[ℚ] (ρ → ℚ)}
    {p : Freight ((A.usingLabels B.D).alcove d) E.chart f}
    {j : ℕ} {e : (S.profile i).Aux → ℕ} {e' : (T.profile i).Aux → ℕ}
    {I : Interval} {r : ℕ → ℕ} {L : ∀ {a}, Input S i a → Input T i (r a)}

open Space
variable [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    [PlateauAPI R]

open ChartBook

namespace Accord
variable {M : MarkCH B.D.stepRep (S.profile i).word →ₗ[ℂ] MarkCH B.D.stepRep (T.profile i).word}
    (h : Accord A B d' i g p I j e e' M)

variable (armed : B.Armed)

include h armed
variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]

/-- The two charges, after shipping, on each high joint rig. -/
theorem balance (z) :
    ∀ᶠ Y : B.Rig in atTop, ∀ y : E.chart.shelf.Active Y,
      Balance y I j (rx f.width 1) (rx g 1)
        (WT.shipped p i j e z)
        (WT.shipped (Freight.widen (B.alcove d') E.chart g) i j e' (M z)) := by
  apply Close.balance _ h.gc (h.leftChannel.sent _) ((h.rightChannel armed).sent _)
    (h.leftChannel.gradePrice_mem _) ((h.rightChannel armed).gradePrice_mem _)
  rw [← h.imported_eq armed]
  exact h.paid z

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Accord
