module

public import OAI.NumberTheory.Langlands.LatticeModifications.TillBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Show

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance

open Lab Film

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {q : Counter S σ}

namespace Paper
variable (w : Paper q) {x y : Meter q → ℂ}

/-- A paid reading of any bundle, the unique polynomial giving its readings
on all meters of this paper. -/
def sketch (x : Meter q → ℂ) :=
  Classical.epsilon fun z : q.desk.Poly => ∀ L : q.desk.Poly →ₗ[ℂ] ℂ, L z = x (w.meter L)

lemma sketches (hx : x ∈ boxOffice q) :
    ∀ L : q.desk.Poly →ₗ[ℂ] ℂ, L (w.sketch x) = x (w.meter L) := by
  apply Classical.epsilon_spec (p := fun z => ∀ L : q.desk.Poly →ₗ[ℂ] ℂ, L z = x (w.meter L))
  induction hx using Submodule.span_induction with
  | mem _ h => obtain ⟨s,_,rfl⟩ := h; exact ⟨w.read s,fun _ => rfl⟩
  | zero => exact ⟨0,fun L => map_zero L⟩
  | add _ _ _ _ a b =>
    obtain ⟨u,g⟩ := a
    obtain ⟨v,h⟩ := b
    exact ⟨u+v,fun L => by rw [map_add,g,h]; rfl⟩
  | smul c _ _ a =>
    obtain ⟨u,g⟩ := a
    exact ⟨c • u,fun L => by rw [map_smul,g]; rfl⟩


private lemma ext {u v : q.desk.Poly} (h : ∀ L : q.desk.Poly →ₗ[ℂ] ℂ, L u = L v) :
    u = v := MvPolynomial.ext _ _ fun a => h (MvPolynomial.lcoeff ℂ a)

lemma sketch_chip {s} (e : q.dir.Eligible s) :
    w.sketch (chip s) = w.read s :=
  ext fun L => w.sketches (chip_mem e) L

lemma sketch_zero : w.sketch 0 = 0 :=
  ext fun L => (w.sketches (Submodule.zero_mem _) L).trans (map_zero L).symm

lemma sketch_add (hx : x ∈ boxOffice q) (hy : y ∈ boxOffice q) :
    w.sketch (x+y) = w.sketch x + w.sketch y :=
  ext fun L => by
    rw [map_add,w.sketches ((boxOffice q).add_mem hx hy),w.sketches hx,w.sketches hy]; rfl

lemma sketch_smul (c : ℂ) (hx : x ∈ boxOffice q) :
    w.sketch (c • x) = c • w.sketch x :=
  ext fun L => by
    rw [map_smul,w.sketches ((boxOffice q).smul_mem _ hx),w.sketches hx]; rfl

lemma sketch_defect {m : Interval} (hx : x ∈ boxOffice q) (hy : y ∈ boxOffice q)
    (h : x - m.ratio • y ∈ m.loss q) :
    ∃ D ∈ q.desk.vertical, ∀ w : Paper q,
      w.sketch x - m.ratio • w.sketch y = Euler.diff D w.χ := by
  obtain ⟨D,k,v⟩ := Interval.loss_vertical h
  refine ⟨D,k,fun w => ext fun L => ?_⟩
  rw [map_sub,map_smul,w.sketches hx,w.sketches hy]
  exact v _ _ (w.plays L)

lemma sketch_paid {m : Interval} (hx : x ∈ boxOffice q) (hy : y ∈ boxOffice q)
    (h : x - m.ratio • y ∈ m.loss q) (free : m ≠ .wall ∨ w.vertical_free) :
    w.sketch x = m.ratio • w.sketch y := by
  refine ext fun L => ?_
  rw [map_smul,w.sketches hx,w.sketches hy]
  apply sub_eq_zero.mp
  change (x - m.ratio • y) (w.meter L) = 0
  rcases free with n|n
  · rw [Interval.loss_bot n,Submodule.mem_bot] at h
    rw [h]; rfl
  · exact (w.plays L).no_loss h n

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Paper
