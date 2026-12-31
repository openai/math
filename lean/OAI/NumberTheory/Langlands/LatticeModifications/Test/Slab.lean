module

public import OAI.NumberTheory.Langlands.DG.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkPrice
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.RateAPI
import OAI.NumberTheory.Langlands.BenchNear

/-!
# Translation and slab-linking criteria for tester packets
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab Collapse _root_.CategoryTheory _root_.Filter Topology
open scoped NNRat


variable {ι : Type} (S : Test ι)

def Moves (F : Enh S.T S.T) (v : ι → ℝ) : Prop :=
  ∀ a : S.Packet, S.rank a = 1 →
    ∃ b : S.Packet, S.rank b = 1 ∧ qr (S.label b) = qr (S.label a) + v ∧
      Nonempty (F.ob (S.gen.obj a) ≅ S.gen.obj b)

/-- Slab orthogonality near a real gap. -/
def Shelter (k : Mark S.T) (g : ι → ℝ) : Prop :=
  ∀ᶠ t in 𝓝 g, ∀ a b : S.Packet, qr (S.label b) - qr (S.label a) = t →
    ∀ {c : S.T.Obj} {f}, S.T.triCat.tri (k.arrow (S.gen.obj b)) (f : _ ⟶ c) →
      ∀ i : ℤ, 0 < i → Subsingleton ((S.T.hom (S.gen.obj a) c).H i)

variable {C : DGCat.{0}}

def Knock (k : Mark S.T) (X : Enh S.T C) : Prop :=
  (X.post S.T.bar).h.map k.s = 0

/-- Objectwise consequences needed of precomposition by a tester mark. -/
structure Plays (k : Mark S.T) (m : Mark (S.Rep C)) : Prop where
  iso (X) : Nonempty (m.obj X ≅ X.comp k.T)
  knock (X) : m.arrow X = 0 → S.Knock k X

structure Slabs [Stable C] (P : Price C.triCat) (h : S.Feasible C) : Prop where
  quote {F v} : S.Moves F v →
    ∀ z ∈ S.cone.ctube, (S.venue P h).P.Quotes (S.venue P h).P
      ((F.pre C).h.obj) (z - rc v) z 1
  high {k : Mark S.T} {v w} : S.Moves k.T v → S.Shelter k (-w - v) →
    ∀ {z}, z ∈ S.cone.tube → ∀ {X a}, S.Knock k X →
      ((S.venue P h).P.price z).High a X →
      ((S.venue P h).P.price (z + rc w)).High a X

class SlabLaw : Prop where
  slabs {ι : Type} {S : Test ι} {d} {C : DGCat.{0}} [Stable C]
    {P : Price C.triCat} {h} : S.Rich d → P.Complete → S.Slabs P h

variable {S} [Stable C] {P : Price C.triCat}

theorem Rich.slabs [SlabLaw] {d h} (r : S.Rich d) (p : P.Complete) :
    S.Slabs P h := SlabLaw.slabs r p

namespace Slabs

variable {h : S.Feasible C} (s : S.Slabs P h)
include s

theorem translates {k : Mark S.T} {v m} (a : S.Moves k.T v) (b : S.Plays k m) :
    m.Translates (S.venue P h).P v :=
  fun z hz => (s.quote a z hz).iso fun X => ⟨(b.iso X).some.symm⟩

/-- Horizontal triviality criterion for a mark-action on the representations.
The hypotheses don't need to identify the action fully with precomposition:
a vanishing implication suffices (e.g. Plays). -/
theorem thin [Price.InitialAPI] {E : Type} [AddCommMonoid E] [Module ℚ≥0 E]
    {A : Action (S.Rep C).triCat E} {D d q}
    (b : (S.venue P h).P.Bench D)
    (slab : ∀ x, S.cone.Pos x → ∀ t : ℝ, ∃ e : ℚ≥0, 0 < e ∧ ∃ k : Mark S.T, ∃ v,
      S.Moves k.T v ∧ S.Shelter k (x + t • q - v) ∧
      ∀ X, A.liftId.Kill (e • d) X → S.Knock k X) :
    SlidesThin A (S.venue P h).P d q := by
  intro z hz t ε hε
  let r := ε / (4 * D + 1)
  have r0 : 0 < r := by unfold r; positivity
  let x := r • im z
  have hx : S.cone.Pos x := (mem_tube.mp hz).smul r0
  obtain ⟨e,he,k,v,a,c,l⟩ := slab x hx (-t)
  let y := z + rc (t • q - x)
  have im_y : im y = im z := by unfold y; rw [map_add,im_rc,add_zero]
  have hy : y ∈ S.cone.tube := by simpa only [mem_tube,im_y] using hz
  have ride := (b.ride_real hy r0 (x := x) (by rw [im_y]; exact hx.nn.fits)).2.disp
  rw [show y + rc x = z + rc (t • q) by
    unfold y; rw [add_assoc, ← map_add, sub_add_cancel]] at ride
  have bd : (4 : ℝ) * D * r ≤ ε :=
    calc _ ≤ (4 * D + 1) * r := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
                  zero_le_one) r0.le
         _ = _ := mul_div_cancel₀ _ (by positivity)
  refine ⟨e,he,fun X m _ g => (ride.mono bd).high (s.high a ?_ hz (l X m) g)⟩
  rw [neg_smul] at c
  rw [neg_sub, sub_eq_add_neg x]
  exact c

end Slabs
end OAI.NumberTheory.Langlands.LatticeModifications.Test
