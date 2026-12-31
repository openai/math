module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Voyage
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Bargain
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Valid.PivotTag
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ApertureOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Safe

/-! Single-address deep prices. Apply the ClearLaw to a one-pitch reading,
with the deep single estimate supplied by pressure at a medium box.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

namespace Station.State

variable {e : Station P} (y : e.State)

/-- Single address reading. -/
def one (l : ℤ) : Reading e.g y.A where
  B := e.wire
  D := e.showGas (e.scalar 2 0)
  hot τ := pivot e.c y.p .low (e.row .low (τ l))
  cold _ := e.c.tag (.right y.A _) (-temp e.W)

variable (h : e.Fit) {B : Box} {p : Nat.Primes} {a : Aperture e.g B} (ha : a.Sound p)
include h ha

lemma one_eq (l r) :
    (y.one l).price y.y a r =
      ask e.c y.p .low (a.stage y.y) (e.scalar 2 0)
        (fun i => e.row .low (a.rays r i l)) :=
  Bargain.pivot_cost h.valid _ ha.sound ..

lemma one_self (l) :
    (y.one l).price y.y a l ≤ y.term .low .low (e.scalar 2 0) B := by
  let d := e.showGas (e.scalar 2 0)
  let F := fun i => pivot e.c y.p .low (e.row .low i)
  let G := fun _ : e.g.Addr => e.c.tag (.right y.A e.wire) (-temp e.W)
  have g := add_le_add
    (ha.cost h.sound.toSlotLaw y.y d F)
    (ha.cost h.sound.toSlotLaw y.y d G)
  unfold term
  rw [← Bargain.pivot_cost h.valid _ (e.g.scene_sound h.sound.toSlotLaw _)]
  refine le_trans ?_ g
  unfold Reading.price
  have hf : (y.one l).hot ∘ a.rays l = F ∘ a.addr 0 := by
    funext i
    exact congrArg F (a.rays_self _ _)
  rw [hf]
  exact le_rfl

end Station.State

namespace Farm.Clear

variable {f : Farm P U}

private lemma one_clear (h : f.Healthy) (y : f.State) (l : I → ℤ) :
    f.s.Clear (fun i => (y i).one (l i)) := by
  constructor
  · exact h.tame_safe (h.ok.mono fun _ hi => hi.safe_scalar ..)
  · exact h.ok.mono fun _ hi τ => hi.valid.pivot_add_opposite _ .low _
  · exact ⟨_,f.moderate_bound,fun _ => h.soft_safe (h.ok.mono fun _ hi => hi.safe_pivot ..)⟩
  · refine ⟨_,f.moderate_bound,fun _ => h.soft_safe ?_⟩
    filter_upwards [h.ok] with i hi
    have g := hi.safe_wire (.right (y i).A _) (t := -1) (by
      simpa using hi.one.trans hi.le_cycle)
    rwa [neg_one_mul] at g

private lemma thirds {x y} (h : f.s.CostLE (U.cls x) (3 * U.cls y)) :
    ∀ᶠ i in U.f, x i ≤ 3 * y i + 1 := by
  have e : 3 * U.cls y = U.cls (fun i => 3 * y i) := by ultra with i; rfl
  rw [e] at h
  simpa using f.cost_le h 0

lemma deep_one {y : f.State} {k : f.Sky} (hc : Clear y k) (hf : f.Healthy) (hy : f.Tuned y)
    {w : Window} (hp : w.p ∈ P.sig.good) (a : Arc) (l : ℤ) :
    ∀ᶠ i in U.f,
      ((y i).one ((f i).deep w.p l)).deep (y i).y (k i)
        (f i).toScale w a ≤ (f i).M ^ 58 := by
  have g := thirds (hc.law.deep w (hf.good hp) a
    (one_clear hf y (fun i => (f i).deep w.p l)) l)
  have b := hy.absolute (f.depth_medium w.p a l)
  filter_upwards [g,b,hc.window hf.toFit hp,hf.ok] with i gi bi wi hi
  have e := ((y i).one_self hi.toFit (wi _) ((f i).deep w.p l)).trans bi
  apply gi.trans
  calc
    _ ≤ 3 * (f i).M ^ 57 + 1 := add_le_add
      (mul_le_mul_of_nonneg_left e (by norm_num)) le_rfl
    _ ≤ _ := by linarith only [hi.large.grows 57 58,hi.large.big 57]

end Farm.Clear

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
