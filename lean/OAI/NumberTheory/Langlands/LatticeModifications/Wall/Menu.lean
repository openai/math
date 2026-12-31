module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScaleFace

/-!
# Menus for step weights

Basic request:
* give finitely many independent coin tests with coefficients (a `Batch`);
* request recipe at each (including sufficiently many sectors, a
  common finite set modulo an integer shift);
* total them with Haar factors times coefficients.

Batch is always available for any step weight, with coins as fine
as needed.

In chamber, every sufficiently refined rig reads the menu (deploy
booked legs simultaneously). Any such reading computes the correct
germ of the step measure.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Topology.Langlands

open Filter Plaques

variable {R : Roster} {D : Setting R}

structure Setting.Batch (D : Setting R) where
  I : Type
  [finite : Fintype I]
  V : I → Subgroup R.JAll
  plaque : I → Set D.D
  co (i) : IsCO (V i)
  small (i) : plaque i ∈ D.plaques.small

attribute [instance] Setting.Batch.finite

namespace Setting.Batch

def step (P : D.Batch) (c : P.I → ℂ) :=
  ∑ i, c i • D.plaques.bit (P.small i)

def factors (P : D.Batch) (s : Finset ℤ) (c : P.I → ℂ) (i : P.I × s) :=
  c i.1 * (R.Haar.real (P.V i.1) : ℂ)

end Setting.Batch

lemma AfterFine.batch {p} (e : AfterFine D p) (z) :
    ∃ (P : D.Batch) (c : P.I → ℂ), (∀ i, p (P.V i) (P.plaque i)) ∧ P.step c = z := by
  let q (z) := ∃ (P : D.Batch) (c : P.I → ℂ), (∀ i, p (P.V i) (P.plaque i)) ∧ P.step c = z
  refine e.step q ?_ ?_ ?_ ?_ z
  · let P : D.Batch :=
      { I := Empty, V := nofun, plaque := nofun, co := nofun, small := nofun }
    exact ⟨P,nofun,nofun,by simp [P,Setting.Batch.step]⟩
  · rintro _ _ ⟨P,c,h,rfl⟩ ⟨Q,d,g,rfl⟩
    let N : D.Batch :=
      { I := P.I ⊕ Q.I
        V := Sum.elim P.V Q.V
        plaque := Sum.elim P.plaque Q.plaque
        co := by
          rintro (i|i)
          · exact P.co i
          · exact Q.co i
        small := by
          rintro (i|i)
          · exact P.small i
          · exact Q.small i }
    refine ⟨N,Sum.elim c d, ?_, ?_⟩
    · rintro (i|i)
      · exact h i
      · exact g i
    · simp [N,Setting.Batch.step,Fintype.sum_sum_type]
  · rintro a _ ⟨P,c,h,rfl⟩
    exact ⟨P,fun i => a*c i,h,by simp [Setting.Batch.step,Finset.smul_sum,mul_smul]⟩
  · intro V co b ok hb
    let P : D.Batch :=
      { I := Unit
        V := fun _ => V
        plaque := fun _ => b
        co := fun _ => co
        small := fun _ => hb }
    exact ⟨P,fun _ => 1,fun _ => ok,by simp [P,Setting.Batch.step]⟩

namespace Ordnance.Offer

variable {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]

/-- Adequate finite menu. Read over row set P.I × s
with sector index shifted by k. -/
structure Menu (w : A.Offer σ) (P : A.D.Batch) (s : Finset ℤ) (k : ℤ) : Prop where
  test (i) : w.CanTest (P.V i) (P.plaque i)
  large : w.sectors ⊆ s.image (· + k)

def request (w : A.Offer σ) (P : A.D.Batch) (s : Finset ℤ) (k : ℤ)
    (i : P.I × s) : A.Leaf σ :=
  w.test (i.2.val+k) (P.plaque i.1)

/-- Loading a menu on a given active rig, using the indicated chord. -/
abbrev Serve (w : A.Offer σ) (P : A.D.Batch) (s : Finset ℤ) (k : ℤ)
    (f : Chord A σ B τ) (b : B.ChartBook τ) {Y} (h : b.shelf.Active Y) :=
  (i : P.I × s) → Dock (w.request P s k i) f b h

abbrev House (w : A.Offer σ) (P : A.D.Batch) (s : Finset ℤ) (k : ℤ)
    (b : A.ChartBook σ) {Y} (h : b.shelf.Active Y) :=
  w.Serve P s k (.refl ..) b h

variable {w : A.Offer σ} {P : A.D.Batch} {s : Finset ℤ} {k : ℤ}

lemma exists_menu (e : AfterFine A.D w.CanTest) (z) :
    ∃ (P : A.D.Batch) (c : P.I → ℂ), P.step c = z ∧ w.Menu P w.sectors 0 := by
  obtain ⟨P,c,t,d⟩ := e.batch z
  exact ⟨P,c,d,t,by simp⟩

namespace Menu

variable {b : A.ChartBook σ}
    (m : w.Menu P s k) (v : w.Valid b) (g : b.Scaffold)
    (e : AfterFine A.D w.CanTest)

include m v

lemma coarse (i) :
    A.D.plaques.Coin w.U w.O (flood w.U (P.plaque i)) :=
  (m.test i).2.pay v.patrol v.co (m.test i).1

lemma unique (i) : (w.request P s k i).book.Unique :=
  v.unique _ (m.coarse v _)

include g

lemma serves :
    ∀ᶠ Y : A.Rig in atTop, ∀ h : b.shelf.Active Y, Nonempty (w.House P s k b h) := by
  have d : ∀ᶠ Y : A.Rig in atTop, ∀ i, ∀ h : b.shelf.Active Y,
      Nonempty ((w.request P s k i).Home b h) :=
    eventually_all.mpr fun _ => v.docks g _ (m.coarse v _)
  exact d.mono fun _ j h => ⟨fun i => (j i h).some⟩

include e

lemma row (i) :
    w.fare b (A.D.plaques.bit (P.small i)) =
      (↑(R.Haar.real (P.V i)) : ℂ) •
        ∑ δ : s, (w.request P s k (i,δ)).ask b := by
  rw [v.fare_bit e g (P.co i) (m.test i) m.large,Finset.sum_image,←Finset.sum_attach]
  · rfl
  · exact (add_left_injective k).injOn

lemma cost (c) :
    w.fare b (P.step c) =
      ∑ i, P.factors s c i • (w.request P s k i).ask b := by
  rw [Setting.Batch.step,map_sum,Fintype.sum_prod_type]
  simp only [map_smul,m.row v g e, ← mul_smul, Finset.smul_sum, Setting.Batch.factors]

end Menu

def plate {N : Type*} [AddCommMonoid N] [Module ℂ N]
    {f : Chord A σ B τ} {d : B.ChartBook τ} {Y} {h : d.shelf.Active Y}
    (squad : w.Serve P s k f d h) (c : P.I → ℂ)
    (read : (d.q Y).desk.Script → N) :=
  ∑ i, P.factors s c i • read (squad i).load

/-- Correspondence of the template bill with any actual
house plate can be used pointwise on all coefficients. -/
def printed (w : A.Offer σ) (b : A.ChartBook σ) (P : A.D.Batch)
    (s : Finset ℤ) (k : ℤ) (c : P.I → ℂ) (t : b.Spot) :=
  ∑ i, P.factors s c i • (w.request P s k i).report t

namespace Menu

variable {b : A.ChartBook σ}
    (m : w.Menu P s k) (v : w.Valid b) (g : b.Scaffold)
    (e : AfterFine A.D w.CanTest)

include m v

lemma see {Y} {h : b.shelf.Active Y} (f : w.House P s k b h)
    (u : Meter (b.q Y)) (c) :
    w.printed b P s k c ⟨Y,h,u⟩ = plate f c u.eval := by
  unfold printed plate
  exact Finset.sum_congr rfl fun i _ => congrArg (P.factors s c i • ·)
    ((w.request P s k i).report_eq (m.unique v i) ⟨Y,h,u⟩ (f i))

include g e

lemma printed_germ (c) :
    w.fare b (P.step c) = w.printed b P s k c := by
  let f (i) : b.Spot → ℂ :=
    (P.factors s c i) • (w.request P s k i).report
  have t : w.printed b P s k c = ∑ i, f i := by
    funext; rw [Finset.sum_apply]; rfl
  rw [m.cost v g e,t]
  exact (map_sum (Germ.coeAddHom b.season) f _).symm

end Menu
end Ordnance.Offer
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
