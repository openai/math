module

public import OAI.NumberTheory.Langlands.LatticeModifications.TillBox
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Quay

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab Film _root_.Filter _root_.Topology Euler Wall Wall.Ordnance
open scoped CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    {b : A.ChartBook σ} {d : B.ChartBook τ}
    {f : Chord A σ B τ}
    {X : A.Rig} {Y : B.Rig}
    {x : b.shelf.Active X} {y : d.shelf.Active Y}

namespace Wall.Ordnance
namespace ChartBook

def snapshot (s : b.Spot → ℂ) (x : b.shelf.Active X) : Meter (b.q X) → ℂ :=
  fun m => s ⟨X,x,m⟩

def Packed (b : A.ChartBook σ) (z : b.Prices) :=
  ∀ s : b.Spot → ℂ, z = s →
    ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, snapshot s x ∈ boxOffice (b.q X)

lemma packed_of (s : b.Spot → ℂ)
    (h : ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, snapshot s x ∈ boxOffice (b.q X)) :
    b.Packed s := by
  intro t e
  filter_upwards [h,(in_season _).mp (Germ.coe_eq.mp e.symm)] with X g i x
  rw [show snapshot t x = snapshot s x from funext (i x)]
  exact g x

def packing (b : A.ChartBook σ) : Submodule ℂ b.Prices where
  carrier := {z | b.Packed z}
  zero_mem' := packed_of (fun _ => 0) (.of_forall (fun _ _ => Submodule.zero_mem _))
  add_mem' {u v} h k := by
    induction u using Germ.inductionOn with | _ s =>
    induction v using Germ.inductionOn with | _ t =>
    refine packed_of (fun x => s x + t x) ?_
    filter_upwards [h s rfl,k t rfl] with X h₁ k₁ x
    exact Submodule.add_mem _ (h₁ x) (k₁ x)
  smul_mem' c u h := by
    induction u using Germ.inductionOn with | _ s =>
    refine packed_of (fun x => c • s x) ?_
    filter_upwards [h s rfl] with X h₁ x
    exact Submodule.smul_mem _ c (h₁ x)

def purse (b : A.ChartBook σ) := b.packing ⊓ b.stable

lemma snapshot_eq {s t : b.Spot → ℂ} (e : (s : b.Prices) = t) :
    ∀ᶠ X : A.Rig in atTop, ∀ x : b.shelf.Active X, snapshot s x = snapshot t x :=
  ((in_season _).mp (Germ.coe_eq.mp e)).mono fun _ i x => funext (i x)

end ChartBook

open ChartBook

namespace Freight
variable {p : Freight b d f}

lemma Settles.more {s t} (h : p.Settles s t) :
    ∀ᶠ X : A.Rig in atTop, ∀ᶠ Y : B.Rig in atTop,
    ∀ {x : b.shelf.Active X} {y : d.shelf.Active Y} (i : Freighter f x y), p.ships i →
      snapshot t y = i.paidMore (snapshot s x) := by
  filter_upwards [h] with X g
  filter_upwards [g] with Y k x y i hi using funext (k i hi)

lemma Carries.purse {u v} (h : p.Carries u v) (pg : p.Good) (sb : b.Scaffold)
    (hu : u ∈ b.purse) : v ∈ d.purse := by
  refine ⟨?_,h.stable pg sb⟩
  let := sb.ample
  intro t eq
  subst v
  induction u using Germ.inductionOn with | _ s =>
  obtain ⟨X,x,m,l⟩ := (sb.active.and ((hu.1 s rfl).and h.settles.more)).exists
  filter_upwards [pg.launch x,l] with Y j k y
  obtain ⟨i,u⟩ := j y
  rw [k i u]
  exact i.paidMore_chip (m x)

end Freight

lemma ChartBook.purse_watch (sb : b.Scaffold)
    (s : b.Spot → ℂ) (hs : (s : b.Prices) ∈ b.purse) :
    ∃ (X : A.Rig) (x : b.shelf.Active X),
    ∀ᶠ Y : A.Rig in atTop, ∀ y : b.shelf.Active Y,
    ∀ {F : Matinee b} (v : F.Valid),
      v.kiosk y (snapshot s y) = v.kiosk x (snapshot s x) := by
  let := sb.ample
  obtain ⟨X,x,m,l⟩ := (sb.active.and ((hs.1 s rfl).and
    (Freight.Carries.settles hs.2).more)).exists
  refine ⟨X,x,?_⟩
  filter_upwards [eventually_ge_atTop X,sb.push x,l] with Y a j k y F v
  obtain ⟨a⟩ := a
  obtain ⟨i,n,-⟩ := j y a
  rw [k i n]
  exact v.tally_kiosk i (m x)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
