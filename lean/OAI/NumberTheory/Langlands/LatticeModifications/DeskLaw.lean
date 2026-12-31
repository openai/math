module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vox.Merchant
public import OAI.NumberTheory.Langlands.Portrait.PortraitFace
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
# Cashier law for scanner pricing
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open Rates Filter
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}

namespace Vocalist

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

/-- Gains priced at any residue join bound. -/
def Cashier [VelocityKit.{0}] [ResidueKit.{0}]
    (q : Vocalist R p C) (m : Micro) : Prop :=
  ∀ {Leg : Type} [Fintype Leg] {c : ClockData Leg} {h : Chassis c}
    {l : m.Leaf} {x : Chip} {u H t : ℝ} {b : EN.State q.geo (h.leafLab R x m l)},
  SaleOK m u H t 0 b →
  ∀ (a : ℝ) [Subsingleton (Eval C)] {A : FB C} (d : Portrait (q.vocal.draw b) A),
    ∃ k : q.vox.Desk x u H t b a, ∀ {ι : Type} [Fintype ι] (s : ι → h.Songs p m l) {r},
      r ≤ rk (Finset.univ.sup fun i => d.face (q.vox.leaf x (s i) t)) →
      k.Gains s r

end Vocalist

def Fleet.Shops (f : Fleet R p) (m : Micro) : Prop :=
  ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C},
  f.has D → D.Merchant m

variable [VelocityKit.{0}] [ResidueKit.{0}]

def DeskReady (m : Micro) : Prop :=
  ∀ {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {q : Vocalist R p C},
  q.Valid → q.Cashier m ∧ q.vox.Merchant m

class DeskAPI [GenericKit.{0}] [VelocityKit.{0}] [ResidueKit.{0}] : Prop where
  ready : ∀ᶠ m in comap Micro.M atTop, DeskReady m

theorem DeskReady.shops {f : Fleet R p} {m} (h : DeskReady m) (hf : f.Rigorous) :
    f.Shops m := by
  intro _ _ _ _ _ _ _ _ _ hd
  obtain ⟨_,hq,rfl⟩ := hf.member hd
  exact (h hq.toValid).2

theorem Fleet.Rigorous.shops [DeskAPI] {f : Fleet R p} (hf : f.Rigorous) :
    ∀ᶠ m in comap Micro.M atTop, f.Shops m :=
  DeskAPI.ready.mono (fun _ hd => hd.shops hf)

end OAI.NumberTheory.Langlands.LatticeModifications
