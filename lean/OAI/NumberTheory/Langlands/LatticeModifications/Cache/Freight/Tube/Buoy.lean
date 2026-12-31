module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Pad
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Static
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.HoistTrim

/-! Fees at tubes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable (a : Tube l H M)

/-- Physical location and bounded fees -/
structure Buoy where
  A : Finset ℕ
  B : Finset ℕ
  harbor : Harbor a.U M A B
  bright : Bright a.lamps

variable {a} {p q : Batch M.N} {v w : Grain M.N}

namespace Buoy
variable (b : a.Buoy)

abbrev Still (p : Batch M.N) := Port a.U b.A p

abbrev Rolls (v : Grain M.N) := ∀ᶠ t in l, Port a.U b.B (a.fare v t)

theorem ok (h : b.Rolls v) : a.Ok (a.fare v) :=
  h.mono fun _ k => k.trim.ok b.bright

theorem pad (d : Bool) (p₀ : b.Still p) (v₀ : b.Rolls v) : a.Pad d p v where
  fare := v₀.mono fun _ k => (k.trim.load p₀.trim).ok b.bright
  surface := v₀.mono fun _ k => (b.harbor.joint_trim p₀ k d).ok b.bright
  feed := a.send_iso _ (v₀.mono fun _ k => b.harbor.cubeMeal p₀ a.lamps d k)

theorem across_iso (d : Bool) (p₀ : b.Still p) (q₀ : b.Still q) (v₀ : b.Rolls v)
    {f : Tape M p q} (h : (mealMap a.U a.lamps f).IsIso) :
    IsIso (a.across d f v) :=
  a.send_iso _ (v₀.mono fun _ k => b.harbor.static_iso p₀ k b.bright d q₀ h)

theorem along_iso (d : Bool) (p₀ : b.Still p) (v₀ : b.Rolls v) (w₀ : b.Rolls w)
    {g : Shoot M v w} (h : ∀ᶠ t in l, (mealMap a.U a.lamps (a.tap g t)).IsIso) :
    IsIso (a.along d p g) := by
  apply a.send_iso
  filter_upwards [v₀, w₀, h] with t k m n
  exact b.harbor.dyn_iso p₀ k b.bright d m n

theorem wr {x : Wire M} (v₀ : b.Rolls v) (h : Funded a.U x) : b.Rolls (v.wr x) :=
  v₀.mono fun _ k => ⟨k.stays, k.trim.wr h⟩

theorem load (p₀ : b.Still p) (v₀ : b.Rolls v) : b.Rolls (load p v) := b.wr v₀ p₀.trim

