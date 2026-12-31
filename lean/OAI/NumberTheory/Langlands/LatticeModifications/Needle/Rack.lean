module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Order
public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Jacket.Wear

/-!
# Distributing pins over a carrier book
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {ρ : K → ℝ} {t : Request m}

def rack (m : Mill K Badge) (b : Book K Badges) (x : ∀ j, Pitch b (m.b.v j)) : Platen m :=
  ⟨⟨b,fun H j => (x j H).emit⟩,⟨fun H j => (x j H).mask⟩⟩

variable {b : Book K Badges}

structure Chosen (ρ : K → ℝ) (t : Request m) (j : Badges) (x : Pitch b (m.b.v j)) : Prop where
  active : j ∈ t.stock.powerset → Pitch.Good t.stock.powerset j x
  fresh : j ∈ t.stock.powerset → j ∉ t.old → Pin.Reaches ρ (t.send j) (x {j}).pin
  turn {H} : H ⊆ t.old → j ∈ H → ArrowEq (x H).emit (m.r.turn H j)
  mask {H} : H ⊆ t.stock.powerset → j ∈ H → j ∈ t.old → (x H).mask = aid _

lemma stock (mv : m.Valid t.stock)
    {x : ∀ j, Pitch b (m.b.v j)} (c : ∀ j, Chosen ρ t j (x j))
    (s : b.Strong t.stock.powerset)
    (ag : Book.Agrees t.old b m.r.book)
    (l : ∀ H, H ⊆ t.stock.powerset → ρ (b.v H) = 1) :
    Award ρ t (rack m b x) where
  valid := by
    refine ⟨mv.book,s,?_⟩
    intro A D C j h k a
    exact Eq.trans (((c j).active (k (h.left a))).joins h k a).1 (Mor.seq_assoc ..)
  light := l
  good := by
    refine ⟨fun k a => ((c _).active (k a)).sharp k a,?_⟩
    intro A D C j h k a
    exact Throw.pin_moves.mpr (((c j).active (k (h.left a))).joins h k a)
  new := fun k => (c _).fresh k
  keeps := ⟨ag,fun k j => (c j).turn k⟩
  noTest := fun k => (c _).mask k

abbrev Platen.carrier (r : Platen m) := r.rotors.book

def Platen.pitch (r : Platen m) (j : Badges) : Pitch r.carrier (m.b.v j) :=
  fun H => ⟨r.rotors.turn H j,r.key.e H j⟩

lemma Award.chosen {r : Platen m} (a : Award ρ t r) (j) : Chosen ρ t j (r.pitch j) where
  active _ := ⟨fun k => a.good.sharp k,fun h k e => Throw.pin_moves.mp (a.good.move h k e)⟩
  fresh := a.new
  turn k := a.keeps.turn k j
  mask := a.noTest

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
