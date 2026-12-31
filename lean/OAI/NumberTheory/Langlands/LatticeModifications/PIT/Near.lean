module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Station.Temper
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Combining widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

variable {s : Station I} {x w : Qty} {y z : I → Qty}

namespace Near

theorem tack (h : Near s y x) (b : Approaches s.U s.F z w) :
    Near s (y+z) (x+w) where
  supports := h.supports.add b.supports
  current := by
    filter_upwards [h.current,b.current] with i u v
    exact u.add v
  le := by
    filter_upwards [h.le,b.le] with i u v
    exact fun c => add_le_add (u c) (v c)
  upper c e he := by
    have a := tendsto_pi_nhds.mp b.tendsto c
    have p := a.eventually (ge_mem_nhds (lt_add_of_pos_right _ (half_pos he)))
    filter_upwards [h.upper c _ (half_pos he),p] with i u v
    change z i c ≤ w c + e/2 at v
    change y i c + z i c ≤ x c + w c + s.pad + e
    linarith

theorem alter (h : Near s y x) (e : y =ᶠ[s.U.f] z) : Near s z x where
  supports := h.supports
  current := by
    filter_upwards [h.current,e] with i u v
    rwa [← v]
  le := by
    filter_upwards [h.le,e] with i u v
    rwa [← v]
  upper c t p := by
    filter_upwards [h.upper c t p,e] with i u v
    rwa [← v]

theorem joined {A Y : I → Tokens} (h : Near s (fun i => (A i).width) x)
    (b : HasWidth s.U s.F Y w) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (Y i)) :
    Near s (fun i => Tokens.width (A i ∪ Y i)) (x+w) :=
  (h.tack b).alter (d.mono fun _ e => (Tokens.width_union e).symm)

theorem temper_joined {A Y : I → Tokens} (h : Near s (fun i => (A i).width) x)
    (b : HasWidth s.U s.F Y w) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (Y i)) :
    s.temper (fun i => Tokens.width (A i ∪ Y i)) =
      s.temper (fun i => (A i).width) + s.here w :=
  (((Station.attained_near h).add (Station.attained_of_approaches b)).congr
    (d.mono fun _ e => (Tokens.width_union e).symm)).temper_eq

end Near

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
