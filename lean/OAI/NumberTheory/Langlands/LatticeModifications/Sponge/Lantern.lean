module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Awash
public import OAI.NumberTheory.Langlands.LatticeModifications.Lease.Ride
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.PairWide
import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Current

/-!
Holding on to the assay as a passenger.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Emission Stereo Lease

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {Z : Type}

abbrev lantern (K : Ac.{0}) [Tensor K] (t : Twin) (x y : Qty) (z : Z) (q cost : ℝ) :
    Passenger K Z :=
  fun _ U m r => PG (m.station U t.face) r z {t.x} {t.y} x y q cost

variable {t : Twin} {σ : Strait t} {x y : Qty}

section

variable {I : Type} {L : Theme I} {e : Years K L} {U : UFrame I}
variable {p : e.Buttons} {d : ℕ → ℕ} {m : L.Records} {r : Recipe U (e.lamp m) Z}

lemma awash (sound : σ.Sound) (hx : σ.left.Wide x) (hy : σ.right.Wide y)
    (ready : Ready U p d t m) (switch : Switching (m.station U t.face) t r σ.Wide) :
    Awash U p d t m r {t.x} {t.y} x y := by
  refine ⟨ready,.inl ⟨rfl,rfl⟩,?_,?_,σ.Wide,switch,pair_wide sound hx hy⟩
  · rw [sound.good.fx]
    exact hx.1
  rw [sound.good.fy]
  exact hy.1

lemma room_awash [GeneralizedBooleanAlgebra Z] (room : Room σ p d r)
    (hx : σ.left.Wide x) (hy : σ.right.Wide y) :
    Awash U p d t m r {t.x} {t.y} x y :=
  awash room.sound hx hy room.ready room.switching

end

theorem holds_lantern [GeneralizedBooleanAlgebra Z] [Loom]
    (hx : σ.left.Wide x) (hy : σ.right.Wide y) (z : Z) (q cost : ℝ) :
    Holds σ (lantern K t x y z q cost) where
  hop a b f := pg_of_calendar (room_awash a hx hy) b.ready f.positional f.cross
    (pair_wide a.sound hx hy)
  stair a b f := pg_rise_iff (room_awash a hx hy) (room_awash b hx hy) f.rise f.cross
    (pair_wide a.sound hx hy)

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
