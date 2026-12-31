module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Tunnel

/-!
Supplying a fund from the slab.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply PIT Cuisine Flight
open scoped Ac

namespace Hold
variable {I : Type} {M : Machine I} {b : Farm M} {g : Grain M.N}

lemma white {Z : Face} {w : Qty} {t : ℚ} (a : Z.White w) (p : 0 < t) : Z.White (t•w) where
  supports := by
    intro i h
    change t * w i = 0
    rw [a.supports _ h, mul_zero]
  nonneg i := mul_nonneg p.le (a.nonneg i)
  positive i h := by
    obtain ⟨j, k⟩ := a.positive i h
    exact ⟨j, mul_pos p k⟩

namespace Notch
variable (s : Notch b)
include s

lemma swell {w} (white : b.F.White w) (seed : b.Seed g w) :
    Swell M b.st w (b.whole g) (g.year + b.frozen.year) b.mark b.h where
  marked := by
    have a := s.whole seed white.supports ()
    change Marked b.st b.mark ⟨_, g.width + b.frozen.width, _, _⟩ at a
    rwa [seed.width, sub_add_cancel] at a
  white := white
  mass := s.hasMass seed

lemma tiny (d : b.F.White (b.x - b.c)) {r} (a : b.Slow g r) :
    ∃ m, Swell M b.st (b.x - b.c) g.box g.year m r := by
  obtain ⟨m, h, k⟩ := slow s.toFair a ()
  refine ⟨m, ?_, d, k⟩
  rw [← a.width]
  exact h

variable [Serre.Available.{0}] {r : Slab b.U b.p}

def fund (good : r.GoodAt b.st b.x) (wide : r.wide (b.x - b.c))
    (w : b.F.White b.x) (d : b.F.White (b.x - b.c)) (a : b.Seed g b.x) :
    b.Fund (r.pay (b.x - b.c)) g where
  cut := r.k b.x (b.whole g)
  endos f := good.sends good.here (s.swell w a) (s.swell w a) le_rfl (.of_forall fun _ => le_rfl) f
  lower v l k := by
    obtain ⟨m, z⟩ := s.tiny d k
    have le : b.x - b.c ≤ b.x := sub_le_self _ s.weather.2.1
    let whole := s.swell w a
    exact ⟨r.k (b.x - b.c) v.box, (mul_comm _ _).le.trans (good.charge wide z), good.sends wide z whole le
      ((k.year.and whole.marked.approaches.le).mono fun _ h => h.1.le.trans (le.trans h.2))⟩

end Notch
end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
