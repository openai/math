module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Root
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Shadow

/-!
# Earlier-cue shadow criteria
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

namespace Cue.Zoom

variable {u v : Cue l} {n : ℕ+} {q : l.Quake} {h : q.SoundWave}

lemma opal (z : u.Zoom v n) (a : u.Fits q) (b : v.Fits q) :
    Opal.Zoom (u.A q h) (v.A q h) n where
  depth := by
    change -Real.log ‖u.sunset.t‖ = ↑n.val * -Real.log ‖v.sunset.t‖
    rw [z.root.t, norm_pow, Real.log_pow, mul_neg]
  floor := z.root.floor
  fit j := by
    let i := ((q.rise h).panel (q.rise h).base j).2
    have f : (v.pin i).Fits v.sunset (q.tag i) := b () i
    have le : ((u.pin i).root n).N ≤ (v.pin i).N := z.le i
    exact (f.rel le).mp (((u.pin i).fits_root z.root _).mpr (a () i))
  precision j := mul_power_dvd _ (z.le (((q.rise h).panel (q.rise h).base j).2))

lemma earlier (z : u.Zoom v n) (x : q.Pair) :
    u.call q h x = Opal.earlier (u.A q h) n (v.call q h x) := by
  let w := u.call q h x
  exact congrArg (fun t => { w with t }) z.root.t

end Cue.Zoom

end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
