module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Twinkle
import OAI.NumberTheory.Langlands.TerminusInk
import OAI.NumberTheory.Langlands.LatticeModifications.Solstice

/-!
# Signal range

Assume local signals on the two sides and the unary XP comparison
condition (twinkling for a calendar; alignment for an inventory rise).
Then we get monochrome through any spot the unary comparison can use,
on poses through the live apertures on both sides.

Together with relay these yield peeled comparison.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus

open PIT Supply Emission Tide
open scoped Ac

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I J Z : Type}
variable {σ : Theme I} {τ : Theme J}
variable {U : UFrame I} {V : UFrame J}

open XP

variable {x : Years K σ} {y : Years K τ} {m : σ.Records}
variable {S T : Finset ℕ} {F : Face}
variable {t : Narrow x} {k k' : ℚ} (sx : Signal t U F m S k)
variable {pose : Qty → ℚ → Prop}
variable (fits : ∀ q b, pose q b → opening F S k q b)

include sx fits

theorem Signal.eligible_on : (light t U F m).axis.Eligible S pose :=
  ⟨fun p => sx.eligible.flavor (fits _ _ p),
    fun p p' => sx.eligible.sends (fits _ _ p) (fits _ _ p')⟩

theorem Signal.posts_on :
    Posts S pose (fun i => (x i).regionSeed) (light t U F m) :=
  fun p => sx.posts (fits _ _ p)


theorem Signal.lens {n : τ.Records} {b : U.Branch V} {c : Calendar x b y} {u : Narrow y}
    (sy : Signal u V F n S k')
    (fits' : ∀ q d, pose q d → opening F S k' q d)
    (h : (c.harbor F m n).Plugged)
    (st : c.Stable) (tw : Twinkles c (F.onSlots S) t u m n) :
    Monochrome (Bight.lens h) S pose (light t U F m).axis (light u V F n).axis := by
  apply monochrome_lens h sx.wealth sy.wealth (sx.posts_on fits) (sy.posts_on fits')
  · filter_upwards [st.authority] with i e
    rintro hit _ _ _ _ X Y f sf
    obtain ⟨p,g,_,s,_,z⟩ := e (m i) n hit X Y f 0 sf (Stored.supports_zero ..)
    exact ⟨p,g,s,fun i => ⟨(z i).1,(z i).2.1⟩⟩
  · intro q d _
    filter_upwards [tw] with i tw hit
    exact (tw hit).coupon _ _

theorem Signal.rise {H : Face} {n : σ.Records}
    (sy : Signal t U H n S k')
    (fits' : ∀ q d, pose q d → opening H S k' q d)
    (sp : Split (x.harbor U F m) S T)
    (c : Collars x U m n)
    (al : ∀ᶠ i in U.f, (t i).Aligns (F.onSlots S) (m i) (n i)) :
    Monochrome (Bight.rise x U F m H n) S pose (light t U F m).axis (light t U H n).axis := by
  obtain ⟨_,sa⟩ := sx.salad
  obtain ⟨_,sb⟩ := sy.salad
  refine monochrome_rise c sx.wealth sp sa sb
    (fun q d p => sy.tight q d (fits' q d p)) ?_
  intro q d p
  apply Plate.alike_of_agree (sx.ord q d (fits q d p)) c
  exact al.mono fun i a => a.heq d false

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus
