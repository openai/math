module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Span
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Fire
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Ignites

/-!
# Running the kiln

From beaming through the yearly plates, get:

* Coalfire on literal ray packets, for the pair-gate argument.
* Tester retained throughout the tube, for the vertical gate argument.

Movement only in the second part.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Iris Sponge Sweep Cuisine Supply Filter Bench
open scoped Ac Topology

variable {I C : Type} {M : Machine I} {s : Station I} {l q : Lamps M}
  {m : I → Marker} {x y : Qty} {a b : ℝ} {X Y : Batch M.N}

variable [Serre.Available.{0}] {S T : Finset ℕ} {L R : Qty → ℝ} (D : Kiln s S T q L R)

variable {h : Hearth s.U q} (w : h.setting.Watts)
  [GeneralizedBooleanAlgebra C] {k : BeamTest l C} {o : C → ℝ → Plate q}
  {r : Recipe s.U q C} {wide : Qty → Prop} {Ω : C}

variable [ShadeTools] {H : Qty} {gross : ℚ → ℝ} {mass δ : ℝ}
    (e : Evaporates s o r wide Ω)
    (beam : Beaming s S T H y k Ω gross mass δ)
    (cost : ∀ z : ℚ, 0 < z → gross z = L (z • H))

include D e beam cost

include w in
theorem Kiln.burn
    (red : Red s.U k o (.id _))
    {z : ℚ} (hz : 0 < z) (hw : wide (z • H + y))
    {t : ℝ} (price : t * R y = mass) :
    Coalfire s r Ω S T (z • H) y t δ := by
  intro a b X Y m hb mark x c
  obtain ⟨_,_,l,d,e⟩ := fire_ray D w e mark beam cost c hb
  refine (e red z hz hw x).ignites (fun i => (D.left.furnished i).toGood) l (d.trans ?_)
  have ⟨_,y⟩ := c.swell
  erw [D.pays'.price y,mul_left_comm t,price]

theorem Kiln.tan (mark : Final s m) {slits} {target : Qty → Prop} {fee ε}
    (red : ∀ t ∈ slits, Red s.U k o t)
    (reach : ∀ x, target x → (s.F.onSlots S).White x →
      wide (x+y) ∧ Rim (s.F.onSlots S) H y wide L δ ε x
        ∧ Shuttle s r S (Slots.markers m S) x y Y)
    (bal : ∀ i, (q i).Balanced)
    (good : r.Good s wide fee)
    (c : Coal M (s.onSlots T) (Slots.markers m T) y b Y)
    (hb : 0 < b) :
    Tan w S r Ω slits target y (Slots.markers m S) Y (b * mass) ε := by
  have ok := (mark.valid.mono fun _ p => p.1).and mark.gate
  obtain ⟨_,_,l,d,em⟩ := fire_ray D w e ok beam cost c hb
  refine ⟨_,_,l,d,?_⟩
  intro t ht x hx a X _ u
  obtain ⟨wx,⟨z,hz,gap,wx',pay⟩,drifts⟩ := reach x hx u.white
  obtain ⟨v,hv⟩ := c.swell
  refine warm_span (v := v) good D.left bal (mark.onSlots S) u.white gap wx wx'
    ?_ drifts (swell_nonneg u)
    (fun x y => Red.compare D (red t ht) x y pay)
    (fun _ _ j i => em (red t ht) z hz wx' (j.coal i)) u
  intro x X a swell
  exact ⟨D.pays.fits swell,D.fits (D.join ok swell hv),_,_,D.join ok swell hv⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
