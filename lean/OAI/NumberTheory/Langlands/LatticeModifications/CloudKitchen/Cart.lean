module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Kitchen
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Exchange.Tilt

/-!
# Oven carriage on excursions

Strong heat licences survive exchange. We reuse the paid return's
fields insensitive to which rate Premium was chosen; redo the Exchange
formation as in `../Lander/Harbor` to choose that which licenses the oven.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Supply Vacuum Filter Costume Kiln Lander
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Plate l E s} {q : Fuel}
  {I : Type} {U : UFrame I}

open Emission

variable {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {f h g : Face} {r : I → Schedule S.clock}
  {c : Cruise P x v m y} {t : Terrain l y} {B : ℝ} {R : Tray} {tray : I → Tray}

structure Cart (c : Cruise P x v m y) (U : UFrame I) (R : Tray)
    (g : Face) (d : ℕ) (r : I → RateCard) (D : Dial) (u : Volume) :
    Prop extends Return c U R g d r D u where
  oven : Strings.Oven (c.flat U) (R.shelf g) D (fun w => r w.1)
    (fun i => (P.win.locker (c.width i)).gear)
    (fun i => (P.actor.chart (c.record i)).book) u

theorem Lounge.back [SprintKit] {D : Dial} {V : Album} {L}
    (hosts : Lounge P q f g L D V) (pos : 0 < q.d)
    (z : LaneRace U m h R tray) (k : h ⊆ f)
    (j : c.Excursion q U R.badges f h r B t) (tl : t ∈ L) (b : 0 < B) :
    ∃ θ, Cart c U R g q.d (fares q r tray)
      (temper D (B:=envelope h B) envelope_pos) ((cacheBook V B).vol θ) := by
  obtain ⟨_,ret⟩ := Hosts.back hosts.hosts pos z k j tl b
  have e := j.guest z k
  obtain ⟨θ,w⟩ := hosts e tl
  obtain ⟨a,l,k⟩ := j.rate
  obtain ⟨p,hp⟩ := within b a k
  let actual := fares q c.targetSched (fun w => tray w.1)
  have ex : Exchange (c.flat U) R actual (fun w => fares q r tray w.1)
      (fun i => p i) (envelope h B) := by
    refine ⟨(e.day.sprint pos).1,fun i _ =>
        lt_of_lt_of_le (by positivity) (p i).property.1,?_,?_⟩
    · intro x hx
      have g := z.face (Finset.mem_image_of_mem _ hx)
      rw [hp x.slot (Finset.mem_image_of_mem _ g)]
      apply (l.lim _ g).congr
      intro w
      dsimp only [fares,actual,Fuel.rates]
      rw [mul_div_mul_left _ _ (q.swift_pos _).ne']
      rfl
    · intro Z s
      refine allowances _ (fun i => (p i).property) Z (s.trans ?_)
      intro i hi
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_image_of_mem _ (z.face (Finset.mem_image_of_mem _ hx))
  exact ⟨(θ,p), ⟨ret.prices,⟨ex.heat w.steam,ret.toast.ashes⟩,ret.small⟩, ex.bake w.oven⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
