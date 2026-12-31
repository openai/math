module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Hotel
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Oven

/-!
# Oven heat licences

A stronger Hotel with stronger Toast for d+1 endstations.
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

structure Bisque (P : Plate l E s) (U : UFrame I) (e : I → ℝ) (m : I → s.Record)
    (B : Tray) (g : Face) (d : ℕ) (r : I → RateCard) (D : Dial) (v : Volume) :
    Prop extends Toast P U e m B g d r D v where
  oven : Strings.Oven U (B.shelf g) D r
    (fun i => (P.win.locker (e i)).gear) (fun i => (P.actor.chart (m i)).book) v

def Lounge (P : Plate l E s) (q : Fuel) (f g : Face) (L : Set (Terrain l y))
    (D : Dial) (V : Album) : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y} {t e m B tray},
    Guest P U f T t e m B tray → t ∈ L →
      ∃ θ, Bisque P U e m B g q.d (fun i => q.rates (T i).sched (tray i)) D (V.vol θ)

structure Kitchen (P : Plate l E s) (q : Fuel) : Prop where
  pos : 0 < q.d
  costumer : E.On
  ready : P.actor.Ready
  general : P.win.General
  cache {y : ℕ → S.QuakeShape} {f g : Face} {t : Terrain l y} :
    Terrain.Fits f t → g ⊆ f →
    ∃ L D V, Terrain.NearFit f t L ∧ Lounge P q f g L D V ∧ Ripe V g ∧ D.size = q.d+1

lemma Lounge.hosts {f g : Face} {L : Set (Terrain l y)} {D V}
    (h : Lounge P q f g L D V) : Hosts P q f g L D V :=
  fun g ht => (h g ht).imp fun _ b => b.toToast

lemma Kitchen.hotel (h : Kitchen P q) : Hotel P q where
  pos := h.pos
  costumer := h.costumer
  ready := h.ready
  general := h.general
  cache fit _ sub := by
    obtain ⟨L,D,V,n,a,r,_⟩ := h.cache fit sub
    exact ⟨L,D,V,n,a.hosts,r⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
