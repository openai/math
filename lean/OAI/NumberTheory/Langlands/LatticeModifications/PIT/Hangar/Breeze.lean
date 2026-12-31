module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Reel.Turbine.Zip
public import OAI.NumberTheory.Langlands.LatticeModifications.Charter

/-!
# Kiosk readers as pilots supporting overdrive
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar
open Coat Punch
open scoped Ac

variable {I D ι : Type} {M : Machine I}
variable [AddCommGroup D] [Serre.Available.{0}]
variable (o : Office M D) (e : Edict M D ι)
variable {J : I → Heart} {n : Air e.st.U J} {P : Paper M.R}
variable (d : P.Storage)

abbrev Desk := o.kiosk e.st d

abbrev Reading (n : Air e.st.U J) (P : Paper M.R) :=
  Reel (fun i => (o.lamp i).eye) (ridge e.st.U o.ink) P n

structure Permit (P : Paper M.R) : Prop extends o.Laws e where
  tight {x} : Val e x → o.Tight e.st x
  paper {a b : Batch M.N} {f : MX M a b} : Clear e f → P.guard.OK e.st.U f

def Breeze (v : Reading o e n P) :=
  ∀ {E r} (p : Slipstream e.st o.toViewer E r), 0 < r → Nonempty (v.Turbine p.power E r)

namespace Permit
variable {o e} (s : Permit o e P)
include s

theorem sense {x y f} (a : Ticketed o e x y f) :
    (Desk o e d).License x y f :=
  ((s.tight a.source).pass (s.tight a.target) d _ false a.pass (s.paper a.clear)).1

theorem pilot (v : Reading o e n P) :
    Pilot o e ((Desk o e d).turns v) where
  laws := s.toLaws
  id {x} _ :=
    ((Desk o e d).sends_id x |>.turns v).trans (v.map_id _)
  same a _ h := ((s.sense d a).sends.same h |>.turns v).symm
  seq a b :=
    (((s.sense d a).sends.seq (s.sense d b).sends).turns v).trans
      (v.map_seq (s.sense d a).visible (s.sense d b).visible)

theorem boost [Knot.Tools] [Rollout.Tools] {v : Reading o e n P} (br : Breeze o e v)
    (g : Grove M) (u : Stamp M) :
    Boost o ⟨e,(Desk o e d).turns v,g,u⟩ := by
  intro T _ G X a E r hr h a₀ a₁
  let p : Slipstream e.st o.toViewer E r := ⟨s.full,hr.le,h⟩
  obtain ⟨t⟩ := br p hr
  let k := Desk o e d
  let b := a.overdrive E
  choose l step using fun (x : X.Dot) (hx : x.Live) =>
    t.link (x := k.sleeve (x.plate a)) (y := k.sleeve (x.plate b))
      (p.pulse (x.crank a E)) (p.coupled d x a hr
        (s.tight (a₀.good hx)) (s.tight (a₁.good hx)))
  have sq {x y : X.Dot} (e : X.Edge x y) (hx : x.Live) (hy : y.Live) :
      t.away.af.map (v.map (k.strip (x.plate a)) (k.strip (y.plate a)) (k.map (x.plate a) (y.plate a) (e.map a))) ≫ₐ
          (l y hy).pass.hom =
      (l x hx).pass.hom ≫ₐ v.map (k.strip (x.plate b)) (k.strip (y.plate b)) (k.map (x.plate b) (y.plate b) (e.map b)) := by
    refine (l x hx).pass_sq (l y hy)
      (s.sense d (a₀.auth e hx hy)).sends
      (s.sense d (a₁.auth e hx hy)).sends ?_
    rw [step y,step x]
    exact p.beats _ _ (Dot.crank_sq a E e)
  exact ⟨t.away.aisle,t.away.scales,⟨{
    live := fun {j w} h => (Dot.live_iff (X := X) ⟨j,w⟩ a).mpr (Wire.l h)
    iso := fun _ _ h =>
      let i := (l _ (Wire.l h)).pass
      ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩
    test := fun x _ _ f h g => sq (.nav x f) (Wire.l h) (Wire.l g)
    edge := fun e t h g => sq (.stroke e t) (Wire.l h) (Wire.l g) }⟩⟩

end Permit
end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Hangar
