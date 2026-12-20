/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Bill
public import OAI.NumberTheory.RankCircuits.SQ.AutBudget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable (z : Station) {s : Slot} {g : Scale}

/-- Vertical operation suitable for specialisation. -/
structure ReadyVer (g : Scale) (A : z.mat) : Prop where
  ok : z.OK A
  bound : g.Mod (z.ht A)

variable {z} {A : z.mat}

theorem ReadyVer.mod (h : z.ReadyVer g A) : g.Mod (z.price A) := by
  trop only [z.price_le h.ok,h.bound]

theorem ReadyVer.up (h : z.ReadyVer g A) {t : Scale} (le : g ≤ t) :
    z.ReadyVer t A := ⟨h.ok,by trop only [h.bound,le]⟩


variable (z) in
theorem clear_ver (h : g.Mod (z.price A)) (le : g ≤ z.u) :
    ∃ D N, z.ReadyVer g D ∧ z.ReadyVer g N ∧
      (z.ht D ≤ₐ[z.u.v] z.price A ∧ z.ht N ≤ₐ[z.u.v] z.price A) ∧
      ∀ {s}, z.Live s → ∃ w : (z.X s).Aut,
        w.hom = z.ver s D ∧ w.hom.comp (z.ver s A) = z.ver s N := by
  obtain ⟨b,ne,hb,ok,p,q⟩ := z.clear A
  have r := (z.ht_scalar b).trans p
  refine ⟨_, _, ⟨z.ok_scalar hb, by trop⟩, ⟨ok, by trop⟩, by trop, ?_⟩
  have cheap : z.Cheap (z.scalar b) := by trop [z.price_scalar hb]
  intro s live
  exact ⟨⟨_, z.ver_scalar_bijective live cheap ne⟩, rfl,(z.ver_smul live cheap (by trop)).symm⟩

theorem budget_ver_general {r : Roof z.G} {W : Curve z.C z.H r}
    [W.Graded] {hot} {a : W.Bundle (z.X s) hot} (hs : s.Mod z.u)
    (budget : ∀ M, z.ReadyVer z.u M → a.Budget z.u a (z.ver s M) (z.ht M * s.nu))
    (h : z.u.Mod (z.price A)) :
    a.Budget z.u a (z.ver s A) (2 * z.price A * s.nu) := by
  obtain ⟨D,N,d,n,b,f⟩ := z.clear_ver h le_rfl
  obtain ⟨w,e,l⟩ := f (s := s) (by trop)
  have den := budget D d
  rw [← e] at den
  have p := den.inv_aut.comp (budget N n)
  have eq : (w⁻¹).hom.comp (z.ver s N) = z.ver s A := by rw [← l]; ext; simp
  rw [eq] at p
  exact p.relax (by xtrop only [b,hs])

variable (z) {x : ℝˢ} {M : Swatch} (hs : s.Mod z.u) (hx : z.u.Mod x) (hm : z.Worn M)
include hs hx hm

theorem slot_ver_ht (h : z.ReadyVer z.u A) :
    (z.slot s x M).Budget z.u (z.slot s x M) (z.ver s A) (z.ht A * s.nu) := by
  have y : z.u.Mod (x + z.ht A) := hx.add h.bound
  have p := (z.slot_price_width (s := s) (by trop) y hx hm).comp
    (z.slot_ver hs hx y hm hm h.ok (by trop) fun p _ => h.ok.flies ..)
  rwa [Hom.id_comp,zero_add, add_sub_cancel_left,
    max_eq_right (z.ht_nonneg A)] at p

theorem slot_ver_price (h : z.u.Mod (z.price A)) :
    (z.slot s x M).Budget z.u (z.slot s x M) (z.ver s A) (2 * z.price A * s.nu) :=
  budget_ver_general hs (fun _ => z.slot_ver_ht hs hx hm) h

end OAI.NumberTheory.RankCircuits.Square.Station

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Square.CastFees
set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)
variable {s : Slot} {x : ℝˢ} {M : Swatch} {A : z.mat}
    (hs : s.Mod z.u) (hx : z.u.Mod x) (hm : k.Ready M)
include hs hx hm

theorem slot_ver_ht (h : z.ReadyVer z.u A) :
    (k.slot s x M).Budget z.u (k.slot s x M) (z.ver s A) (z.ht A * s.nu) :=
  k.copy_bill
    (k.compatible_ver (by trop) _ _ hm hm (by trop only [h.mod]) (fun _ _ => h.ok.flies ..))
    (z.slot_ver_ht hs hx hm.worn h)
    (by trop only [hs,h.bound])

theorem slot_ver_price (h : z.u.Mod (z.price A)) :
    (k.slot s x M).Budget z.u (k.slot s x M) (z.ver s A) (2 * z.price A * s.nu) :=
  Station.budget_ver_general hs (fun _ => k.slot_ver_ht hs hx hm) h

end OAI.NumberTheory.RankCircuits.SQ.Setup
