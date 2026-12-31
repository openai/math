module

public import OAI.NumberTheory.Langlands.Porthole.Core
public import OAI.NumberTheory.Langlands.TensorPP.Controller
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.RawPP.Hom.PPFactor
import OAI.NumberTheory.Langlands.TensorPP.PPDesc

/-!
# Relocating portholes

Transport of porthole structure along a bijection of pp systems.
Along such an identification, storage control transports as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Porthole

open scoped Ac
universe u

variable {K C D : Ac.{u}} [Tensor K]
  [Abel C] [Measured C] [Abel D] [Measured D]
  {F : AF K C} {G : AF K D}

namespace Emb

variable {p : Porthole F} {q : Porthole G}
  (e : p.Emb q) {X Y : K}

theorem sb_injective : Function.Injective (e.sb (X := X)) :=
  fun _ _ h => le_antisymm (e.sb_le_sb.mp h.le) (e.sb_le_sb.mp h.ge)

theorem map_injective : Function.Injective (e.map (X := X) (Y := Y)) := by
  intro f g h
  apply F.graphSb_inj.mp
  exact e.sb_injective (by rw [graph, graph, h])

theorem map_wl (Z : K) (f : Mor (F X) (F Y)) :
    e.map (p.active.wl Z f) = q.active.wl Z (e.map f) := by
  rw [Active.wl, Active.wl, map_seq, map_seq, map_wr, map_map, map_map]

def mapIso (f : IsoA (F X) (F Y)) : IsoA (G X) (G Y) where
  hom := e.map f.hom
  inv := e.map f.inv
  hom_inv := by rw [← map_seq, f.hom_inv]; exact e.hom.mapWire_aid _
  inv_hom := by rw [← map_seq, f.inv_hom]; exact e.hom.mapWire_aid _

variable (h : e.Surjective)

abbrev symm (h : e.Surjective) : q.Emb p := e.inv h

@[simp] theorem sb_symm (b : Sb (G X)) :
    e.sb ((e.symm h).sb b) = b := e.app_inv h (q.tag b)

@[simp] theorem symm_sb (a : Sb (F X)) :
    (e.symm h).sb (e.sb a) = a := e.inv_app h (p.tag a)

@[simp] theorem map_symm (f : Mor (G X) (G Y)) :
    e.map ((e.symm h).map f) = f := by
  apply G.graphSb_inj.mp
  rw [← graph, ← graph, sb_symm]

@[simp] theorem symm_map (f : Mor (F X) (F Y)) :
    (e.symm h).map (e.map f) = f :=
  e.map_injective (e.map_symm h _)

variable {S : Store}

variable {c : p.ten.Controller S} {d : q.ten.Controller S}

theorem map_move_of_sb (m : S.Move)
    (he : ∀ {X} (a : Sb (F X)), e.sb ((c.run m).wireSb a) = (d.run m).wireSb (e.sb a))
    (f : Mor (F X) (F Y)) :
    e.map (c.stored.move m f) = d.stored.move m (e.map f) := by
  apply G.graphSb_inj.mp
  rw [← graph, ← c.move_graph, he, graph, d.move_graph]

theorem supports_sb_iff
    (he : ∀ m {X} (a : Sb (F X)), e.sb ((c.run m).wireSb a) = (d.run m).wireSb (e.sb a))
    (r : S.Region) (a : Sb (F X)) :
    d.Supports r (e.sb a) ↔ c.Supports r a := by
  constructor
  · intro h m n hmn
    apply e.sb_injective
    change e.sb ((c.run m).wireSb a) = e.sb ((c.run n).wireSb a)
    rw [he, he]
    exact h hmn
  · intro h m n hmn
    change (d.run m).wireSb (e.sb a) = (d.run n).wireSb (e.sb a)
    rw [← he, ← he]
    exact congrArg e.sb (h hmn)

/-- Transport the controller through an identification of portholes. -/
theorem exists_controller (h : e.Surjective) (d : q.ten.Controller S) :
    ∃ c : p.ten.Controller S, ∀ m {X} (a : Sb (F X)),
      e.sb ((c.run m).wireSb a) = (d.run m).wireSb (e.sb a) := by
  let run (m : S.Move) : F.pp.Hom F.pp :=
    (e.symm h).hom.comp ((d.run m).comp e.hom)
  have run_eq m {X} (a : Sb (F X)) :
      e.sb ((run m).wireSb a) = (d.run m).wireSb (e.sb a) :=
    e.sb_symm h _
  have run_map m {X Y} (f : Mor (F X) (F Y)) :
      e.map ((run m).mapWire f) = (d.run m).mapWire (e.map f) := by
    apply G.graphSb_inj.mp
    rw [← e.graph, ← (run m).wireSb_graph, run_eq, graph, (d.run m).wireSb_graph]
  refine ⟨⟨run, ?_, ?_, ?_, ?_, ?_, ?_⟩, run_eq⟩
  · intro X a
    apply e.sb_injective
    rw [run_eq, d.one]
  · intro m n X a
    apply e.sb_injective
    rw [run_eq, run_eq, run_eq, d.mul]
  · intro m Y X a
    change (run m).wireSb (p.cyl Y a) = p.cyl Y ((run m).wireSb a)
    apply e.sb_injective
    rw [run_eq, cyl, cyl, run_eq]
    exact d.run_cylSb _ _ _
  · intro X a
    obtain ⟨r,hr,ha⟩ := d.tiny (e.sb a)
    refine ⟨r, hr, fun ht => e.sb_injective ?_⟩
    rw [run_eq, run_eq, ha ht]
  · intro m n hd X Y Y' a g
    apply e.sb_le_sb.mp
    change e.sb ((p.active.wl X ((run n).mapWire g)).push
      (p.cyl Y ((run m).wireSb a))) ≤ e.sb (p.cyl Y' ((run m).wireSb a))
    rw [push, map_wl, cyl, cyl, run_eq, run_map]
    exact d.disjoint hd _ _
  · intro r ht m hm
    obtain ⟨u,hj,ha⟩ := d.inner ht hm
    refine ⟨(e.symm h).mapIso u, ?_, ?_⟩
    · intro j k h'
      apply e.map_injective
      rw [run_map, run_map]
      change (d.run j).mapWire (e.map ((e.symm h).map u.hom)) =
        (d.run k).mapWire (e.map ((e.symm h).map u.hom))
      rw [map_symm, hj h']
    · intro X a
      apply e.sb_injective
      change e.sb ((p.active.wl X ((e.symm h).map u.hom)).push (p.cyl (tUnit K) a)) =
        e.sb (p.cyl (tUnit K) ((run m).wireSb a))
      rw [push, map_wl, map_symm, cyl, cyl, run_eq]
      exact ha _

end Emb

/-- Relocate given a scaled identification of predicates. -/
theorem relocate (q : Porthole G) (e : F.pp.Hom G.pp)
    (hi : e.Injective) (hs : e.Surjective) {r : ℝ} (hr : 0 < r)
    (h : ∀ {X} (a : Sb (F X)),
      (len D).sb (e.wireSb a) / q.W = (len C).sb a / r) :
    ∃ p : Porthole F, p.W = r ∧ ∃ g : p.Emb q, g.hom = e := by
  obtain ⟨t,ht⟩ := q.ten.exists_desc (e.inv hi hs)
    (fun _ x => ⟨e x, e.inv_app hi hs x⟩)
    (fun _ _ _ _ hxy => by
      have := congrArg e.app hxy
      rw [e.app_inv, e.app_inv] at this
      rw [this])
  have hc : t.Compat q.ten e := by
    intro Y X a
    have := ht Y (e a)
    rw [e.inv_app] at this
    rw [← this, e.app_inv]
  have top (X : K) : len D (G X) / q.W = len C (F X) / r := by
    have := h (⊤ : Sb (F X))
    rw [show e.wireSb ⊤ = (⊤ : Sb (G X)) from e.app_top,
      Length.sb_top, Length.sb_top] at this
    exact this
  have hu := top (tUnit K)
  rw [q.unit, div_self q.pos.ne', eq_comm, div_eq_one_iff_eq hr.ne'] at hu
  let p : Porthole F := ⟨t,r,hr,hu,by
    intro X a Y
    apply (div_left_inj' hr.ne').mp
    have e' : e.wireSb (t.cylSb Y a) = q.cyl Y (e.wireSb a) := hc Y a
    rw [← h, e']
    unfold cyl
    rw [q.sz, mul_div_right_comm, h, top, ← mul_div_right_comm]⟩
  let g : p.Emb q := ⟨e, hc, fun a => h a⟩
  exact ⟨p,rfl,g,rfl⟩

end OAI.NumberTheory.Langlands.Porthole
