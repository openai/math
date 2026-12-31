module

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoot.ShootTapeOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Germs.Tracking
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Meal

/-! Tube evaluation calculus -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open _root_.CategoryTheory Cuisine Germs

variable {I : Type} {M : Machine I} {I' : Type} {N : Machine I'}
variable {T : Type} {l : Filter T} {H : Heart} {Z : Type}
variable [Serre.Available.{0}]


namespace Tube
variable (a : Tube l H M)
variable {p q r s : T → Batch M.N}

abbrev Arrow (p q : T → Batch M.N) := ∀ t, Tape M (p t) (q t)

theorem track_send (f : Arrow p q) :
    Track (a.send f) (fun t => a.via.map (mealMap a.U a.lamps (f t))) := rfl

theorem send_id (p : T → Batch M.N) :
    a.send (fun t => .id M (p t)) = 𝟙 _ := by
  rw [(a.track_send _).eq (Track.id _)]
  exact Eventually.of_forall fun t => by rw [mealMap_id, AF.map_aid]; rfl

theorem send_same {f g : Arrow p q} (h : ∀ᶠ t in l, (f t).Same a.U (g t)) :
    a.send f = a.send g :=
  ((a.track_send _).eq (a.track_send _)).mpr <|
    h.mono fun _ e => congrArg _ (mealMap_congr _ e)

abbrev Ok (p : T → Batch M.N) :=
  ∀ᶠ t in l, (plank a.U a.lamps).ok (glow a.lamps (p t))

theorem send_seq (f : Arrow p q) (g : Arrow q r) (h : a.Ok q) :
    a.send (fun t => (f t).seq (g t)) = a.send f ≫ a.send g :=
  ((a.track_send _).eq ((a.track_send f).comp (a.track_send g))).mpr <|
    h.mono fun _ e => by rw [mealMap_seq _ _ e]; exact a.via.map_seq ..

theorem send_iso (f : Arrow p q)
    (h : ∀ᶠ t in l, (mealMap a.U a.lamps (f t)).IsIso) :
    IsIso (a.send f) := (a.track_send _).isIso.mpr (h.mono fun _ e => ⟨a.via.map_isIso e⟩)

theorem send_square {f : Arrow p q} {g : Arrow q s} {u : Arrow p r} {v : Arrow r s}
    (hq : a.Ok q) (hr : a.Ok r)
    (h : ∀ᶠ t in l, ((f t).seq (g t)).Same a.U ((u t).seq (v t))) :
    a.send f ≫ a.send g = a.send u ≫ a.send v := by
  rw [← a.send_seq _ _ hq, ← a.send_seq _ _ hr]
  exact a.send_same h

variable {v w y : Grain M.N}

abbrev tap (f : Shoot M v w) : Arrow (a.fare v) (a.fare w) :=
  fun t => (f.tape.wl a.stamp).wr (a.tick t)

theorem send_tap (f : Shoot M v w) : a.send (a.tap f) = a.stroke f := rfl

theorem track_stroke (f : Shoot M v w) :
    Track (a.stroke f) (fun t => a.via.map (mealMap a.U a.lamps (a.tap f t))) := rfl

theorem stroke_id (v) : a.stroke (.id M v) = 𝟙 _ := by
  simp only [stroke, Shoot.tape_id, Tape.wl_id, Tape.wr_id, send_id]

theorem stroke_seq (f : Shoot M v w) (g : Shoot M w y) (h : a.Ok (a.fare w)) :
    a.stroke (f.seq g) = a.stroke f ≫ a.stroke g := by
  simp only [stroke, Shoot.tape_seq, Tape.wl_seq, Tape.wr_seq]
  exact a.send_seq _ _ h

theorem stroke_same {f g : Shoot M v w} (h : f.Same a.U g) : a.stroke f = a.stroke g :=
  a.send_same (Eventually.of_forall fun _ => ((Shoot.tape_same.mpr h).wl _).wr _)

variable {a} {b : Tube l H N}

theorem Raft.seeds {i : a.rate v ≅ a.rate w} (h : a.Raft i) : a.seed v ∧ a.seed w := by
  induction h with
  | atom p q => exact ⟨p, q⟩
  | refl p => exact ⟨p, p⟩
  | trans _ _ ih jh => exact ⟨ih.1, jh.2⟩
  | symm _ ih => exact ih.symm

namespace Gate

variable {g : Gate a b} {s t : Grain N.N}

theorem via {p : a.rate v ≅ b.rate s}
    {f : a.rate v ≅ a.rate w} {h : b.rate s ≅ b.rate t}
    (gp : g.allows p) (af : a.Raft f) (bh : b.Raft h)
    (i : a.rate w ≅ b.rate t) (e : Carry p i f.hom h.hom) :
    g.Can i :=
  ⟨v, s, p, f, h, af, gp, bh, e.hom.symm⟩

theorem can {p : a.rate v ≅ b.rate s} (av : a.seed v) (bs : b.seed s) (gp : g.allows p) :
    g.Can p :=
  via gp (.refl av) (.refl bs) p (.id p)

theorem Can.seeds {p : a.rate v ≅ b.rate s} (h : g.Can p) : a.seed v ∧ b.seed s := by
  obtain ⟨_, _, _, _, _, af, _, bh, _⟩ := h
  exact ⟨af.seeds.2, bh.seeds.2⟩

theorem Can.move {p : a.rate v ≅ b.rate s}
    {f : a.rate v ≅ a.rate w} {h : b.rate s ≅ b.rate t}
    (gp : g.Can p) (af : a.Raft f) (bh : b.Raft h)
    (i : a.rate w ≅ b.rate t) (e : Carry p i f.hom h.hom) :
    g.Can i := by
  obtain ⟨_, _, p', f', h', af', gp', bh', sq⟩ := gp
  have k : Carry p' p f'.hom h'.hom := sq.symm
  exact via gp' (af'.trans af) (bh'.trans bh) i (k.comp e)

theorem canSelf {g : Gate a a} {i : a.rate v ≅ a.rate w}
    (h : a.Raft i) (k : g.allows (Iso.refl (a.rate v))) : g.Can i :=
  via k (.refl h.seeds.1) h i (by simp [Carry])

