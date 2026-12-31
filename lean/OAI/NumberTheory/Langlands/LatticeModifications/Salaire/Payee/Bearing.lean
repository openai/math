module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Groove
public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Payee.Facts
public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Ector
import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Bare

/-!
Salary metering on a ray (see Dial).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Payee
open Flight
variable {g : Payee x U m Y}
variable {C D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
variable (gen : g.B.seeds.Rep C) (j : Step → g.Acorn) (s : Sky Unit D E) (F : C⥤D)

structure Bearing where
  path : s.Path F
  z : AF g.G E
  scales : z.Scales 1
  iso (t a) : g.live a (j t).packet →
    IsoA (s.val t (F.obj (gen.obj a))) (z (g.roll.obj a (j t).packet))
  natural {a b} (e : g.B.seeds.edge a b) (t h k) :
    s.map t (F.map (gen.map e)) ≫ₐ (iso t b k).hom =
      (iso t a h).hom ≫ₐ z.map (g.roll.stroke e (j t).packet)
  lit (r a) : (∀ t, r ≤ t → g.live a (j t).packet) →
    s.Lit r (F.obj (gen.obj a))

namespace Bearing
variable {gen j s F} (b : Bearing gen j s F) (r : Groove j) {vol rate} (c : g.Canopy vol rate)
include b

abbrev sun (s : Sky Unit D E) (F : C⥤D) : Sun C D Unit E E := ⟨F, s, AF.id _⟩

def nest {a t} (h : g.live a (j t).packet) :
    Mor (s.val t (F.obj (gen.obj a))) (b.z ((j t).rider.val (g.grain a))) :=
  (b.iso _ _ h).hom ≫ₐ b.z.map (g.seat a (j t).packet)

include c
lemma nest_monic {a t} (h : g.live a (j t).packet) : (b.nest h).Monic :=
  (b.iso _ _ h).hom_monic.seq (b.scales.exact.map_monic (c.mono h))

include r in
lemma bright {a} (p : (j 0).Pos a) : s.Bright (F.obj (gen.obj a)) := by
  obtain ⟨w, h, z⟩ := r.opens c.head p
  exact ⟨w, h, b.lit _ _ (fun _ t => Acorn.live_pos _ c.head (z _ t))⟩

lemma lower {a : g.Turf} {d e : g.D} {t} (h : g.head.eff (d - e))
    (p : g.live (a, d) (j t).packet) (q : g.live (a, e) (j t).packet) :
    s.map t (F.map (gen.map (g.lower a h))) ≫ₐ b.nest q = b.nest p := by
  erw [nest, nest, ← Mor.seq_assoc, b.natural _ _ p, Mor.seq_assoc, ← AF.map_seq]
  erw [c.lower_sq p q h]

variable {u v : g.Turf} (f : g.hedge.Arrow u.val v.val) {d : g.D}
lemma across {t} (p : g.live (u, d) (j t).packet) (q : g.live (v, d) (j t).packet) :
    s.map t (F.map (gen.map (g.across f d))) ≫ₐ b.nest q =
      b.nest p ≫ₐ b.z.map ((j t).rider.map f.shoot) := by
  erw [nest, nest, ← Mor.seq_assoc, b.natural _ _ p, Mor.seq_assoc, ← AF.map_seq]
  erw [Mor.seq_assoc, ← AF.map_seq]
  erw [c.seed p q]
  rfl

include r
lemma across_iso (p : (j 0).Pos (u, d)) (q : (j 0).Pos (v, d))
    (vac : (j 0).rider.Vacuum f.shoot) :
    IsIso (gen.map (g.across f d)) := by
  refine Hold.iso_seen b.path (b.bright r c p) (b.bright r c q) ?_
  intro t ht
  have h := (j t).live_pos c.head (r.later c.head p ht)
  have k := (j t).live_pos c.head (r.later c.head q ht)
  apply Mor.IsIso.of_seq_left (g := (b.iso t _ k).hom) _ (b.iso t _ k).hom_isIso
  rw [b.natural _ _ h]
  exact (b.iso t _ h).hom_isIso.seq (b.z.map_isIso (c.across_iso (j 0).y vac h k))

end Bearing
end Payee
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
