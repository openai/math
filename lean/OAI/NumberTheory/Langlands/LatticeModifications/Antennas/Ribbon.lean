module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Splice

/-! # Splicing on arbitrarily small common bands -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Filter
open Emission PIT Emission.Projector

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} {P : Projector x y b}

/-- Filter of sufficiently narrow bands. -/
def narrow (P : Projector x y b) : Filter P.Band where
  sets := {s | ∃ d : I → Prop, (∀ᶠ i in x.U.f, d i) ∧
      ∀ u : P.Band, (∀ i, u.atRow i → d i) → u ∈ s}
  univ_sets := ⟨_,.of_forall (fun _ => trivial),fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨d,h,r⟩ e
    exact ⟨d,h,fun u p => e (r u p)⟩
  inter_sets := by
    rintro _ _ ⟨d,h,r⟩ ⟨d',h',r'⟩
    exact ⟨_,h.and h',fun u p => ⟨r u (fun i a => (p i a).1),
      r' u (fun i a => (p i a).2)⟩⟩

theorem narrow_nonempty (h : P.scope.Whole) : (narrow P).NeBot := by
  rw [Filter.neBot_iff]
  intro he
  have e : ∅ ∈ narrow P := by simp [he]
  obtain ⟨d,t,g⟩ := e
  exact g ⟨_, fun _ => And.left, Eventually.and h t⟩ (fun _ => And.right)

variable {T : Type} [SmallCategory T]

/-- Splice data for just a stamp and a reel. -/
structure Ribbon (u : P.Band)
    (a : Batch x.M.N) (c : Batch y.M.N)
    (r : Emission.Reel x.M T) (s : Emission.Reel y.M T) where
  stamp : Strip u a c
  pair (i) (hi : u.atRow i) : Pair (u.foot i hi).grade T
  left (i hi) : (pair i hi).left = r.frame i (x.v.mask i)
  right (i hi) : ∀ᶠ j in (b.over i).f,
    (pair i hi).right j = s.frame j (y.v.mask j)

variable {D : Type} [AddCommGroup D] {eff : D → Prop} {u : P.Band}

abbrev Ribbon.splice (m : Rig x eff T) (n : Rig y eff T)
    (r : Ribbon u m.stamp n.stamp m.reel n.reel) : P.Splice m n :=
  ⟨u,r.stamp,r.pair,r.left,r.right⟩

theorem ribbon_sync (h : P.scope.Whole)
    {m : Rig x eff T} {n : Rig y eff T}
    (s : P.Sync m n) :
    ∀ᶠ u in narrow P, Nonempty (Ribbon u m.stamp n.stamp m.reel n.reel) := by
  obtain ⟨z⟩ := s.splice h
  refine ⟨_,z.u.large,fun u p => ⟨
    ⟨fun i a => z.stamp.pkt i (p i a),fun i a => z.stamp.left i (p i a),
      fun i a => z.stamp.right i (p i a)⟩,fun i a => z.pair i (p i a),
      fun i a => z.left i (p i a),fun i a => z.right i (p i a)⟩⟩

abbrev dummy (x : Lot K I) (a : Batch x.M.N) (r : Emission.Reel x.M T) :
    Rig x (fun _ : ℤ => True) T where
  stamp := a
  reel := r
  live _ _ := True

/-- Sync just of given stamp and reel (thus independent of layout if
projector scope is). -/
abbrev Faces (P : Projector x y b)
    (a : Batch x.M.N) (c : Batch y.M.N)
    (r : Emission.Reel x.M T) (s : Emission.Reel y.M T) :=
  P.Sync (dummy x a r) (dummy y c s)

variable {a : Batch x.M.N} {c : Batch y.M.N}
variable {r : Emission.Reel x.M T} {s : Emission.Reel y.M T}

theorem Faces.ribbon (f : Faces P a c r s) (h : P.scope.Whole) :
    ∀ᶠ u in narrow P, Nonempty (Ribbon u a c r s) :=
  ribbon_sync h f

namespace Ribbon

variable (z : Ribbon u a c r s)

/-- Matching tick batches. -/
abbrev tick (t : T) : Strip u (r.packet t) (s.packet t) :=
  (z.splice (dummy ..) (dummy ..)).reel t

theorem trades {t t'} (f : t ⟶ t') :
    (z.tick t).Trades (z.tick t') (r.map f) (s.map f) :=
  (z.splice (dummy ..) (dummy ..)).reel_trades f

end Ribbon

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
