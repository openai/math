module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain

/-! # Yearwise reindex of seed syntax -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I J : Type} {M : Machine I} (p : J → I)

/-- Pull the yearwise machinery along an index map. -/
@[instance_reducible] def Machine.retake (M : Machine I) (p : J → I) : Machine J where
  bench j := M.bench (p j)
  R j := M.R (p j)
  Mask j := M.Mask (p j)

/-- Pull yearwise, specifying also a width for the new grain. -/
@[instance_reducible] def Grain.retake {N : I → Ac.{0}} (a : Grain N) (p : J → I)
    (x : Col → ℚ) : Grain (fun j => N (p j)) where
  w j := a.w (p j)
  width := x
  aux j := a.aux (p j)

def Shoot.retake {a b} (f : Shoot M a b) (p : J → I) (x y : Col → ℚ) :
    Shoot (M.retake p) (a.retake p x) (b.retake p y) :=
  fun j => f.val (p j)

def Guard.retake (g : Guard M) (p : J → I) : Guard (M.retake p) where
  accepts j := g.accepts (p j)

/-- Aligned yearwise data for inventory preservation.
No filter assumption here. -/
structure Hedge.Retake (h : Hedge M) (p : J → I) (k : Hedge (M.retake p)) : Prop where
  face : k.st.F = h.st.F
  kit : k.st.K = h.st.K ∘ p
  roles : k.roles = h.roles ∘ p
  region : k.region = fun j => h.region (p j)
  guard : k.guard = h.guard.retake p

/-- Repetition preserving inventory. -/
structure Hedge.Reprise (h : Hedge M) (p : J → I) (k : Hedge (M.retake p)) : Prop
    extends h.Retake p k where
  filter : Tendsto p k.st.U.f h.st.U.f

namespace Hedge.Reprise

variable {p} {h : Hedge M} {k : Hedge (M.retake p)} (e : h.Reprise p k)
include e

theorem grown {a} (v : h.Grown a) : k.Grown (a.retake p a.width) where
  usage := by
    rw [e.roles, e.face, e.kit]
    exact {
      valid := e.filter.eventually v.usage.valid
      fits := e.filter.eventually v.usage.fits
      regular := e.filter.eventually v.usage.regular
      roles := e.filter.eventually v.usage.roles
      spare := {
        batchSpare := v.usage.spare.batchSpare.elim fun f g =>
          ⟨f, g.1, e.filter.eventually g.2⟩
        roleSpare := v.usage.spare.roleSpare.elim fun f g =>
          ⟨f, g.1, e.filter.eventually g.2⟩ }
    }
  width := by
    rw [e.face]
    exact ⟨v.width.supports, e.filter.eventually v.width.current,
      e.filter.eventually v.width.le, v.width.tendsto.comp e.filter⟩
  bound := v.bound.elim fun c vc => ⟨c, e.filter.eventually vc⟩

theorem legal {a b} {f : Shoot M a b} (v : h.Legal f) (x y : Col → ℚ) :
    k.Legal (f.retake p x y) where
  width := e.filter.eventually v.width
  supports := by rw [e.region]; exact e.filter.eventually v.supports
  accepts := by rw [e.guard]; exact e.filter.eventually v.accepts

def graph : h.grove.graph.Map k.grove.graph where
  obj x := ⟨_, e.grown x.property⟩
  map g := ⟨_, e.legal g.legal _ _⟩

def seeds {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (h.grove.seeds eff).Map (k.grove.seeds eff) :=
  e.graph.box (.id _)

end Hedge.Reprise
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I J : Type} {M : Machine J} {S : I → Type}

/-- A flat inventory with constituent row inventories.
The flat years in `J` are sampled along an array of maps,
not necessarily inclusions or literally sigma-type.
Underlying year data (machine) exact. No conditions bundled.
-/
structure Clippings (U : UFrame I) (M : Machine J) (p : ∀ i, S i → J) where
  flat : Hedge M
  row (i) : Hedge (M.retake (p i))

namespace Clippings

variable {U : UFrame I} {p : ∀ i, S i → J} (c : Clippings U M p)

structure Valid : Prop where
  ae (P : J → Prop) :
    (∀ᶠ j in c.flat.st.U.f, P j) ↔ ∀ᶠ i in U.f, ∀ᶠ s in (c.row i).st.U.f, P (p i s)
  year : ∀ᶠ i in U.f, c.flat.Retake (p i) (c.row i)

/-- Growable in the rows. -/
def Eligible (a : Grain M.N) (x : I → Col → ℚ) : Prop :=
  ∀ᶠ i in U.f, (c.row i).Grown (a.retake (p i) (x i))

structure Clip where
  grain : Grain M.N
  grown : c.flat.Grown grain
  width : I → Col → ℚ
  eligible : c.Eligible grain width

@[instance_reducible]
def grove : Grove M :=
  ⟨c.flat, c.Clip, Clip.grain⟩

def erase : c.grove.graph.Map c.flat.grove.graph where
  obj x := ⟨x.grain, x.grown⟩
  map f := f

def forget {D : Type} [AddCommGroup D] (eff : D → Prop) :
    (c.grove.seeds eff).Map (c.flat.grove.seeds eff) :=
  c.erase.box (.id _)

/-- Width homogeneous along each row. Stronger than having rational row-limit width. -/
def Still (a : Grain M.N) (x : I → Col → ℚ) : Prop :=
  ∀ᶠ i in U.f, ∀ᶠ s in (c.row i).st.U.f, a.year (p i s) = x i

/-- Slow parameter along the outer index, for density.
Any divergent bound on flat years dominates a divergent sequence
taking eventually constant values in (almost all) rows. -/
def Slack : Prop :=
  ∀ N : J → ℕ, Tendsto N c.flat.st.U.f atTop →
    ∃ n : J → ℕ, Tendsto n c.flat.st.U.f atTop ∧
      (∀ᶠ j in c.flat.st.U.f, n j ≤ N j) ∧
      ∀ᶠ i in U.f, ∃ m, ∀ᶠ s in (c.row i).st.U.f, n (p i s) = m

namespace Valid

variable {c} (h : c.Valid)
include h

theorem legal {a b} {f : Shoot M a b} (v : c.flat.Legal f) :
    ∀ᶠ i in U.f, ∀ x y, (c.row i).Legal (f.retake (p i) x y) := by
  filter_upwards [h.year, (h.ae _).mp v.width, (h.ae _).mp v.supports,
    (h.ae _).mp v.accepts] with i i0 a b k x y
  exact ⟨a, by rw [i0.region]; exact b, by rw [i0.guard]; exact k⟩

theorem eligible_of_width {a} (v : c.flat.Grown a) {x}
    (w : ∀ᶠ i in U.f, HasWidth (c.row i).st.U c.flat.st.F (fun s => a.w (p i s)) (x i)) :
    c.Eligible a x := by
  obtain ⟨f, f1, f2⟩ := v.usage.spare.batchSpare
  obtain ⟨g, g1, g2⟩ := v.usage.spare.roleSpare
  obtain ⟨n, vn⟩ := v.bound
  filter_upwards [h.year, (h.ae _).mp v.usage.valid, (h.ae _).mp v.usage.fits,
    (h.ae _).mp v.usage.regular, (h.ae _).mp v.usage.roles,
    (h.ae _).mp f2, (h.ae _).mp g2, (h.ae _).mp vn, w] with i i0 v w r s f2 g2 u t
  refine ⟨?_, by rw [i0.face]; exact t, ⟨n,u⟩⟩
  rw [i0.face, i0.roles, i0.kit]
  exact ⟨⟨v,w⟩, r, s, ⟨⟨f,f1,f2⟩, ⟨g,g1,g2⟩⟩⟩

theorem eligible {a} (v : c.flat.Grown a) {x} (w : c.Still a x) : c.Eligible a x := by
  refine h.eligible_of_width v ?_
  filter_upwards [w, (h.ae _).mp v.width.current] with i wi b
  obtain ⟨s, ws, b1⟩ := (wi.and b).exists
  exact ⟨ws ▸ b1, b, wi.mono fun s e => e.ge, tendsto_const_nhds.congr' (wi.mono fun s e => e.symm)⟩

theorem le {a} (v : c.flat.Grown a) {x} (w : c.Eligible a x) :
    ∀ᶠ i in U.f, a.width ≤ x i := by
  filter_upwards [w, (h.ae _).mp v.width.le] with i wi b
  exact ge_of_tendsto wi.width.tendsto b

open scoped Topology

theorem tendsto {a} (v : c.flat.Grown a) {x} (w : c.Eligible a x) :
    Tendsto x U.f (𝓝 a.width) := by
  intro s hs
  obtain ⟨t, t1, t2, t3⟩ := exists_mem_nhds_isClosed_subset hs
  change ∀ᶠ i in U.f, x i ∈ s
  filter_upwards [w, (h.ae _).mp (v.width.tendsto.eventually t1)] with i wi b
  exact t3 (t2.mem_of_tendsto wi.width.tendsto b)

end Valid
end Clippings
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
