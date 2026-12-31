module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Focus

/-! Spectator substitution, after passive battery stabilization -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

open Filter Bench
open scoped Topology

namespace Starlight

variable (f : Starlight)
variable {J : Type}

private lemma raw [Fintype J] (b : J → f.H) :
    ∃ (d : f.B.N), f.B.rank d = 1 ∧
      ∃ (t : J → f.B.N), (∀ j, f.B.rank (t j) = len _ (b j)) ∧
      ∀ j, Nonempty (IsoA (b j ⊗ₒ f.t.contract d) (f.t.contract (t j))) := by
  choose y hy using fun j => f.B.has_rank (len _ (b j)) ((len _).nonneg _)
  have nc (j) : Nonempty (IsoA (f.W.F (b j)) (f.W.F (f.t.contract (y j)))) :=
    Stock.Sound.rich ((f.scale.len_eq _).trans ((f.W.len_eq _).trans (hy j)).symm)
  let e j := (nc j).some
  obtain ⟨c,u,hc,_,g⟩ := f.tight.spread (fun j => (e j).hom) f.T.bank_top
    (fun _ => f.W.stored.supports_top _)
  let d := f.t.expand c
  have hd : f.B.rank d = 1 := hc
  refine ⟨d,hd, fun j => y j ⊗ₒ d, ?_, ?_⟩
  · intro j; rw [f.B.rank_tensor,hd,mul_one,hy]
  intro j
  obtain ⟨v,hv⟩ := g j
  have hi : v.IsIso := by
    apply f.tight.faithful.of_map_isIso
    rw [hv]
    exact (f.W.A.addIso u _).inv_isIso.seq
      ((e j).hom_isIso.seq (f.W.A.addIso u _).hom_isIso)
  exact ⟨hi.iso.trans (f.t.contract.mul _ d)⟩

variable {I : Type} (U : UFrame I) [Serre.Available.{0}]

abbrev cord := thread U (fun _ => f.B)

/-- Annual battery wire, annual spectator wires and *passive* rewiring isomorphisms. -/
structure Substitution (b : J → f.A U) where
  d : f.cord U
  one (i) : len _ ((f.via U d).rep i) = 1
  t : J → f.cord U
  raw (j i) : IsoA ((b j).rep i ⊗ₒ (f.via U d).rep i) ((f.via U (t j)).rep i)

lemma substitution [Finite J] (b : J → f.A U) : Nonempty (f.Substitution U b) := by
  let _ := Fintype.ofFinite J
  choose x hx y hy w using fun i => f.raw (fun j => (b j).rep i)
  let d : f.cord U := ⟨x,1,Eventually.of_forall fun i => (hx i).le⟩
  have h (j) : ∃ k, ∀ᶠ i in U.f, f.B.rank (y i j) ≤ k := by
    obtain ⟨k,hk⟩ := (U.ranked (fun _ => f.H)).ok_rep (b j)
    exact ⟨k, hk.mono fun i h => (hy i j).le.trans h⟩
  let t (j) : f.cord U := ⟨fun i => y i j,h j⟩
  exact ⟨d,fun i => (f.tight.fits.weight f.scale (x i)).trans (hx i),
    t,fun j i => (w i j).some⟩

variable {f U} {b : J → f.A U} (s : f.Substitution U b)

lemma Substitution.rank : len _ (f.via U s.d) = 1 :=
  tendsto_nhds_unique (U.ranked_transfers _ (f.via U s.d))
    (tendsto_const_nhds.congr fun i => (s.one i).symm)

/-- Passive rewiring. -/
def Substitution.rewire (j) : IsoA (b j ⊗ₒ f.via U s.d) (f.via U (s.t j)) :=
  (U.ranked (fun _ => f.H)).iso _ _ (s.raw j)

end Starlight

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
