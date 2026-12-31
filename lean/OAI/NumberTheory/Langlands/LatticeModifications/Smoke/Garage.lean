module
public import OAI.NumberTheory.Langlands.LatticeModifications.Smoke.Park

/-! Simultaneous parking -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Smoke

open Pair Pair.Illum Filter Bench
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J K : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} (e : Spool f U)

local notation "P" => U.ranked (fun _ => f.H)
local notation "Q" => U.ranked (fun _ => f.W.C)
local notation "F" => e.toEcho.F
local notation "A" => e.toEcho.A

private lemma twin (x : f.A U) :
    ∃ t : f.cord U, ∃ a : AYear x (f.via U t), ∀ i, (a i).IsIso := by
  choose y hy using fun i => f.B.has_rank (len _ (x.rep i)) ((len _).nonneg _)
  obtain ⟨w,hw⟩ := (P).ok_rep x
  let t : f.cord U := ⟨y,w,hw.mono fun i hi => (hy i).le.trans hi⟩
  have h (i) : len _ (f.W.F (x.rep i)) = len _ (f.W.F ((f.via U t).rep i)) :=
    (f.scale.len_eq _).trans ((f.W.len_eq _).trans (hy i)).symm
  exact ⟨t,fun i => (Stock.Sound.rich (h i)).some.hom,
    fun i => (Stock.Sound.rich (h i)).some.hom_isIso⟩

private lemma arrive {d : Cell f U} {u : d.Annual} {x : f.A U} {t : f.cord U}
    {a : AYear x (f.via U t)} (h : ∀ i, (a i).IsIso) {g} (w : Opens u a g) :
    ∃ (y : f.cord U) (v : PYear (x ⊗ₒ d.val) (f.via U y)), ∀ᶠ i in U.f, (v i).IsIso := by
  let z i := f.t.contract.mul (t.1 i) (d.wire.1 i)
  refine ⟨t ⊗ₒ d.wire,fun i => g i ≫ₐ (z i).hom,w.mono fun i hi => Mor.IsIso.seq ?_ (z i).hom_isIso⟩
  apply f.tight.faithful.of_map_isIso
  rw [hi]
  exact (IsoA.inv_isIso _).seq ((h i).seq (IsoA.hom_isIso _))

variable (b : J → f.A U) [U.CI] [Countable J] [Countable K] (s t : K → J)

/-- Countable annual active diagram. Intertwining even annually, on large sets. -/
lemma plays (a : ∀ k, AYear (b (s k)) (b (t k))) :
    ∃ (p : Park b) (u : p.d.Annual), ∀ k, ∃ z, p.Plays u (a k) z := by
  choose w r hr using fun j => twin (b j)
  let x : J ⊕ K → _ := Sum.elim b (fun k => b (s k))
  let y : J ⊕ K → _ := Sum.elim (fun j => f.via U (w j)) (fun k => b (t k))
  let moves : ∀ i, AYear (x i) (y i) := Sum.rec r a
  obtain ⟨d,u,hu⟩ := opens moves
  choose v raw ok using fun j => arrive (hr j) (hu (.inl j)).choose_spec
  let p : Park b := ⟨d,v,raw,ok⟩
  exact ⟨p,u,fun k => p.plays (hu (.inr k)).choose_spec⟩

lemma mirrors (a : ∀ k, Mor (F (b (s k))) (F (b (t k)))) :
    ∃ (p : Park b) (u : p.d.Annual), ∀ k, ∃ z, p.Mirrors e (p.d.paid e u) (a k) z := by
  choose v hv using fun k => e.step.map_surjective _ _ (a k)
  obtain ⟨p,u,w⟩ := plays b s t v
  refine ⟨p,u,fun k => ?_⟩
  rw [← hv k]
  obtain ⟨z,h⟩ := w k
  exact ⟨z,p.mirrors e h⟩

include e in
/-- Countable passive spectator diagram. -/
lemma park (g : ∀ k, Mor (b (s k)) (b (t k))) :
    ∃ p : Park b, ∀ k, ∃ z, p.Matches (g k) z := by
  obtain ⟨p,u,h⟩ := mirrors e b s t (fun k => (F).map (g k))
  refine ⟨p,fun k => ?_⟩
  obtain ⟨z,hz⟩ := h k
  exact ⟨z,(p.matches_iff e (p.d.paid e u) _ z).mpr hz⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Smoke
