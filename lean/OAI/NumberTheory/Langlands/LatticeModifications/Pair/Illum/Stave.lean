module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trill
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-! # Frames tuned for playback -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (r : V.Reindex U)

open Filter

private lemma grille {α S : Type} [Nonempty S] (F : Filter α)
    (g : I → S → α)
    (h : ∀ s : I → S, Tendsto (fun i => g i (s i)) U.f F)
    (s : J → S) :
    Tendsto (fun j => g (r j) (s j)) V.f F := by
  intro t ht
  let z := fun i => Classical.epsilon (fun k => g i k ∉ t)
  have a : ∀ᶠ i in U.f, g i (z i) ∈ t := h z ht
  refine (r.tendsto.eventually a).mono fun j hj => ?_
  change g (r j) (s j) ∈ t
  by_contra h
  have n : ∃ k, g (r j) k ∉ t := ⟨_,h⟩
  exact (Classical.epsilon_spec n) hj

variable [Serre.Available.{0}] {f : Starlight} {x y : f.A U}

abbrev Starlight.slow (f : Starlight) := r.ranked (fun _ => f.W.C)
abbrev Starlight.run (f : Starlight) := r.ranked (fun _ => f.H)

lemma chord_repeats (e : Spool f U) {d : Mor (f.see U x) (f.see U y)}
    (h : ∀ s, chord s x ≫ₐ d = d ≫ₐ chord s y) (s) :
    chord s (f.run r x) ≫ₐ (f.slow r).map d =
      (f.slow r).map d ≫ₐ chord s (f.run r y) := by
  obtain ⟨g,rfl⟩ := e.step.map_surjective _ _ d
  unfold chord Starlight.slow
  erw [r.ranked_map,← ULPlan.map_seq,← ULPlan.map_seq,ULPlan.map_eq_iff]
  refine grille r _ (fun i a => ((U.ranked (fun _ => f.W.C)).weight i).rk
    (ringBell a (x.rep i) ≫ₐ g i - g i ≫ₐ ringBell a (y.rep i))) ?_ s
  intro t
  have h := h t
  unfold chord at h
  rw [← ULPlan.map_seq,← ULPlan.map_seq,ULPlan.map_eq_iff] at h
  exact h

variable {C : Ac.{0}} {o : C}

/-- A viewer, tagged by its naked wire, knowing annual songs. -/
structure Harp (song : f.Song I → Mor o o) where
  wire : f.A U
  view : AF C (f.E U)
  tag : IsoA (view o) (f.see U wire)
  hears (s) : view.map (song s) ≫ₐ tag.hom = tag.hom ≫ₐ chord s wire

variable {song : f.Song I → Mor o o} (a b : Harp (U := U) song)

/-- Any viewer comparison extends on the wires to arbitrary flat-year songs. -/
lemma harp_eq (e : Spool f U) (i : AI a.view b.view) (s) :
    let d := (f.slow r).map (a.tag.inv ≫ₐ (i.app o).hom ≫ₐ b.tag.hom)
    chord s (f.run r a.wire) ≫ₐ d = d ≫ₐ chord s (f.run r b.wire) := by
  refine chord_repeats r e (fun t => ?_) _
  apply a.tag.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← a.hears t,Mor.seq_assoc,a.tag.hom_inv_seq,
    ← Mor.seq_assoc,i.natural,Mor.seq_assoc,b.hears,
    Mor.seq_assoc,a.tag.hom_inv_seq,Mor.seq_assoc]

variable {D : Ac.{0}} {p : D} {sc : f.Song J → Mor p p} {m : Matinee o p}
    {W : AF D (f.E V)}

/-- Reaches a new viewer with generated song relation. -/
def Echoes (m : Matinee o p) (a : Harp (U := U) song)
    (W : AF D (f.E V)) (sc : f.Song J → Mor p p) :=
  ∃ k : IsoA (f.slow r (f.see U a.wire)) (W p),
    m.Displays (a.view.seq (f.slow r)) W (((f.slow r).iso a.tag).trans k) ∧
    ∀ s, chord s (f.run r a.wire) ≫ₐ k.hom = k.hom ≫ₐ W.map (sc s)

variable {r a b}

lemma Echoes.peer (e : Spool f U) (i : Nonempty (AI a.view b.view))
    (h : Echoes r m b W sc) : Echoes r m a W sc := by
  obtain ⟨i⟩ := i
  obtain ⟨k,⟨j,p⟩,s⟩ := h
  refine ⟨((f.slow r).iso (a.tag.symm.trans ((i.app o).trans b.tag))).trans k,
    ⟨(i.post _).trans j,?_⟩,fun t => ?_⟩
  · change ((f.slow r).map _ ≫ₐ _) ≫ₐ _ = _
    erw [Mor.seq_assoc,p]
    simp only [IsoA.trans_hom, AF.iso_hom,IsoA.symm_hom]
    erw [← Mor.seq_assoc ((f.slow r).map a.tag.hom), ← AF.map_seq,IsoA.hom_inv_seq,
      AF.map_seq,Mor.seq_assoc]
  · erw [IsoA.trans_hom,← Mor.seq_assoc,harp_eq r a b e i,Mor.seq_assoc,s,Mor.seq_assoc]
    rfl

open DG
variable [Db.Law] {F : Face} {n : f.records I}
variable {O : Objective (f.years I) U F n}

@[instance_reducible]
def harp {g : Focus O} (v : g.Sharp) (l : Lens g) {s : O.Scope} (i : s.Eye)
    (e : Spool f U) :
    Harp (U := U) O.song where
  wire := l.wire i
  view := g.Γ i.p
  tag := (l.read i).symm
  hears t := by
    apply (l.read i).hom_isIso.cancel_left.mp
    rw [IsoA.symm_hom,← Mor.seq_assoc,l.toll e v,Mor.seq_assoc,
      IsoA.hom_inv,Mor.seq_aid,IsoA.hom_inv_seq,chord_chime e]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
