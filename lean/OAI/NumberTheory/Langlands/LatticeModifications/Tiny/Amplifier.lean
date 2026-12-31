module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic

/-!
# Amplifying a port through an annual actor

Keep just a window, i.e. a subquotient of the amplified ambient
realizing the relayed pixel under light.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Amplifier

set_option autoImplicit false

open PIT
open scoped Ac

section

variable {C : Ac.{0}} [Abel C]
  {X Y Z X' Y' Z' : C}

def twist (s : Sq X Y) (i : IsoA Z Y) : Sq X Z :=
  s.seq (.epi i.inv i.inv_epic)

lemma hi (s : Sq X Y) (i : IsoA Z Y) : (twist s i).hi = s.hi := by
  rw [twist,Sq.seq_hi,Sq.epi_hi]
  rfl

lemma lo (s : Sq X Y) (i : IsoA Z Y) : (twist s i).lo = s.lo := by
  rw [twist,Sq.seq_lo,Sq.epi_lo,i.inv_monic.ker]
  rfl

lemma twist_square {s : Sq X Y} {i : IsoA Z Y} {s' : Sq X' Y'} {i' : IsoA Z' Y'}
    {a b} {c} (h : s.Square s' a b) (k : c ≫ₐ i'.hom = i.hom ≫ₐ b) :
    (twist s i).Square (twist s' i') a c := by
  apply h.horiz
  intro y z e
  rw [Sq.epi_has] at *
  subst z
  have g : b ≫ₐ i'.inv = i.inv ≫ₐ c := by
    apply i'.hom_isIso.cancel_right.mp
    rw [Mor.seq_assoc,Mor.seq_assoc,k]
    simp
  simpa using congrArg (·.act y) g

end

variable [Serre.Available.{0}] {I J : Type} {p : I → Film} {q : J → Film} {U : UFrame I}
  {V : UFrame J} {r : ℝ} (P : AnnualRelay U p V q r)
  {a b : Ports p} (x : a.Good U) (y : b.Good U)

abbrev fader := P.relay.step (amberPath p) (amberPath q)

lemma scales : (fader P).Scales r :=
  P.relay.step_scales _ _ P.scales

def window (x : a.Good U) :
    Sq ((haze V q).fuse.obj fun j => P.year j (a (P.index j)).X)
      (light V q (fader P (pixel U a))) :=
  twist (P.relay.exact.sq x.sq) (P.relay.comp _ _ _)

lemma roof :
    (window P x).hi = P.relay.af.sub (a.hi U) := by
  rw [window,hi,AF.Exact.sq_hi,x.sq_hi]

lemma base :
    (window P x).lo = P.relay.af.sub (a.lo U) := by
  rw [window,lo,AF.Exact.sq_lo,x.sq_lo]

lemma square {f : ∀ i, Mor (a i).X (b i).X}
    {g : Mor (pixel U a) (pixel U b)}
    (h : x.sq.Square y.sq ((haze U p).fuse.map f) ((light U p).map g)) :
    (window P x).Square (window P y)
      ((haze V q).fuse.map fun j => (P.year j).map (f (P.index j)))
      ((light V q).map ((fader P).map g)) := by
  have t := P.relay.exact.square h
  rw [P.map] at t
  exact twist_square t (P.relay.comp_natural _ _ g)

section

variable {X Y : (haze U p).world} {A B : (amber U p).C}

lemma deep (s : Sq X (light U p A)) :
    ((haze U p).depth X).push s.hi ≤ s.lo := by
  apply ((haze U p).depth_sq s).push_le_iff (U := ⊤) (U' := ⊥) |>.mp
  have e : (haze U p).depth (light U p A) = 0 := (amberPath p).depth_beam U A
  simp [e]

lemma by_depth (s : Sq Y (light U p A)) (f : Mor X Y) (h : ⊤ ≤ f.pull s.hi) :
    ((haze U p).depth X).range ≤ f.pull s.lo := by
  rw [← Mor.push_le_iff,← Mor.push_top,← Mor.seq_push,← Fog.natural,Mor.seq_push]
  exact ((Mor.push_mono _ (Mor.push_le_iff.mpr h))).trans (deep s)

lemma mono (s : Sq X (light U p A)) (t : Sq Y (light U p B))
    (lo : s.lo = ((haze U p).depth X).range)
    (f : Mor X Y) (h : ⊤ ≤ f.pull t.hi) (k : f.pull t.lo ≤ ((haze U p).depth X).range) :
    ∃ r : Mor A B, r.Monic ∧ s.Square t f ((light U p).map r) := by
  have e : f.pull t.lo = s.lo := (le_antisymm k (by_depth t f h)).trans lo.symm
  have g : s.Carries t f :=
    ⟨Mor.push_le_iff.mpr e.ge,Mor.push_le_iff.mpr (le_top.trans h)⟩
  obtain ⟨r,w⟩ := g.exists_square
  obtain ⟨a,rfl⟩ := (light_sat U p).full r
  exact ⟨a,(light_sat U p).faithful.of_map_monic (w.monic e),w⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Amplifier
