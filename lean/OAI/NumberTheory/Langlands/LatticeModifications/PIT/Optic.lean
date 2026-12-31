module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
public import OAI.NumberTheory.Langlands.AFSq

/-!
# Optics between short observations

Given two observations (subquotients in through-fog with values
in a short heart), compare them along a relay covering the
following change of ambient: an epi from the new ambient to
the image of the old, pulling the images of both cuts back
to the new cuts. This induces compatible isomorphisms between
the observations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology ENNReal

variable {I : Type}

theorem iso_defect {D : Ac} [Abel D] {X Y : D} (a : Sq X Y) :
    Nonempty (IsoA Y (a.hi.defect a.lo)) := by
  unfold Sb.defect
  have e : a.lo.proj.push a.hi = (a.hi.incl ≫ₐ a.lo.proj).range := by
    rw [Mor.range_seq, Sb.range_incl]
  rw [e]
  refine ⟨a.proj_epic.iso (Mor.factor_epic _) ?_⟩
  rw [Sq.ker_proj, Mor.ker_factor, Mor.ker_seq, Sb.ker_proj]

variable [Serre.Available.{0}]

theorem Fog.depth_sq (g : Fog I) {x y} (s : Sq x y) :
    s.Square s (g.depth x) (g.depth y) := by
  rw [← s.span_proj]
  exact Sq.square_span (g.depth _) (g.natural _) (g.natural _)

variable {J : Type} {U : UFrame I} {V : UFrame J} {p : I → Film} {q : J → Film}
variable {H : I → Heart} {K : J → Heart}

theorem Ports.good_of_sq {a : Ports p} {x} (s : Sq (a.base U) x)
    (hi : s.hi = a.hi U) (lo : s.lo = a.lo U) (h : (haze U p).Small x) :
    Good U a where
  incl := by rw [← hi, ← lo]; exact s.lo_le_hi
  deep := by
    rw [← hi, ← lo, ← s.pull_top, ← s.pull_bot,
      ← ((haze U p).depth_sq s).push_le_iff, h.2]
    simp
  finite := by
    rw [← hi, ← lo]
    exact h.1.iso (iso_defect s).some

namespace Relay

variable (R : Relay U p V q)
variable {X X' : (haze U p).world} {Y Y' : (haze V q).world}

/-- Matching ambient cuts across a given arrow. -/
structure Matches (S T : Sb X) (A B : Sb Y) (π : Mor Y (R.af X)) : Prop where
  epic : π.Epic
  hi : π.pull (R.af.sub S) = A
  lo : π.pull (R.af.sub T) = B

variable {R} {π : Mor Y (R.af X)} {π' : Mor Y' (R.af X')}
variable {f : Mor X X'} {f' : Mor Y Y'}

theorem sends {S : Sb X} {S' : Sb X'} {A : Sb Y} {A' : Sb Y'}
    (h : π.pull (R.af.sub S) = A) (h' : π'.pull (R.af.sub S') = A')
    (e : π ≫ₐ R.af.map f = f' ≫ₐ π') (k : f.push S ≤ S') :
    f'.push A ≤ A' := by
  rw [← h, ← h', Mor.push_le_iff, ← Mor.seq_pull, ← e,
    Mor.seq_pull, ← R.exact.sub_pull]
  exact π.pull_mono (R.af.sub_mono (Mor.push_le_iff.mp k))

variable {L : LightPath p H} {M : LightPath q K}
variable {x x' : (glass U H).C} {y y' : (glass V K).C}

theorem Matches.good_ports {b : Ports q} {π : Mor (b.base V) (R.af X)}
    (s : Sq X (L.beam U x))
    (h : R.Matches s.hi s.lo (b.hi V) (b.lo V) π) : Ports.Good V b :=
  Ports.good_of_sq ((Sq.epi π h.epic).seq (R.exact.sq s))
    (by rw [Sq.seq_hi, R.exact.sq_hi, Sq.epi_pull, h.hi])
    (by rw [Sq.seq_lo, R.exact.sq_lo, Sq.epi_pull, h.lo])
    (R.small _ (L.small U x))

variable (R L M)

/-- Compatibility of light path observations across a relay. -/
def Optic (s : Sq X (L.beam U x)) (t : Sq Y (M.beam V y))
    (π : Mor Y (R.af X)) :=
  R.Matches s.hi s.lo t.hi t.lo π

theorem comp_natural (g : Mor x x') :
    (M.beam V).map ((R.step L M).map g) ≫ₐ (R.comp L M x').hom =
      (R.comp L M x).hom ≫ₐ R.af.map ((L.beam U).map g) :=
  (R.compare L M).natural g

namespace Optic

variable {R L M}
variable {s : Sq X (L.beam U x)} {t : Sq Y (M.beam V y)}

theorem exists_iso (h : R.Optic L M s t π) :
    ∃ e : IsoA y (R.step L M x),
      t.Square (R.exact.sq s) π ((M.beam V).map e.hom ≫ₐ (R.comp L M x).hom) := by
  unfold Relay.Optic at h
  have lo : π.pull (R.exact.sq s).lo = t.lo := by rw [R.exact.sq_lo, h.lo]
  have hi : π.pull (R.exact.sq s).hi = t.hi := by rw [R.exact.sq_hi, h.hi]
  have k : t.Carries (R.exact.sq s) π :=
    ⟨Mor.push_le_iff.mpr lo.ge, Mor.push_le_iff.mpr hi.ge⟩
  have i : k.map.IsIso := Mor.isIso_iff.mpr
    ⟨k.square.monic lo, k.square.epic (by rw [← hi, h.epic.push_pull])⟩
  obtain ⟨e, he⟩ := (M.beam_sat V).full (k.map ≫ₐ (R.comp L M x).inv)
  have j : e.IsIso := (M.beam_sat V).faithful.of_map_isIso
    (he.symm ▸ i.seq (R.comp L M x).inv_isIso)
  refine ⟨j.iso, ?_⟩
  change t.Square _ _ ((M.beam V).map e ≫ₐ _)
  rw [(R.comp L M x).seq_hom_eq_iff.mpr he]
  exact k.square

def iso (h : R.Optic L M s t π) : IsoA y (R.step L M x) :=
  h.exists_iso.choose

theorem square (h : R.Optic L M s t π) :
    t.Square (R.exact.sq s) π ((M.beam V).map h.iso.hom ≫ₐ (R.comp L M x).hom) :=
  h.exists_iso.choose_spec

variable {s' : Sq X' (L.beam U x')} {t' : Sq Y' (M.beam V y')}

theorem natural (h : R.Optic L M s t π) (h' : R.Optic L M s' t' π')
    (e : π ≫ₐ R.af.map f = f' ≫ₐ π') {g : Mor x x'} {g' : Mor y y'}
    (a : s.Square s' f ((L.beam U).map g))
    (b : t.Square t' f' ((M.beam V).map g')) :
    h.iso.hom ≫ₐ (R.step L M).map g = g' ≫ₐ h'.iso.hom := by
  have c := h.square.seq (R.exact.square a)
  rw [e] at c
  apply (M.beam_sat V).faithful
  rw [AF.map_seq, AF.map_seq, ← (R.comp L M x').hom_monic.cancel,
    Mor.seq_assoc, comp_natural, ← Mor.seq_assoc]
  rw [c.unique (b.seq h'.square), Mor.seq_assoc]

end Optic

/-- Specialization to ports. -/
def PortsMatch (a : Ports p) (b : Ports q)
    (π : Mor (b.base V) (R.af (a.base U))) :=
  R.Matches (a.hi U) (a.lo U) (b.hi V) (b.lo V) π

namespace PortsMatch

variable {R} {a : Ports p} {b : Ports q}
  {π : Mor (b.base V) (R.af (a.base U))}

theorem good (h : R.PortsMatch a b π) (k : a.Good U) : b.Good V := by
  apply Matches.good_ports (L := amberPath p) (π := π) k.sq
  rw [k.sq_hi,k.sq_lo]
  exact h

theorem optic (h : R.PortsMatch a b π) (k : a.Good U) :
    R.Optic (amberPath p) (amberPath q) k.sq (h.good k).sq π := by
  rw [Optic, k.sq_hi, k.sq_lo, (h.good k).sq_hi, (h.good k).sq_lo]
  exact h

def iso (h : R.PortsMatch a b π) (k : a.Good U) :
    IsoA (pixel V b) (R.step (amberPath p) (amberPath q) (pixel U a)) :=
  (h.optic k).iso

variable {a' : Ports p} {b' : Ports q}
  {π' : Mor (b'.base V) (R.af (a'.base U))}

theorem flash_natural (h : R.PortsMatch a b π) (h' : R.PortsMatch a' b' π')
    (k : a.Good U) (k' : a'.Good U)
    (l : ∀ i, Mor (a i).X (a' i).X) (m : ∀ j, Mor (b j).X (b' j).X)
    (e : π ≫ₐ R.af.map ((haze U p).fuse.map l) = (haze V q).fuse.map m ≫ₐ π')
    (hi : ((haze U p).fuse.map l).push (a.hi U) ≤ a'.hi U)
    (lo : ((haze U p).fuse.map l).push (a.lo U) ≤ a'.lo U) :
    (h.iso k).hom ≫ₐ (R.step (amberPath p) (amberPath q)).map (flash U a a' l) =
      flash V b b' m ≫ₐ (h'.iso k').hom := by
  refine (h.optic k).natural (h'.optic k') e (k.square k' l hi lo)
    ((h.good k).square (h'.good k') m ?_ ?_)
  · exact sends (Matches.hi h) (Matches.hi h') e hi
  · exact sends (Matches.lo h) (Matches.lo h') e lo

end PortsMatch
end Relay

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
