module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cassette
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CassetteSupport
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Neutrality through changes of coordinates.

Neutrality only concerns the yearly kernel and cokernel costs; thus no
uniform bounds needed at either endpoint. In particular, it is invariant
under packet permutations/coherences.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT
open scoped Ac

section
variable {C : Ac} [Abel C] {X Y X' Y' : C}
variable {f : Mor X Y} {g : Mor X' Y'}
variable {u : Mor X X'} {v : Mor Y Y'}

private theorem iso_sq (hu : u.IsIso) (hv : v.IsIso)
    (h : u ≫ₐ g = f ≫ₐ v) :
    Nonempty (IsoA f.ker.obj g.ker.obj) ∧ Nonempty (IsoA f.range.quot g.range.quot) := by
  constructor
  · have e : f.ker = u.pull g.ker := by
      rw [← hv.monic.ker_seq f, ← h, Mor.ker_seq]
    refine ⟨(f.ker.incl_monic.seq hu.monic).iso g.ker.incl_monic ?_⟩
    rw [Mor.range_seq, Sb.range_incl, Sb.range_incl, e, hu.epic.push_pull]
  · have e : g.range = v.push f.range := by
      rw [← hu.epic.range_seq g, h, Mor.range_seq]
    refine ⟨f.range.proj_epic.iso (hv.epic.seq g.range.proj_epic) ?_⟩
    rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, e, hv.monic.pull_push]

end

variable {I : Type} {M : Machine I}
variable {a b c d : Batch M.N}
variable (s : Station I) (p : Lamps M)

private lemma map_seq (f : Tape M a b) (g : Tape M b c) (i) :
    (f.seq g).map p i = f.map p i ≫ₐ g.map p i := by
  rw [Tape.map, Tape.seq_val, Machine.fire_seq, Bench.Eye.map_seq]
  rfl

private lemma map_id (a : Batch M.N) (i) :
    (Tape.id M a).map p i = aid _ := by
  rw [Tape.map, Tape.id_val, Machine.fire_id, Bench.Eye.map_aid]

private lemma map_band (r : Rib a b) (i) :
    ((r.band (M := M)).map p i).IsIso := by
  refine ⟨r.rewind.map p i, ?_, ?_⟩
  · rw [← map_seq, Rib.band_rewind, map_id]
  rw [← map_seq, Rib.rewind_band, map_id]

private lemma thin_iff {X Y : ∀ i, (p i).C}
    (h : ∀ i, Nonempty (IsoA (X i) (Y i))) :
    Thin s p X ↔ Thin s p Y := by
  unfold Thin
  rw [funext (fun i => (p i).ν_iso (h i).some)]

theorem neutral_rib (r : Rib a c) (t : Rib b d)
    {f : Tape M a b} {g : Tape M c d}
    (sq : r.band.seq g = f.seq t.band) :
    f.Neutral s p ↔ g.Neutral s p := by
  have h (i) : r.band.map p i ≫ₐ g.map p i = f.map p i ≫ₐ t.band.map p i := by
    rw [← map_seq, ← map_seq, sq]
  have k i := iso_sq (map_band p r i) (map_band p t i) (h i)
  exact and_congr (thin_iff s p (fun i => (k i).1)) (thin_iff s p (fun i => (k i).2))

theorem neutral_wr_twice (f : Tape M a b) (c d) :
    ((f.wr c).wr d).Neutral s p ↔ (f.wr (c.mul d)).Neutral s p :=
  neutral_rib s p _ _ (Rib.band_assoc_left f c d)

theorem neutral_wr_rib (f : Tape M a b) (r : Rib c d) :
    (f.wr c).Neutral s p ↔ (f.wr d).Neutral s p := by
  apply neutral_rib s p (r.wl a) (r.wl b)
  rw [Rib.band_wl, Rib.band_wl]
  exact (r.clear_band.right f).symm

theorem neutral_wl_wr (f : Tape M a b) (c d) :
    ((f.wl c).wr d).Neutral s p ↔ ((f.wr c).wr d).Neutral s p := by
  apply neutral_rib s p ((Rib.braid c a).wr d) ((Rib.braid c b).wr d)
  rw [Rib.band_wr, Rib.band_wr, ← Tape.wr_seq, ← Tape.wr_seq, Rib.band_braid_right]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
