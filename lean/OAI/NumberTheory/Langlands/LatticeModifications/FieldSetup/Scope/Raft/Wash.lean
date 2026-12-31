module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedArc
public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.Palm

/-!
# Meromorphic language for sailing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (Q : Osc l.field)

-- The coefficient rings Q.WB ⊆ Q.MF over any oscillator Q of l.field.
namespace AtSea
scoped instance : PerfectRing Q.B p.val := Q.perf
end AtSea

open scoped AtSea

/-- Per-tack gauge data. -/
abbrev Rows (l : S.Scope p) (B : Type) [CommRing B] := l.Tack → Gauge S.n Unit B

abbrev rows {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (x : Rows l B) : Rows l C := fun r => Gauge.map f (x r)

abbrev inc {n : ℕ} {E : Type} : Gauge n E Q.WB →* Gauge n E Q.MF :=
  Gauge.map (algebraMap Q.WB Q.MF)

abbrev scene := (a.cue z).scene a.side a.neutral

abbrev sea : Tags a.profile Q.WB Q.MF := (a.scene z).merTags Q ()

abbrev sea0 : Tags.Hom (a.tags z) (a.sea z l.field.osc) :=
  (a.scene z).toMer l.field.osc ()

abbrev wave {Q Q' : Osc l.field} (f : Q.Hom Q') :
    Tags.Hom (a.sea z Q) (a.sea z Q') := (a.scene z).merTagsHom f _

abbrev wash : Tags.Hom (a.tags z) (a.sea z Q) := (a.wave z Q.incl).comp (a.sea0 z)

def seaPlank (v : a.profile.Vertex) := Gauge.map (a.wash z Q).ambient (a.plank z v)

abbrev oak (r : l.Tack) (v : a.profile.Vertex) := Gauge.portion r.e (a.seaPlank z Q v)

lemma seaPlank_succ (i : a.profile.Leg) :
    a.seaPlank z Q i.succ = a.seaPlank z Q i.castSucc *
      (a.step i).chord (a.bank i) ((a.sea z Q).z (.inl i)) := by
  rw [seaPlank, a.plank_succ, map_mul, chord, Step.chord, Tori.map_dg,
    Tori.vmap_powv, Tags.Hom.z]; rfl

lemma seaPlank_zero :
    a.seaPlank z Q 0 = (a.sea z Q).F (a.seaPlank z Q (Fin.last _)) := by
  rw [seaPlank, a.plank_zero, Tags.Hom.F]; rfl

lemma oak_eq (r v) :
    a.oak z Q r v = Gauge.map Q.incl.mf (Gauge.map MF.of (a.beam z r v)) := by
  rw [oak, seaPlank, Gauge.portion_map]; rfl

lemma oak_clean (r v) : (a.oak z Q r v).Clean 0 := by
  rw [oak_eq]; exact (Gauge.clean_mf_of _).map _ Q.incl.mf_bound

lemma oak_field (r v) : a.oak z l.field.osc r v = Gauge.map MF.of (a.beam z r v) := by
  rw [oak_eq, Osc.Hom.incl_osc, Osc.Hom.mf_id]; rfl

lemma oak_map {Q Q' : Osc l.field} (f : Q.Hom Q') (r v) :
    Gauge.map f.mf (a.oak z Q r v) = a.oak z Q' r v := by
  rw [oak_eq, oak_eq, ← Gauge.map_comp_apply, ← Osc.Hom.mf_comp, Osc.Hom.comp_incl]

lemma feather_map {Q Q' : Osc l.field} (f : Q.Hom Q') :
    Units.map f.mf.toMonoidHom (Palm.feather Q).merZ = (Palm.feather Q').merZ := by
  rw [← Palm.tag_eq, ← Palm.tag_eq, f.mf_tag]

lemma feather_nat :
    ((Palm.feather Q).merZ.val : Q.MF) = p.val := by
  rw [Tag.merZ_val, Tag.mer]
  simp [Palm.feather]

abbrev spar (d : Fin S.n → ℤ) := ballast (Palm.feather Q).merZ d

lemma spar_map {Q Q' : Osc l.field} (f : Q.Hom Q') (d) :
    Gauge.map f.mf (spar Q d) = spar Q' d := by
  rw [spar, map_ballast, feather_map]

lemma spar_clean (d) : (spar Q d).Clean 0 := by
  rw [spar, ← Tag.of_z, ← map_ballast]
  exact Gauge.clean_mf_of _

lemma feather_z : (Palm.feather l.field.osc).z = Tori.pu := by
  apply Units.ext
  simp [Palm.feather, Tori.pu]

lemma spar_field (d) :
    spar l.field.osc d = Gauge.map MF.of (ballast Tori.pu d) := by
  rw [← feather_z (l := l), map_ballast, Tag.of_z]

abbrev plank0 (r : l.Tack) (v : a.profile.Vertex) := spar Q (a.spot v r.e)

lemma plank0_beat {s} (h : Clear z s) (r v) :
    (a.plank0 Q r v).Beat (a.oak z Q r v) s := by
  rw [plank0, ← spar_map Q.incl, spar_field, oak_eq]
  exact (Gauge.beat_of_congr (a.beam_congr z h r v).symm).map _ Q.incl.mf_bound

lemma plank0_beat_inv {s} (h : Clear z s) (r v) :
    Gauge.Beat (a.plank0 Q r v)⁻¹ (a.oak z Q r v)⁻¹ s := by
  rw [plank0, ← spar_map Q.incl, spar_field, oak_eq, ← map_inv, ← map_inv,
    ← map_inv, ← map_inv]
  exact (Gauge.beat_of_congr (a.beam_congr z h r v).symm.inv).map _ Q.incl.mf_bound

variable {Q}

lemma inc_map {Q' : Osc l.field} (f : Q.Hom Q') {n : ℕ} {E : Type} (g : Gauge n E Q.WB) :
    Gauge.map f.mf (inc Q g) = inc Q' (Gauge.map f.wb g) := by
  ext; exact f.mf_algebraMap _

lemma inc_clean {n : ℕ} {E : Type} {g : Gauge n E Q.WB} {d}
    (h : g.Clean d) : (inc Q g).Clean d := (Gauge.clean_ofWB_iff _ _).mpr h

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
