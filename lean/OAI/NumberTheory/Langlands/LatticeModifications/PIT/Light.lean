module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.Serre.Desc
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain

/-!
# Light paths

Embedding the measured limit of the short hearts into the through-fog
category. Also applies to the uncut hearts when the depth is zero
and the factor one.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Ac Topology ENNReal

variable {I : Type}

/-- Model of the family of short hearts. -/
structure LightPath (p : I → Film) (H : I → Heart) where
  inc (i : I) : AF (H i).C (p i).C
  sat (i : I) : (inc i).SaturatedEmbedding
  cost (i : I) (X : (H i).C) : (p i).ν (inc i X) = len (H i).C X
  clear (i : I) (X : (H i).C) : (p i).Clear (inc i X)
  lift (i : I) (X : (p i).C) : (p i).Clear X → ∃ Y, Nonempty (IsoA (inc i Y) X)

theorem Film.incl_sat (p : Film) : p.incl.SaturatedEmbedding := by
  apply AF.SaturatedEmbedding.of_closed_sub
    p.clear.incl_exact p.clear.incl_full p.clear.incl_faithful
  intro X Y f h
  exact ⟨⟨Y, Film.Clear.sub X.2 h⟩, ⟨.refl Y⟩⟩

@[instance_reducible]
def amberPath (p : I → Film) : LightPath p (fun i => (p i).Short) where
  inc i := (p i).incl
  sat i := (p i).incl_sat
  cost i X := (p i).cost_clear X.2
  clear _ X := X.2
  lift _ X h := ⟨⟨X, h⟩, ⟨.refl _⟩⟩

@[instance_reducible]
def clearPath (p : I → Film) (clear : ∀ i X, (p i).Clear X)
    (fac : ∀ i, (p i).factor = 1) :
    LightPath p (fun i => (p i).H) where
  inc _ := AF.id _
  sat _ := ⟨.id _, by intro; intros; assumption,
    fun _ S => ⟨S, S.range_incl⟩⟩
  cost i X := ((p i).cost_clear (clear i X)).trans (by rw [fac, one_mul])
  clear := clear
  lift _ X _ := ⟨X, ⟨.refl _⟩⟩

theorem Fog.skim_isIso [Serre.Available.{0}] (g : Fog I) (X : ∀ i, g.C i)
    (h : g.depth (g.fuse.obj X) = 0) :
    (g.fuse.map (fun i => ((g.p i).depth (X i)).range.proj)).IsIso := by
  rw [Mor.isIso_iff, Mor.monic_iff_ker, ← Fuse.cut_ker]
  simp only [Sb.ker_proj, Fuse.cut_range, ← g.depth_obj X, h, Mor.range_zero]
  exact ⟨trivial, g.map_epic (Eventually.of_forall fun _ => Sb.proj_epic _)⟩

abbrev tray (U : UFrame I) (H : I → Heart) := U.ranked (fun i => (H i).C)

namespace LightPath

variable {p : I → Film} {H : I → Heart} (L : LightPath p H)
variable (U : UFrame I) [Serre.Available.{0}]

theorem ν_obj (X : ∀ i, (H i).C) :
    (haze U p).ν ((haze U p).fuse.obj fun i => L.inc i (X i)) =
      (tray U H).mass X :=
  tendsto_nhds_unique (haze.tendsto ..)
    (((tray U H).tendsto_mass X).congr fun i =>
      congrArg ENNReal.ofReal (L.cost i (X i)).symm)

theorem finite_obj_iff (X : ∀ i, (H i).C) :
    (haze U p).Finite ((haze U p).fuse.obj fun i => L.inc i (X i)) ↔
      (tray U H).ok X := by
  rw [Fog.Finite, L.ν_obj]
  exact (U.ranked_ok_iff ..).symm

@[instance_reducible]
def raw : AF (tray U H).Seq (haze U p).world :=
  (tray U H).full.incl.seq ((AF.piMap L.inc).seq (haze U p).F)

theorem raw_exact : (L.raw U).Exact :=
  (tray U H).full.incl_exact.seq
    ((AF.piMap_exact fun i => (L.sat i).exact).seq (haze U p).exact)

theorem inverts : (L.raw U).Inverts (tray U H).negligible.Weak := by
  apply Serre.inverts (L.raw_exact U)
  intro X h
  rw [← Fog.ν_eq_zero]
  exact (L.ν_obj U X.1).trans h

@[instance_reducible]
def beam : AF (glass U H).C (haze U p).world :=
  (tray U H).quo.desc _ (L.inverts U)

theorem beam_exact : (L.beam U).Exact :=
  (tray U H).quo.desc_exact _ _ (L.raw_exact U)

theorem ν_beam (X : (glass U H).C) :
    (haze U p).ν (L.beam U X) = ENNReal.ofReal (len (glass U H).C X) :=
  (L.ν_obj U ((tray U H).repr X).1).trans ((tray U H).ofReal_len X).symm

theorem finite_beam (X : (glass U H).C) : (haze U p).Finite (L.beam U X) := by
  rw [Fog.Finite, ν_beam]
  exact ENNReal.ofReal_ne_top

theorem beam_faithful : (L.beam U).Faithful := by
  rw [(L.beam_exact U).faithful_iff]
  intro X h
  have k := ((haze U p).ν_eq_zero _).mpr h
  rw [L.ν_beam, ENNReal.ofReal_eq_zero] at k
  exact len_faithful _ X (le_antisymm k ((len _).nonneg X))

theorem beam_obj (X : (tray U H).cat) :
    L.beam U X = (haze U p).fuse.obj (fun i => L.inc i (X.rep i)) := rfl

theorem beam_map (X Y : (tray U H).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (L.beam U).map ((tray U H).map X Y f) =
      (haze U p).fuse.map (fun i => (L.inc i).map (f i)) :=
  (tray U H).quo.desc_map _ _ ((tray U H).raw X Y f)

theorem beam_sub (X : (tray U H).cat) (S : ∀ i, Sb (X.rep i)) :
    (L.beam U).sub ((tray U H).sub X S) =
      (haze U p).fuse.cut (fun i => (L.inc i).sub (S i)) := by
  let T := (tray U H).rawSub X S
  let Y := (tray U H).q T.obj
  let f (i : I) : Mor (Y.rep i) (X.rep i) := ((tray U H).eval i).map T.incl
  have hf (i : I) : (f i).range = S i := (tray U H).eval_rawSub X S i
  change (L.beam U).sub ((tray U H).map Y X f).range = _
  rw [(L.beam_exact U).sub_range, beam_map, ← Fuse.cut_range]
  congr 1
  funext i
  rw [← (L.sat i).exact.sub_range, hf]

theorem beam_sat : (L.beam U).SaturatedEmbedding where
  exact := L.beam_exact U
  faithful := L.beam_faithful U
  sub_surj (X : (tray U H).cat) S := by
    obtain ⟨T,rfl⟩ := (haze U p).cut_surjective (fun i => L.inc i (X.rep i)) S
    choose R e using fun i => (L.sat i).sub_surj _ (T i)
    exact ⟨(tray U H).sub X R, (L.beam_sub U X R).trans (congrArg _ (funext e))⟩

theorem depth_beam (X : (tray U H).cat) :
    (haze U p).depth (L.beam U X) = 0 := by
  rw [beam_obj, Fog.depth_obj]
  exact (haze U p).map_eq_zero (Eventually.of_forall fun i => L.clear ..)

theorem exists_beam (X : (haze U p).world) (h : (haze U p).Finite X)
    (d : (haze U p).depth X = 0) :
    ∃ Y, Nonempty (IsoA (L.beam U Y) X) := by
  let g := haze U p
  let V := g.repr X
  let W i := (p i).incl ((p i).skim (V i))
  have c i : (p i).Clear (W i) := ((p i).skim _).2
  choose Y e using fun i => L.lift i (W i) (c i)
  let a : IsoA (g.fuse.obj fun i => L.inc i (Y i)) X :=
    (g.fuse.iso_obj_of_iso e).some.trans (g.skim_isIso V d).iso.symm
  exact ⟨(tray U H).obj Y ((L.finite_obj_iff U Y).mp (h.iso a.symm)), ⟨a⟩⟩

/-- Seam for a bounded family against its totalization in glass. -/
def joint (X : ∀ i, (H i).C) (x : (tray U H).ok X) :
    (haze U p).fuse.Seam (fun i => L.inc i (X i))
      (L.beam U ((tray U H).totalObj X)) :=
  ⟨(L.beam U).iso ((tray U H).totalIso X x).symm⟩

theorem joint_arrow (X Y : ∀ i, (H i).C) (x : (tray U H).ok X) (y : (tray U H).ok Y)
    (f : ∀ i, Mor (X i) (Y i)) :
    (L.joint U X x).Arrow (L.joint U Y y)
      (fun i => (L.inc i).map (f i)) ((L.beam U).map ((tray U H).totalMap X Y f)) := by
  have e := (tray U H).totalMap_hom X Y x y f
  -- use arrow iff inverse square
  have k := congrArg (L.beam U).map e
  rw [AF.map_seq, AF.map_seq, beam_map] at k
  rw [Fuse.Seam.Arrow, Fuse.Seam.map, ← Mor.seq_assoc, IsoA.seq_hom_eq_iff]
  exact k.symm

end LightPath

variable [Serre.Available.{0}] (U : UFrame I) (p : I → Film)

/-- Canonical embedding of amber. -/
abbrev light : AF (amber U p).C (haze U p).world :=
  (amberPath p).beam U

theorem light_sat : (light U p).SaturatedEmbedding :=
  (amberPath p).beam_sat U

theorem ν_light (X : (amber U p).C) :
    (haze U p).ν (light U p X) = ENNReal.ofReal (len (amber U p).C X) :=
  (amberPath p).ν_beam U X

theorem light_map (X Y : (resin U p).cat) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    (light U p).map ((resin U p).map X Y f) =
      (haze U p).fuse.map (fun i => (p i).incl.map (f i)) :=
  (amberPath p).beam_map U X Y f

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
