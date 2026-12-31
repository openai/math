module

public import OAI.NumberTheory.Langlands.Meter.LabelFresh
public import OAI.NumberTheory.Langlands.WireSys.Spectate
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Fresh labels and spectators

Labels broadcast after adding a spectator are fresh and universally separated,
provided the original system is independent.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y H : C}
  {A B : Type} [MeasurableSpace A] [MeasurableSpace B]

/-- Viewing a label with a spectator as an ordinary label. -/
abbrev unspectate {h : S.mass H = 1} (m : (S.spectate H h).Label X A) :
    S.Label (H ⊗ₒ X) A := m

variable (h : S.mass H = 1)

theorem unspectate_cyl (m : (S.spectate H h).Label X A) (Y : C) :
    (m.cyl Y).unspectate = m.unspectate.cyl12 Y :=
  Meter.ext fun _ _ ↦ rfl

theorem unspectate_lcyl (n : (S.spectate H h).Label Y B) (X : C) :
    (n.lcyl X).unspectate = n.unspectate.cyl13 X :=
  Meter.ext fun _ _ ↦ rfl

theorem unspectate_label (m : S.Label X A) :
    ((S.spectateEmb H h).label m).unspectate = m.lcyl H :=
  Meter.ext fun _ _ ↦ rfl

-- Broadcast marginals vs extra label = ordinary marginals moved via these three isos.
private abbrev swing (q : S.Label (X ⊗ₒ H ⊗ₒ Y) A) :
    S.Label (H ⊗ₒ X ⊗ₒ Y) A :=
  ((q.iso (tBraid ..)).iso (tAssoc ..)).iso ((IsoA.refl _).tensor (tBraid ..))


private theorem swing_cyl (m : S.Label X A) :
    (((S.spectateEmb H h).label m).cyl Y).unspectate = swing (m.cyl (H ⊗ₒ Y)) := by
  rw [unspectate_cyl, unspectate_label, cyl12_lcyl, swing, iso_braid_cyl,
    iso_assoc_lcyl, iso_lcyl, iso_braid_lcyl]

private theorem swing_lcyl (n : (S.spectate H h).Label Y B) :
    (n.lcyl X).unspectate = swing (n.unspectate.lcyl X) := by
  rw [unspectate_lcyl, swing, iso_braid_lcyl, cyl13_eq, cyl12_eq]

private theorem swing_prod {p : S.Label (X ⊗ₒ H ⊗ₒ Y) A}
    {q : S.Label (X ⊗ₒ H ⊗ₒ Y) B} (j : p.Joint q) :
    swing (p.prod q) = (swing p).prod (swing q) := by
  unfold swing iso
  rw [j.push_prod, (j.push _).push_prod, ((j.push _).push _).push_prod]

variable [S.Independent]

theorem openSep_spectate (m : S.Label X A) :
    ((S.spectateEmb H h).label m).OpenSep := by
  intro Y B _ n
  change ((((S.spectateEmb H h).label m).cyl Y).unspectate).Commute (n.lcyl X).unspectate
  rw [swing_cyl, swing_lcyl]
  exact (((m.commute_cyl_lcyl n.unspectate).push _).push _).push _


theorem fresh_spectate [S.Complete] [StandardBorelSpace A] (m : S.Label X A) :
    ((S.spectateEmb H h).label m).Fresh := by
  intro Y B _ _ n _ _
  have j := (m.commute_cyl_lcyl n.unspectate).joint
  change ((((S.spectateEmb H h).label m).cyl Y).unspectate.prod
    (n.lcyl X).unspectate).law =
    ((S.spectateEmb H h).label m).unspectate.law.prod n.unspectate.law
  rw [swing_cyl, swing_lcyl, ← swing_prod j, unspectate_label, swing, iso_law,
    iso_law, iso_law, lcyl_law m (by rw [h]; norm_num)]
  exact law_pair_of_joint j

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {X Y Z : C}
  {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {m : S.Label X A} {n : S.Label Y B}

theorem iso_cyl' (m : S.Label X A) (e : IsoA X Z) (Y : C) :
    (m.cyl Y).iso (e.tensor (IsoA.refl Y)) = (m.iso e).cyl Y :=
  Meter.ext fun _ _ ↦ (S.ten.cyl_map Y e.hom _).symm

theorem iso_lcyl_refl (n : S.Label Y B) (e : IsoA X Z) :
    (n.lcyl X).iso (e.tensor (IsoA.refl Y)) = n.lcyl Z :=
  Meter.ext fun _ _ ↦ S.ten.lcyl_iso e _

theorem sep_iso_iff (e : IsoA X Z) :
    (m.iso e).Sep n ↔ m.Sep n := by
  rw [Sep, ← iso_cyl', ← iso_lcyl_refl n e]
  exact commute_push_iff (by simp)

theorem Fresh.iso [S.Complete] [StandardBorelSpace A] (fm : m.Fresh) (e : IsoA X Z) :
    (m.iso e).Fresh := by
  intro Y B _ _ n hy s
  rw [sep_iso_iff] at s
  rw [iso_law, ← fm hy s, Meter.pair, ← iso_cyl', ← iso_lcyl_refl n e]
  simp only [Meter.iso, ← s.joint.push_prod]
  exact iso_law _ _

end OAI.NumberTheory.Langlands.Meter
