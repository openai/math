module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rally
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Stem

/-!
# Torque criterion

Capturing ordinary offers on a mission with limiting nest halo.
This constraint on the limiting tags applies even within (late) years.
The label menus are year-wise, **before** the lag.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {I : Type} {T : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {n : l.Nest}

namespace Mission.Run

variable (r : Run T o l (fun _ => n.shape))

abbrev stemCut (h : n.Ready) (w : I → Sigils) (s : I → S.Stem) : r.Actual w :=
  fun j => o.vox.rect (r.site j) (w j.1) (n.cm h _ (w j.1).forget.slots (s j.1))

lemma stemCut_mem (h : n.Ready) (w : I → Sigils) (s : I → S.Stem)
    {U : UFrame I} {K : Set S.Dot} (c : IsCompact K)
    (e : ∀ᶠ i in U.f, (s i).d ∈ K ∧ (w i).Admissible S (s i).offset) :
    ∃ m, ∀ᶠ j in (r.during U).f,
      r.stemCut h w s j ∈ Terrain.rects o (r.site j) (w j.1) m := by
  obtain ⟨m,t⟩ := n.cm_tier h c
  exact ⟨m,((r.down U).tendsto.eventually e).mono fun j g =>
    ⟨n.cm h _ _ (s j.1),⟨t _ _ _ g.1,g.2⟩,rfl⟩⟩

def ReadsStems (h : n.Ready) (U : UFrame I) (P : Set S.Dot → I → S.Dot → Prop)
    {w : I → Sigils} (q : r.Actual w) : Prop :=
  ∀ K L : Set S.Dot, IsCompact K → IsCompact L →
    ∀ s : I → S.Stem,
    (∀ᶠ i in U.f, (s i).d ∈ K ∧ (w i).Admissible S (s i).offset ∧ P L i (s i).d) →
    r.Leans U (r.stemCut h w s) q

end Mission.Run

def Outpost.Torque (o : Outpost B) (l : S.Scope o.p) : Prop :=
  ∀ {I : Type} {T : I → WireSys B.N} {n : l.Nest} (h : n.Ready)
    {U : UFrame I} {r : Mission.Run T o l (fun _ => n.shape)}
    {t : Terrain l (fun _ => n.shape)} {A : Badges} {z} {j : ℕ},
    Terrain.Climate (r.during U) A.face r.site t →
    Terrain.On U A.face A z →
    A.slots = {j} →
    n.Halo (t.venue.tag j) →
    (∀ᶠ i in U.f, Venue.Limit (r i).U A.slots
      (fun k => ((r i).terrain k).venue) t.venue) →
    ∀ {P}, l.Ambit U.f P → ∀ {q : r.Actual (fun i => A.withZoom (z i))},
    r.ReadsStems h U P q → r.Holds U q

end OAI.NumberTheory.Langlands.LatticeModifications
