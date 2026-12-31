module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier.Broad

/-!
# The radio law at a pier
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

/-- Evaluation room. -/
structure Loft (f : Fleet R p) : Prop where
  rig : f.Rigorous
  rank {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]
    {D : Vox R p C} : f.has D → D.RankLaw

def Loft.audio (w : Loft f) (P) (v : Viewport U)
    {q : ∀ i, Vocalist R p (C i)} (h : ∀ i, f.Member (q i)) : Audio f C P v where
  q := q
  has i := (h i).has
  rank i := w.rank (h i).has

namespace Role
open Crystal Capsule

lemma Anthems.radio {X : Role U r} {B : Stand r.v Z} (a : X.Anthems f P v B)
    {z} (hz : z ∈ Crystal.wing B.cone) (h) :
    ∃ tests : Set (Set (Σ i, X.sites i)),
      tests.Countable ∧ (∀ t ∈ tests, t ⊆ X.jobs v B z) ∧
      ∀ q : Channel f P v, ((X.real q.b).book (X.valid_real q.b) v).book.Broadcasts
        (X.jobs v B z) h tests := by
  rcases le_or_gt h 0 with hn|hp
  · exact ⟨∅, Set.countable_empty, fun _ m => m.elim, fun _ =>
      ⟨fun _ m => m.elim, fun _ _ => OrderSheet.clear_free hn⟩⟩
  obtain ⟨p, pc, px⟩ := a.wing hz h hp
  refine ⟨_, pc.image (cutList (X.jobs v B z)), ?_, fun q => ?_⟩
  · rintro _ ⟨_, _, rfl⟩
    exact fun _ g => g.1
  rw [← X.sales_zero q.b]
  exact (px q).broadcasts ((a.ready q).rich.sold hz 0 h).covers

end Role

lemma Pier.radio [HasStucco.{u} S] (pier : Pier.{u} f l) (loft : Loft f) :
    f.Radio.{u} l := by
  intro I U _ y r P v A Z B z _ valid good staff hz h
  obtain ⟨t, c, sub, heard⟩ := (pier.anthems P v (X := Role.plain valid)
      (N := B) ⟨Role.plain_active _, good, staff⟩).radio hz h
  refine ⟨t, c, sub, ?_⟩
  intro C _ _ _ _ _ _ _ _ _ _ D hD
  choose q hq eq using fun i => loft.rig.member (hD i)
  cases funext eq
  exact fun _ => heard { C := C, b := loft.audio P v hq }

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
