module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Sextant
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Bounce

/-!
# Barrier payment for a crossing
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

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
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Plinth Station

variable {X : Role U r} {b : Audio f C P v}
  {G : N.Grille} {z : Dance S} {w : I → Dance S} {s : Tint} {j : ArchFiber S I}
  {B E H T : ℝ}

open Crystal
variable [Serre.Available.{u}]

omit [Serre.Available] [GenericKit] [VelocityKit] in
lemma solo_wing (hz : z ∈ N.cone) : solo k z ∈ wing N.stand.cone :=
  N.stand.goodCone.toWing (only_cone.mp hz)

abbrev mark (X : Role U r) (b : Audio f C P v) (N : Plinth r.v k) (s) (z) :=
  X.board b N.stand s (solo k z)

lemma mark_sold (hk : k ∈ X.A.slots) (g : X.Rich b N.stand) (hz : z ∈ N.cone) (s h) :
    X.Sold b s (N.jobs r X.A v.width z) h (X.mark b N s z h) := by
  have sold := g.sold (solo_wing hz) s h
  unfold Role.jobs at sold
  rw [stand_jobs _ _ _ hk] at sold
  exact sold

variable [U.CI]

lemma snug_mark (hk : k ∈ X.A.slots) (g : X.Rich b N.stand) (hz : z ∈ N.cone) (s h) :
    ∃ x, ((X.aerial b).sound v).Shows x (X.mark b N s z h) ∧
      X.snug b s x (N.jobs r X.A v.width z) h := by
  have e := snug_for g (solo_wing hz) s h
  unfold Role.jobs at e
  rw [stand_jobs _ _ _ hk] at e
  exact e

lemma snug_marks (hk : k ∈ X.A.slots) (g : X.Rich b N.stand)
    {W : (X.aerial b).Pic v}
    {S' : Set (Dance S × ℝ)} (hs : S'.Finite)
    (hw : ∀ m ∈ S', m.1 ∈ N.cone ∧ X.mark b N s m.1 m.2 ≤ W) :
    ∃ x, ((X.aerial b).sound v).Shows x W ∧
      ∀ m ∈ S', X.snug b s x (N.jobs r X.A v.width m.1) m.2 := by
  induction S', hs using Set.Finite.induction_on with
  | empty =>
      exact (((X.aerial b).sound v).exists_shows W).imp fun _ h => ⟨h, by simp⟩
  | @insert m S _ _ ih =>
      obtain ⟨hm, em⟩ := hw m (.inl rfl)
      obtain ⟨x, ex, px⟩ := snug_mark hk g hm s m.2
      obtain ⟨u, eu, pu⟩ := ih (fun i hi => hw i (.inr hi))
      refine ⟨x ⊔ u, (sup_eq_right.mpr em) ▸ (ex.sup eu), ?_⟩
      rintro i (rfl | hi)
      · exact snug_up b s px (.of_forall fun _ => le_sup_left)
      · exact snug_up b s (pu i hi) (.of_forall fun _ => le_sup_right)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

lemma Flares.ascend {η} {c : Course (Ax S) η B T H E} {x : (X.aerial b).Frames v}
    {q W : (X.aerial b).Pic v}
    (live : Live f U N v.width z η G) (hw : ∀ᶠ i in U.f, w i ∈ N.cone)
    (ok : S.OkLie) (visit : X.Visit N) (g : X.Rich b N.stand)
    (hx : Flares c G w s x) (ex : ((X.aerial b).sound v).Shows x q)
    (base : X.mark b N s z B ≤ W)
    (up : ∀ i, X.mark b N s (rise z η i) (c.above i) ≤ W)
    (lo : X.mark b N s (dip z η) c.below ≤ W) :
    X.mark b N s z c.rises ≤ lower (H-T) q ⊔ W := by
  obtain ⟨u, eu, pu⟩ := snug_marks (s := s) (W := W) visit.mem g
    (((Set.finite_range fun i => (rise z η i, c.above i)).insert
      (dip z η, c.below)).insert (z, B)) (by
        rintro _ (rfl | rfl | ⟨i, rfl⟩)
        · exact ⟨live.rise.center, base⟩
        · exact ⟨live.rise.lower, lo⟩
        · exact ⟨live.rise.upper i, up i⟩)
  have h := hx.advance live hw ok visit (pu (z, B) (.inl rfl))
    (fun i => pu (rise z η i, c.above i) (.inr (.inr ⟨i, rfl⟩)))
    (pu (dip z η, c.below) (.inr (.inl rfl)))
  exact (mark_sold visit.mem g live.rise.center s _).le
    (Capsule.Snug.paid h _ ((ex.lower _).sup eu))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
