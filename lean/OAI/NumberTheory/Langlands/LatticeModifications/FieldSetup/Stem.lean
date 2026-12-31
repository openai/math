module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Nest
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier

/-!
# CM stem

Test data persistent before angles; gives poses at any tags.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open MGL Tori Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

abbrev Dot := AutoSpace S.n F

structure Stem where
  d : S.Dot
  aux : Stave S.aux ℤ
  offset : Badge → Offset S.n F

namespace Scope

variable {S} {p : Nat.Primes} {l : S.Scope p}

variable {n : l.Nest}

abbrev Nest.cm (h : n.Ready) (v : Venue l (fun _ => n.shape)) (Z : Finset ℕ)
    (s : S.Stem) : v.Pose Z :=
  ⟨fun z => n.pose h (v.tag z) s.aux s.d, s.offset⟩

lemma Nest.cm_tier (h : n.Ready) {K : Set S.Dot} (hK : IsCompact K) :
    ∃ k, ∀ v Z s, s.d ∈ K → (n.cm h v Z s).Tier k := by
  obtain ⟨a,ha⟩ := n.bound h
  obtain ⟨b,hb⟩ := S.levels.exists_superset_of_isCompact hK
  refine ⟨max a b,fun _ _ _ e _ => ⟨S.levels.subset (le_max_right _ _) (hb e),fun _ => ?_⟩⟩
  exact (ha ..).weaken (by exact_mod_cast le_max_left ..)

variable (l) {I : Type}

/-- Menus dense on compact tiers, up to arbitrarily small remarking. -/
def Ambit (u : Filter I) (P : Set S.Dot → I → S.Dot → Prop) : Prop :=
  ∀ K : Set S.Dot, IsCompact K →
    ∃ L, IsCompact L ∧ ∀ᶠ i in u, ∀ d ∈ K, ∀ U ∈ 𝓝 (1 : l.J),
      ∃ j ∈ U, ∃ v, P L i (l.view d (1,j,v))

lemma ambit_true (u : Filter I) : l.Ambit u (fun _ _ _ => True) :=
  fun _ e => ⟨_,e,Eventually.of_forall fun _ _ _ _ h =>
    ⟨_,mem_of_mem_nhds h,1,trivial⟩⟩
