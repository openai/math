module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Dusk
public import OAI.NumberTheory.Langlands.LatticeModifications.Skyline
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.MotionArtin
public import OAI.NumberTheory.Langlands.Absorption
import OAI.NumberTheory.Langlands.Donor.CycloPolicy

/-!
# Dusk donors, scopes and levels

`gal` is exactly the Artin lock of the splitter. `level` is the
policy subtotal for `ban`. Intended: Near horizontal cabinet
at `gal`, backed by forecasts using `level`. Use every entry
simultaneously; the locks don't vary with roster.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

theorem exists_ban (S : FieldSetup F) :
    ∃ b : Finset Nat.Primes, ∀ p, p ∉ b ↔ PrimeOK F S.E S.conductor p := by
  classical
  obtain ⟨M, h⟩ := S.skyline_ok
  refine ⟨((Finset.Iic M).subtype Nat.Prime).filter (fun p => ¬ PrimeOK F S.E S.conductor p), ?_⟩
  intro p
  constructor
  · intro hp
    by_cases hl : p.val ≤ M
    · by_contra bad
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_subtype.mpr (Finset.mem_Iic.mpr hl), bad⟩)
    · exact (h p (lt_of_not_ge hl)).2
  · intro hp hm
    exact (Finset.mem_filter.mp hm).2 hp

def ban (S : FieldSetup F) : Finset Nat.Primes := (exists_ban S).choose

lemma notMem_ban_iff (p) : p ∉ ban S ↔ PrimeOK F S.E S.conductor p :=
  (exists_ban S).choose_spec p

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
variable (W : Palace S) (T : Tower W.B)

/-- A donor we can use both for forecast and in the era. -/
structure Entry where
  donor : Donor T.K
  opens : Nonempty (S.Scope donor.p)
  strong : S.Strong donor.p

/-- All evaluations are reached. (`embed` in the motion type is
a dummy; use `Entry.l` for geometry.) -/
abbrev enter [Absorption T.K] (p : Nat.Primes) (e : (W.B.prime p).Eval)
    (h : Nonempty (S.Scope p)) (hs : S.Strong p) : Entry W T :=
  ⟨MotionEval.donor e, h, hs⟩

namespace Entry
variable {W T} (d : Entry W T)

abbrev o := W.o d.donor.p d.donor.eval

abbrev l := W.skylineScope _ d.donor.eval d.opens

lemma ok : PrimeOK F S.E S.conductor d.donor.p :=
  ⟨d.l.large, d.l.level, d.l.discF, d.l.discE⟩

lemma good : W.good d.o d.l := W.good_o _ _ d.strong d.l

lemma eligible : d.donor.p ∉ ban S := (notMem_ban_iff _).mpr d.ok

end Entry

lemma ker_eq :
    (GalCompact.artin T.K S.split).toMonoidHom.ker =
    (KF T.K S.split.base).toSubgroup := by
  ext x
  change S.split.proj (GalCompact.gal T.K x) = 1 ↔ x ∈ KF T.K S.split.base
  rw [mem_KF, S.split.proj_eq_one]
  rfl

def gal : T.Lock where
  H := (KF T.K S.split.base).toSubgroup
  normal := by rw [← ker_eq W T]; infer_instance
  closed := (KF T.K S.split.base).isClosed

lemma gal_open : IsOpen ((gal W T).H : Set T.K) :=
  (KF T.K S.split.base).isOpen

variable [LevelPolicy T.K]

abbrev level := T.levelLock (ban S)

variable {W T}

lemma Entry.small (d : Entry W T) :
    d.donor.good ≤ (level W T).H :=
  d.donor.good_le_policyLevel d.eligible

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
