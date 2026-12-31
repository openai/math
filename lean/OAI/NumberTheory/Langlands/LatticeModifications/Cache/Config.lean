module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.ResizeLow

/-!
# Cache configuration

We operate with two workspaces, the X workspace smaller than
the Y workspace. Parameterized by the year; no assumption of a
constant store.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache

open ArithmeticShtukas.Galley Emission Filter

variable {S : Store.{0}}

/--
On a single store: in addition to ordinary layout validity,
inside the Y seed bank we reserve both X banks and two more banks:
* `gap` permits sliding on Y, keeping both X banks free;
* `gapX` permits sliding on X while Y slides in `gap`.

X can absorb `gap` without losing layout validity.
-/
structure TwinRoom (A B : Layout S) (gap gapX : S.Region) : Prop where
  x : A.Valid
  y : B.Valid
  bank : S.Bank gap
  bankX : S.Bank gapX
  seed_le : A.regionSeed ≤ B.regionSeed
  test_le : A.regionTest ≤ B.regionSeed
  gap_le : gap ≤ B.regionSeed
  gapX_le : gapX ≤ B.regionSeed
  seed_gap : Disjoint A.regionSeed gap
  test_gap : Disjoint A.regionTest gap
  seed_gapX : Disjoint A.regionSeed gapX
  test_gapX : Disjoint A.regionTest gapX
  disjoint : Disjoint gap gapX

abbrev larger (A : Layout S) (gap : S.Region) : Layout S :=
  { A with regionSeed := A.regionSeed ⊔ gap }


variable {A B : Layout S} {gap gapX : S.Region}

lemma TwinRoom.z_seed (h : TwinRoom A B gap gapX) :
    (larger A gap).regionSeed ≤ B.regionSeed :=
  sup_le h.seed_le h.gap_le

lemma TwinRoom.z_gapX (h : TwinRoom A B gap gapX) :
    Disjoint (larger A gap).regionSeed gapX :=
  h.seed_gapX.sup_left h.disjoint

lemma TwinRoom.z (h : TwinRoom A B gap gapX) : (larger A gap).Valid where
  rolesSeed := h.x.rolesSeed
  rolesTest := h.x.rolesTest
  roles_disjoint := h.x.roles_disjoint
  roles_room := h.x.roles_room
  regionSeed := h.x.regionSeed.mono le_sup_left
  regionTest := h.x.regionTest
  region_disjoint := h.x.region_disjoint.sup_left h.test_gap.symm
  region_room := h.bankX.mono
    (le_compl_iff_disjoint_right.mpr (h.z_gapX.sup_left h.test_gapX).symm)

variable {K : Ac.{0}} [Tensor K] {I : Type} {T : Theme I}

/-- Two layouts and gap banks, year-by-year. -/
structure Config (x : Years K T) where
  A : x.Layouts
  B : x.Layouts
  gap : ∀ i, (x i).bench.S.Region
  gapX : ∀ i, (x i).bench.S.Region

namespace Config
variable {x : Years K T} (h : Config x)

abbrev C : x.Layouts := fun i => larger (h.A i) (h.gap i)

abbrev ex := x.resize h.A
abbrev ey := x.resize h.B
abbrev ez := x.resize h.C

/-- Eligibility in a frame. -/
def Valid (U : UFrame I) : Prop :=
  ∀ᶠ i in U.f, TwinRoom (h.A i) (h.B i) (h.gap i) (h.gapX i)


variable {h} {U : UFrame I}

lemma Valid.xok (v : h.Valid U) : ∀ᶠ i in U.f, (h.A i).Valid := v.mono fun _ d => d.x
lemma Valid.yok (v : h.Valid U) : ∀ᶠ i in U.f, (h.B i).Valid := v.mono fun _ d => d.y
lemma Valid.zok (v : h.Valid U) : ∀ᶠ i in U.f, (h.C i).Valid := v.mono fun _ d => d.z

end Config

end OAI.NumberTheory.Langlands.LatticeModifications.Cache
