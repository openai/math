module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Coupon

/-!
# Evaluations for a role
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

structure Audio (f : Fleet R p) (C : I → Ac.{0}) [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    (P : Reserve) (v : Viewport U) where
  q : ∀ i, Vocalist R p (C i)
  has (i) : f.has (q i).vox
  rank (i) : (q i).vox.RankLaw

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

abbrev Audio.vox (b : Audio f C P v) (i) := (b.q i).vox

namespace Role

variable (X : Role U r) (b : Audio f C P v)

/-- Capsule taking score increments. -/
def play (s : Tint) : Capsule C X.sites :=
  X.d.capsule (r.tip (-s)) b.vox (f.gears S.chassis) P X.A X.t

def real : Capsule C X.sites :=
  X.d.capsule r b.vox (f.gears S.chassis) P X.A X.t

def aerial : Aerial C :=
  ⟨(X.real b).bundle, (X.real b).unit, (X.real b).unit_pos⟩

lemma play_valid (s : Tint) : (X.play b s).Valid U :=
  X.d.capsule_valid _ _ _ _ _ _ (X.valid.tip _) b.rank

lemma valid_real : (X.real b).Valid U :=
  X.d.capsule_valid _ _ _ _ _ _ X.valid b.rank

def sales (s : Tint) : SaleBook ((X.aerial b).sound v) ((X.aerial b).bus v) X.sites :=
  (X.play b s).book (X.play_valid b s) v

lemma play_zero : X.play b 0 = X.real b := by
  suffices ∀ (r' : Station I l y) (e : r' = r),
        HEq (X.d.capsule r' b.vox (f.gears S.chassis) P X.A X.t) (X.real b) from
    eq_of_heq (this (r.tip (-0)) (by rw [neg_zero, Station.tip_zero]))
  rintro r' rfl
  rfl

lemma sales_zero : X.sales b 0 = (X.real b).book (X.valid_real b) v := by
  suffices ∀ (c d : Capsule C X.sites), c = d → ∀ hc hd, HEq (c.book hc v) (d.book hd v) from
    eq_of_heq (this _ _ (X.play_zero b) _ _)
  rintro _ _ rfl hc hd
  rfl

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
