module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cashier

/-!
# Cash face value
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
  {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open scoped Classical Ac
open Depths Role Crystal

variable {N : Stand r.v Z} {h : Theater N v}
  {X : Role U r} {b : Audio f C P v}
  {D : Program} {c : Cast Z}

open Chorale

variable {d : Day Z (Ax S)}

variable {o : h.Staff} {T : X.Tickets b h.Seat}

/-- A booked/headlining role, including currency comparison. -/
structure Headliner (d : Day Z (Ax S)) (c : Cast Z) (o : h.Staff)
    (T : X.Tickets b h.Seat) : Prop extends Spoken d.book c o T where
  site : d.Site h
  par : Par U (X.buck b) (X.nominal b c)
  size : X.A.card ≤ d.maxCards

lemma Spoken.bill [U.CI] (pier : Pier.{u} f l)
    (site : d.Site h) (nz : Z.Nonempty)
    (sp : Spoken d.book c o T)
    (size : X.A.card ≤ d.maxCards) :
    Headliner d c o T :=
  ⟨sp, site, sp.dress.par pier nz, size⟩

omit [GenericKit] [VelocityKit] [Serre.Available] in
lemma Casts.tuned (casts : X.Casts c) : Tuned X.factor c.tint where
  zero := voice_zero _
  mono := voice_mono _ _
  rate s := by
    let L := Finset.univ.map c.embed
    have eq : ∑ a ∈ X.A, c.tint s a = ∑ k, s k := calc
      _ = ∑ a ∈ L, c.tint s a := by
        symm
        apply Finset.sum_subset
        · intro a ma
          obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp ma
          exact casts.mem k
        · intro a _ ha
          have : a ∉ Set.range c.embed := by
            rintro ⟨k, rfl⟩
            exact ha (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          exact voice_else _ _ _ this
      _ = _ := by simp [L, Cast.tint]
    rw [factor, eq, ← Finset.sum_neg_distrib, Real.exp_sum]
    rfl

def premium (X : Role U r) (b : Audio f C P v) (d : Day Z (Ax S)) (i) :=
  X.buck b i * d.α ^ X.A.card

omit [Serre.Available] in
lemma premium_pos (i) : 0 < X.premium b d i :=
  mul_pos (buck_pos ..) (pow_pos d.ap _)

namespace Headliner

variable (star : Headliner d c o T)
include star

lemma admitted : h.Admits c := h.admits star.inside star.dress

lemma face (i t) :
    X.face b d.book.pad i (c.tint t) = X.premium b d i * Singer.decay t := by
  rw [face_eq, price, star.dress.casts.tuned.rate, ← mul_assoc]
  rfl

lemma allowance {coin} (ok : Par U (X.buck b) coin) (n) (small : n ≤ Z.card) :
    ∀ᶠ i in U.f, X.premium b d i * d.α^n ≤ coin i * (1+d.Q.ε) := by
  filter_upwards [ok.discount d.expand] with i hi
  calc
    _ = X.buck b i * (d.α^(X.A.card+n)) := by rw [premium, pow_add, mul_assoc]
    _ ≤ (d.α * coin i) * _ :=
          mul_le_mul_of_nonneg_right hi (pow_pos d.ap _).le
    _ = coin i * d.α^(X.A.card+n+1) := by rw [pow_succ']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (d.spend _ (by have := star.size; omega)) (ok.right i).le

lemma covers {coin} (ok : Par U (X.buck b) coin) :
    ∀ᶠ i in U.f, X.premium b d i ≤ coin i * (1+d.Q.ε) := by
  simpa using star.allowance ok 0 (Nat.zero_le _)

end Headliner

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
