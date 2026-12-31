module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Retune.Jingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Chiming
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reel

/-!
# Empty role probes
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

variable {X : Role U r} (e : X.A.slots = ∅)

omit [GenericKit] [VelocityKit] [Serre.Available] in
include e in
lemma nilA : X.A = ∅ := by simpa [Badges.slots] using e

omit [GenericKit] [VelocityKit] [Serre.Available] in
include e in
lemma nilTape : X.t = [] := by
  cases h : X.t with
  | nil => rfl
  | cons a _ => exact False.elim ((Finset.notMem_empty _) (e.le a.2))

def nilList (e : X.A.slots = ∅) (i) : Finset (X.sites i) :=
  {⟨fun j => False.elim ((Finset.notMem_empty _) (e.le j.2)), 1⟩}

variable (b : Audio f C P v) (N : Stand r.v ∅) (s : Tint)

omit [Serre.Available] in
include e in
lemma nilRank (i x) : rk ((X.play b s).cut i x) = 1 := by
  have : IsEmpty (X.d.thread (r.tip (-s)) P X.A X.t i) := by
    constructor
    rintro (u|u)
    · simpa [nilTape e] using u.isLt
    · exact (Finset.notMem_empty _) ((nilA e).le u.1.2)
  exact (X.d.cut_prod (r.tip (-s)) P X.A X.t i (b.rank i) x).trans (Finset.prod_of_isEmpty _)

omit [Serre.Available] in
include e in
lemma nilUnit (i) : (X.play b s).unit i = 1 := by
  simp [play, Drum.capsule, nilTape e, Drum.stretch_zero, Station.capsule, Reserve.unit,
    Reserve.mass, Badges.mass, Badges.unit, nilA e, Badges.slots]

lemma nilTone (z h) :
    let a := X.board b N s z h
    X.Sold b s (X.jobs v N z) h a ∧
    (X.play b s).Quote v (X.jobs v N z) h a (nilList e) ∧ rk a = max h 0 := by
  have ok : (X.play b s).ListOK U (X.jobs v N z) (nilList e) := by
    refine ⟨(X.play_valid b s).mass_le.imp (fun _ h => by simpa [nilList] using h),
      .of_forall fun i x _ => ⟨fun _ h => False.elim
        ((Finset.notMem_empty _) ((nilA e).le h)), fun j => False.elim ((Finset.notMem_empty _) j.2)⟩⟩
  obtain ⟨a, q⟩ := ok.quote (X.play_valid b s) v h
  have sold : X.Sold b s (X.jobs v N z) h a := by
    refine Capsule.Supplied.sold (Capsule.Snug.paid ?_ _ q.shows) (fun ε he =>
      ⟨_, _, q, by simpa⟩)
    intro ε he
    refine .of_forall fun i x _ => ?_
    rw [gap_eq_zero.mpr ?_]
    · exact mul_nonneg he.le (mul_nonneg (v.width_pos i).le ((X.play b s).mass_pos i).le)
    · rw [Capsule.trays, nilList, Finset.sup_singleton]
      exact le_of_eq (Retune.ring ⟨fun j =>
        False.elim ((Finset.notMem_empty _) (e.le j.2)),
        fun _ h => False.elim ((Finset.notMem_empty _) ((nilA e).le h))⟩ _ _ _)
  have eq : X.board b N s z h = a := Surface.Forms.env sold
  dsimp only; rw [eq]
  refine ⟨sold, q, tendsto_nhds_unique q.shows.tendsto
    (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [v.wide h] with i hi
  rw [Capsule.trays, nilList, Finset.sup_singleton, Capsule.item, rk_genTail_of_le hi,
    nilRank e, mul_one]
  change _ = _ / (v.width i * (X.play b s).unit i)
  rw [nilUnit e, mul_one, eq_div_iff (v.width_pos i).ne', mul_comm _ (v.width i),
    mul_max_of_nonneg _ _ (v.width_pos i).le, mul_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
