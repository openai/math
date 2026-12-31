module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Board
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Chimes

/-!
# Slot radio estimates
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
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {f : Fleet R p} {P : Reserve} {v : Viewport U} [Serre.Available.{u}]

open Crystal

structure Channel (f : Fleet R p) (P : Reserve) (v : Viewport U) where
  C : I → Ac.{0}
  [i0 : ∀ i, Abel (C i)]
  [i1 : ∀ i, TauDepth (C i)]
  [i2 : ∀ i, Measured (C i)]
  [i3 : ∀ i, LengthComplete (C i)]
  [i4 : ∀ i, LocalCore (C i)]
  [i5 : ∀ i, SemTensor (C i)]
  [i6 : ∀ i, TailTensor (C i)]
  [i7 : ∀ i, StarTensor (C i)]
  [i8 : ∀ i, WindowTensor (C i)]
  [i9 : ∀ i, Subsingleton (Eval (C i))]
  b : Audio f C P v

namespace Channel
attribute [instance] i0 i1 i2 i3 i4 i5 i6 i7 i8 i9
end Channel

namespace Role

variable (X : Role U r) (f : Fleet R p) (P : Reserve) (v : Viewport U)
  (N : Stand r.v Z)

def Rings (z : S.Pegboard Z → ℝ) :=
  ∀ h : ℝ, 0 < h → ∃ p : Capsule.Plugs X.sites, p.Countable ∧ ∀ q : Channel f P v,
    (X.play q.b 0).Chimes v (X.jobs v N z) h p (X.board q.b N 0 z h)

structure Anthems : Prop where
  ready (q : Channel f P v) : X.Ready q.b N
  ring : ∀ z ∈ N.cone, X.Rings f P v N z

variable {X f P v N}

lemma Anthems.wing {z} (a : X.Anthems f P v N) (hz : z ∈ wing N.cone) :
    X.Rings f P v N z := by
  intro h hp
  obtain ⟨t, -, ht, lt⟩ := exists_seq_strictMono_tendsto' (show (0 : ℝ) < 1 from one_pos)
  choose y hy e e' using fun n => N.goodCone.between hz (inv_pos.mpr (ht n).1)
    (show 1 < (t n)⁻¹ from (one_lt_inv₀ (ht n).1).mpr (ht n).2)
  simp only [one_smul] at e
  choose p c r using fun n => a.ring _ (hy n) h hp
  refine ⟨_, Set.countable_iUnion c, fun q => Capsule.Chimes.union
    (fun n => (r n q).expand (N.jobs_anti _ _ (fun i => (v.width_pos i).le) (e n))) ?_⟩
  let d := (a.ready q).outline 0
  have l : Tendsto (fun n => gap (X.board q.b N 0 z (t n*h)) ⊥) atTop
      (𝓝 (gap (X.board q.b N 0 z h) ⊥)) :=
    ((d.continuous_gap hz ⊥).tendsto h).comp (show Tendsto (fun n => t n*h) _ _ by
      simpa using lt.mul_const h)
  intro ε he
  obtain ⟨n, good⟩ := (l.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  have w := N.goodCone.toWing (hy n)
  have le : X.board q.b N 0 z (t n * h) ≤ X.board q.b N 0 (y n) h :=
    (d.anti (N.goodCone.wing_smul (ht n).1 w) hz
      ((smul_le_smul_of_nonneg_left (e' n) (ht n).1.le).trans_eq
        (smul_inv_smul₀ (ht n).1.ne' _)) _).trans
      (d.radial w (ht n).1 (ht n).2.le h)
  refine ⟨n, (gap_anti_right le _).trans_lt ?_⟩
  rw [gap, inf_eq_right.mpr (le.trans (d.anti hz w (e n) h))]
  simp only [gap, inf_bot_eq] at good
  linarith only [good]

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
