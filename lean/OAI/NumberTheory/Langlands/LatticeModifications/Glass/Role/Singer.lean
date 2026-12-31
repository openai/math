module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Lyric
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Spark

/-!
# Singers for one letter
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

variable {X : Role U r} {b : Audio f C P v}
  [Serre.Available.{u}] [U.CI]

lemma sings (pier : Pier.{u} f l) (atom : X.A = {a}) (e : Plays X.A k)
    (active : X.active) (D : Program) (n : ℕ) :
    Nonempty (Lyric X b N D n a) := by
  by_cases tempo : Tempo r U N X.A a
  swap
  · exact wax_lyric atom e (amber pier.gems active _).some tempo D n
  obtain ⟨d, make⟩ := emitter (b := b) pier active atom tempo e D n
  let E (j : ℕ) := (make (1/(j+1:ℝ)) (by positivity)).some
  let S (j : ℕ) (t x : ℝ) : X.Tag b N :=
    if t ∈ D.launches then (E j).tag t x else fun _ _ => ⊥
  let T (j : ℕ) := solo a (S j)
  have eq (j) (t) (ht : t ∈ D.launches) (g) :
      T j (cheap a t) (cheap a g) = (E j).tag t g := by
    simp [T, solo, cheap, S, ht]
  have well (p : BandPitch N) (j : ℕ) (h : ∀ i m, p i m a = (E j).pitch i m) :
      PlaysWell D n p (T j) := by
    apply solo_well atom
    filter_upwards [(E j).plucked] with i hi m hm t
    by_cases ht : t ∈ D.launches
    · simp only [S, ite_eq_left ht, h]
      exact (hi m hm).2 t ht
    · simp only [S, ite_eq_right ht]
      exact ⟨plucked_bot
          (mul_nonneg (one_pos.trans D.pad_gt).le (cash_pos ..).le) _,
        fun _ => killed_cut_iff.mpr bot_le⟩
  refine ⟨{
    pitch := fun j => (E j).pitch
    line := T
    stone := d
    well := well _
    quiet := ?_
    sing := ?_
  }⟩
  · intro _ j
    rw [show T j 0 0 = (E j).tag 0 0 from ite_eq_left D.zero]
    exact (E j).still
  · intro _ _ p hp
    refine ⟨fun j => well _ j (hp j), ?_, ?_, ?_, ?_⟩
    · intro j
      filter_upwards [(E j).plucked] with i hi m hm
      rw [hp]
      exact (hi m hm).1
    · intro j t ht g _
      rw [eq j t ht]
      exact (E j).low t ht g
    · intro j t ht g hg
      rw [eq j t ht]
      exact (E j).high t ht g hg
    · intro t ht g hg gp δ dp
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (ge_mem_nhds dp)] with j hj
      rw [eq j t ht]
      exact ((E j).lamp t ht g hg gp).mono hj

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]

lemma Lyric.quietly_drift {A : Badges} {j : Badge} {x : r.Valid U {j}}
    {D : Program} {n : ℕ}
    (t : Lyric (plain x) b N D n j)
    (pier : Pier.{u} f l) (slow : f.SlowService.{u} l)
    (slot : Plays A k) (valid : r.Valid U A)
    (w : Tempo r U N A a) (mem : j ∈ A) (ne : j ≠ a)
    (q : BandPitch N) (m : ℕ)
    (eq : ∀ i tkt, q i tkt j = t.pitch m i tkt)
    (e : Plays (plain x).A k) :
    Drifter e a D n q (t.line m) :=
  ⟨t.well m eq, _, t.quiet e m, fun _ rp _ hp => t.stone.burns
    (drift_plain x e slow pier.ok slot valid w mem ne rp hp n) hp⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
