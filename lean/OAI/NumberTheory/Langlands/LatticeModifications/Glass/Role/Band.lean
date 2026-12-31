module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.WeakCap
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Bounce

/-!
# A coarsely paid slot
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
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]

open Crystal

def channel (b : Audio f C P v) : Channel f P v where
  C := C
  b := b

variable {X : Role U r} {k : ℕ} {N : Stand r.v {k}}
  [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l) (b : Audio f C P v) (stall : X.Stall N)
  {z : Depth S {k}}

include pier stall

lemma probe_direct (hz : z ∈ N.cone) (s)
    {m g h} (low : ∀ i, m ≤ z i) (mp : 0 < m) (gp : 0 < g) (hp : 0 < h)
    {A} (size : h / m / g < A) :
    ∃ x, X.Supplied b s (X.jobs v N z) h x ∧ TailLE x ⊥
      ((X.rate * N.area * X.factor s * Real.exp g) * A ^ Fintype.card S.clock.Osc) := by
  obtain ⟨a, w⟩ := Tempo.obtain_tempo stall.visit.staff X.valid
  have step : s = (s + Pi.single a (-g)) + Pi.single a g := by
    ext c
    by_cases hc : c = a <;> simp [hc]
  obtain ⟨_, _, c⟩ := probe pier stall w P v hz low mp gp step hp (lt_add_one _) size
  obtain ⟨x, e, h, -⟩ := c (channel b)
  rw [factor_step w.mem, neg_neg, ← mul_assoc] at h
  exact ⟨x, e, h⟩

lemma ready_band : X.Ready b N := by
  refine ready_slot (pier.studio U r) pier.ok stall (rich_of_core ?_)
  intro z hz s h
  rcases le_or_gt h 0 with e|e
  · exact ⟨_, ((X.surface b s).forms_free (fun _ _ => e)).covers⟩
  obtain ⟨m, mp, low⟩ := foot (N.goodCone.pos hz)
  obtain ⟨x, sx, -⟩ := probe_direct pier b stall hz s (fun i => (low i).le) mp one_pos e
    (lt_add_one _)
  exact ⟨x, sx⟩

lemma weak_band : WeakCap N.cone (X.board b N 0) (X.rate * N.area) := by
  have ready := (ready_band pier b stall).rich
  refine ⟨N.goodCone, ready.declines 0, mul_nonneg X.rate_pos.le N.area_nonneg, ?_⟩
  intro z h g m hz hp gp mp low t ht
  have card : Fintype.card (S.Pegboard {k}) = Fintype.card S.clock.Osc := by
    rw [Fintype.card_prod, Fintype.card_unique, one_mul]
  rw [card]
  have ct : Continuous (fun A : ℝ =>
      t * ((X.rate * N.area * Real.exp g) * A ^ Fintype.card S.clock.Osc)) := by fun_prop
  refine ge_of_tendsto (ct.continuousAt.continuousWithinAt (s := Set.Ioi (h/m/g))) ?_
  filter_upwards [self_mem_nhdsWithin] with A hA
  obtain ⟨x, sx, c⟩ := probe_direct pier b stall hz 0 low mp gp hp hA
  rw [show X.factor 0 = 1 by simp [factor], mul_one] at c
  exact c.le ((ready.sold (N.goodCone.toWing hz) 0 h).le sx) le_rfl t ht

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
