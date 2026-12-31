module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Pier
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Clarion
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Chiming
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.LowCone

/-!
# A countable dear cover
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

open Crystal

variable {X : Role U r} {k : ℕ} {N : Stand r.v {k}} {a : Badge}
  {s t : Tint} {g h H A m : ℝ}
  {z : Depth S {k}}

/-- Countably many lists in cheap regime jointly dominating the dear
price (arbitrarily many evaluations simultaneously), with a coarse cost.
Height clearance required. -/
lemma probe [U.CI] [HasStucco.{u} S] (pier : Pier.{u} f l)
    (stall : X.Stall N) (w : Tempo r U (N.atSlot (one k)) X.A a)
    (P : Reserve) (v : Viewport U)
    (hz : z ∈ N.cone) (low : ∀ i, m ≤ z i) (mp : 0 < m)
    (gp : 0 < g) (step : s = t + Pi.single a g)
    (pos : 0 < h) (buffer : h < H) (size : h / m / g < A) :
    ∃ p : Capsule.Plugs X.sites, p.Countable ∧ ∀ q : Channel f P v, ∃ x,
      X.Supplied q.b s (X.jobs v N z) h x ∧
      TailLE x ⊥ ((X.rate * N.area * X.factor t) * A ^ Fintype.card S.clock.Osc) ∧
      (X.play q.b t).Chimes v (X.jobs v N z) H p x := by
  let visit := stall.visit
  have hx := only_cone.mpr hz
  have hp := pos.trans buffer
  obtain ⟨η, ⟨lag⟩, rise⟩ := ((eventually_lag (Fintype.card S.clock.Osc) mp gp pos buffer size).and
    (tiny_rise (Plinth.goodCone _) hx)).exists
  obtain ⟨G, live⟩ := get_live (pier.studio U r) visit.good (.of_forall v.width_pos) rise
  obtain ⟨T⟩ := get_kiosk pier.ahead X.valid visit.good w.fast
    (.of_forall v.width_pos) hx live.root
  obtain ⟨d, hd⟩ := GoodTeeth.obtain_good w lag.size.le
  obtain ⟨o, useGem⟩ := X.pearls t pier.gems visit.active
  let B := bells (X := X) visit.slots T d
  have e : X.jobs v N z = (N.atSlot (one k)).jobs r X.A v.width (only z) := by
    unfold jobs
    conv_lhs => rw [← stand_only N]
    exact Plinth.stand_jobs _ _ _ visit.mem _ _
  have area : N.area = (N.atSlot (one k)).area := by
    conv_lhs => rw [← stand_only N, Plinth.stand_area]
  rw [e, area]
  refine ⟨_, Set.countable_range (B.tone o), fun q => ?_⟩
  obtain ⟨j⟩ := useGem q.b
  have sample := Jewelry.sample T j visit.slots w hd
  have c := (B.stickers sample j hp.le).charged
  have hit := clarion_snug j T pier.ends pier.ok visit w live step hd
    (fun i => low (one k, i)) lag
  exact ⟨_, Capsule.Snug.paid hit _ c.shows, c.tail.mono (one_mul _).le, B.chimes sample j hp.le⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
