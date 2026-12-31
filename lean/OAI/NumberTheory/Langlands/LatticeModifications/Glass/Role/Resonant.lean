module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Reel
public import OAI.NumberTheory.Langlands.LatticeModifications.Judges

/-!
# Fibers occupying a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
open Crystal Station

namespace Role

open CategoryTheory.Langlands

variable (X : Role U r) {k : ℕ} (N : Plinth r.v k)

def Resides (a : ArchFiber S I) :=
  ∀ᶠ i in U.f, a.label i ∈ N.addresses i ∧
    ∀ b ∈ X.A, a.offset i b ∈ (S.chartAt (r.x b).style).cube ((r.x b).side (r.micro i b))

lemma Resides.valid {X : Role U r} {N : Plinth r.v k} {a : ArchFiber S I} (h : X.Resides N a)
    (hN : N.Good U (r.v0.tariff k)) (ok : S.OkLie) :
    a.Valid U X.A := by
  obtain ⟨n, hn⟩ := hN.addresses
  obtain ⟨K, hK, hood⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  obtain ⟨m, _, t⟩ := S.levels_transport hK n
  have e : ∀ᶠ i in U.f, ∀ b ∈ X.A,
      ∀ g ∈ (S.chartAt (r.x b).style).cube ((r.x b).rim (r.micro i b)), g ∈ K := by
    rw [eventually_all_finset]
    intro b hb
    exact ((X.valid.flight.big b hb).rim _).eventually
      ((ok.chartAt_ok (r.x b).style).toLocal.near_cube (eventually_mem_set.mpr hood))
  refine ⟨m, ?_⟩
  filter_upwards [h, hn, e] with i hi ni ei b hb
  exact t _ (ei b hb _ ((S.chartAt (r.x b).style).cube_mono (Chip.side_le_rim ..)
    (hi.2 b hb))) _ (ni hi.1)

def bay (R : N.Regions) : Set (Σ i, X.sites i) :=
  {p | p.2.Inside r.x (r.micro p.1) X.A ∧ ∃ hk : k ∈ X.A.slots,
    p.2.label ⟨k, hk⟩ ∈ N.addresses p.1 ∧ p.2.pair ⟨k, hk⟩ ∈ R p.1}

lemma bay_tower (β z) :
    X.bay N (N.tower β z) = N.jobs r X.A β z := by
  ext
  refine and_congr_right fun _ => exists_congr fun _ => ?_
  constructor
  · rintro ⟨⟨w, h, ha⟩, w', h', hs⟩
    cases Option.mem_unique h h'
    exact ⟨w, h, hs, ha⟩
  · rintro ⟨w, h, hs, ha⟩
    exact ⟨⟨w, h, ha⟩, w, h, hs⟩

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}
variable (b : Audio f C P v)

lemma snug_bay (s : Tint) (x : (X.aerial b).Frames v) (R : N.Regions) (h : ℝ) :
    X.snug b s x (X.bay N R) h ↔ ∀ a, X.Resides N a → X.hit b N s x a R h := by
  constructor
  · intro t a ha ε he
    filter_upwards [t ε he, ha]
    rintro i ti ⟨l, f⟩ p ⟨hk, r, s, g⟩
    refine ti p ⟨fun j hj => ?_, hk, r.symm ▸ l, g⟩
    rw [s]
    exact f j hj
  intro t ε he
  by_contra h'
  let Good i (p : X.sites i) :=
    gap ((X.play b s).item v i p h) (x i) ≤ ε * (v.width i * (X.play b s).mass i)
  have bad : ∀ᶠ i in U.f, ∃ a : AutoSpace S.n F × (Badge → Offset S.n F),
      (a.1 ∈ N.addresses i ∧ ∀ j ∈ X.A,
        a.2 j ∈ (S.chartAt (r.x j).style).cube ((r.x j).side (r.micro i j))) ∧
      ∃ p : X.sites i, ¬ Good i p ∧
        ∃ hk : k ∈ X.A.slots, p.label ⟨k, hk⟩ = a.1 ∧ p.offset = a.2 ∧ p.pair ⟨k, hk⟩ ∈ R i := by
    filter_upwards [Ultrafilter.eventually_not.mpr h'] with i hi
    simp only [not_forall] at hi
    obtain ⟨p, ⟨f, hk, l, g⟩, hi⟩ := hi
    exact ⟨(_, p.offset), ⟨l, f⟩, p, hi, hk, rfl, rfl, g⟩
  obtain ⟨a, ha⟩ := U.eventually_exists.mp bad
  obtain ⟨i, gi, -, p, hi, hk⟩ :=
    ((t ⟨_, _⟩ (ha.mono fun i e => e.1) ε he).and ha).exists
  exact hi (gi p hk)

end Role

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
