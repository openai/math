module

public import OAI.NumberTheory.Langlands.LatticeModifications.Reactor.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Parity

/-!
# Detection and descent

Here, given a detection law at an enlarged horizontal level and given that
winners have uniqueness and stability properties (Backs), we explain:

* how to confirm the property being detected from just one nearly fixed
  winning solution (per twirl);
* conversely when the detected properties hold, how to descend winners at
  any assay (in our single-slot Rate regime).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reactor

set_option autoImplicit false

open Legation Tender Supply Filter

lemma rdist_map {C : Ac.{0}} [Tensor C] {X Y : WireSys C} {w : C}
    (e : X.Emb Y) (p q : X.pred w) :
    rdist (e p) (e q) = rdist p q := by
  simp only [rdist, e.gap_app]

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] {M E : WireSys B.N}

/-- Detection law on a row at the enlarged level (wins there).
For a twirl and its desired recognition predicate P (absence of geometric shift):
for every rate, can find a winner whose twirl is near it if P,
and separated by a definite gap otherwise.
-/
def Detects (G : Galaxy M E) (x : Row S E) (f : Face)
    (g : Fin G.n) (P : Prop) : Prop :=
  ∀ {I : Type} (U : UFrame I) A z, Rate U f A z → ∃ m,
    x.Wins U A z m ∧
    ((∃ᶠ i in U.f, rdist (m i) (G.twirl g (m i)) ≤ 0.2 * rk (m i)) → P) ∧
    (P → Near U m fun i => G.twirl g (m i))

variable {G : Galaxy M E} {x : Row S E} {f : Face} {g : Fin G.n} {P : Prop}

/-- One probe suffices to force no geometric shift. -/
lemma Detects.of_probe (h : Detects G x f g P)
    (backs : x.Backs f)
    (probe : Probe G x f) : P := by
  obtain ⟨I, U, A, z, r, m, hm, hfreq⟩ := probe g
  obtain ⟨u, hu, gap, -⟩ := h U A z r
  have near := backs.near r hm hu
  apply gap
  apply (hfreq.and_eventually (near.small (ε := 1/20) (by norm_num))).mono
  rintro i ⟨small, close⟩
  rw [rdist_comm] at small
  have h₁ := rdist_triangle (u i) (m i) (G.twirl g (u i))
  rw [rdist_comm (u i) (m i)] at h₁
  have h₂ := rdist_triangle (m i) (G.twirl g (m i)) (G.twirl g (u i))
  rw [rdist_map] at h₂
  linarith only [small, close, h₁, h₂, rdist_nonneg (m i) (u i),
    (abs_le.mp (abs_rk_sub_le_rdist (m i) (u i))).2]

/-- Conversely, without geometric shift all winners are stable under twirling:
no need to win simultaneously against the auxiliary visitors for every twirl. -/
lemma Detects.stable (h : Detects G x f g P) (fixed : P)
    (backs : x.Backs f)
    {I : Type} {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}
    (r : Rate U f A z) {u} (wins : x.Wins U A z u) :
    Near U u (fun i => G.twirl g (u i)) := by
  obtain ⟨m, good, -, stable⟩ := h U A z r
  have near := backs.near r wins good
  exact near.trans ((stable fixed).trans (near.symm.map (G.twirl g)))

/-- Thus a cluster of detection laws, each positive, lets us descend winners. -/
lemma hull_wins (backs : x.Backs f) (detects : ∀ g, ∃ P, Detects G x f g P ∧ P)
    {I : Type} {U : UFrame I} {A : Badges} {z : I → Badge → ℕ}
    (r : Rate U f A z) {u} (wins : x.Wins U A z u) :
    x.Wins U A z (fun i => G.inc (G.hull (u i))) := by
  obtain ⟨g₀, _⟩ := G.whole
  apply backs.widen r wins (.of_forall fun i => G.contained (u i))
  simp only [G.inc_hull]
  refine Near.hull (x := fun g i => G.twirl g (u i)) ⟨g₀, Finset.mem_univ _⟩ ?_
  intro g _
  obtain ⟨_, test, fixed⟩ := detects g
  exact test.stable fixed backs r wins

end OAI.NumberTheory.Langlands.LatticeModifications.Reactor
