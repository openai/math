module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stucco
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxCourt
public import OAI.NumberTheory.Langlands.LatticeModifications.Faint
public import OAI.NumberTheory.Langlands.LatticeModifications.Tariff

import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Tier and court bounds on jobs

Compact control uniform on the whole cone (no compactness of the test
list required), at fixed stand/plinth.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open MGL FieldSetup Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*} {U : UFrame I} {A : Badges}

theorem FieldSetup.levels_transport (S : FieldSetup F)
    {K : Set (Offset S.n F)} (hK : IsCompact K) (n : ℕ) :
    ∃ m ≥ n, ∀ g ∈ K, ∀ x ∈ S.levels n, (Offset.adel g)⁻¹ • x ∈ S.levels m := by
  have h : Continuous fun z : Offset S.n F × AutoSpace S.n F =>
      (Offset.adel z.1)⁻¹ • z.2 := by fun_prop
  obtain ⟨m,hm⟩ := S.levels.exists_superset_of_isCompact
    ((hK.prod (S.levels.isCompact n)).image h)
  exact ⟨max m n, le_max_right .., fun g hg x hx => S.levels.subset (le_max_left m n)
    (hm ⟨(g,x),⟨hg,hx⟩,rfl⟩)⟩

namespace Plinth
variable {v : I → Venue l y} {v0 : Venue l y} {k : ℕ} {X : Plinth v k}

lemma Good.addresses {c : ℝ} (h : X.Good U c) :
    ∃ n, ∀ᶠ i in U.f, X.addresses i ⊆ S.levels n := by
  obtain ⟨n,hn⟩ := h.root
  obtain ⟨m,_,hm⟩ := S.levels_transport X.mask.isJordan.compact n
  refine ⟨m, ?_⟩
  filter_upwards [hn]
  rintro i ⟨w,hw,t⟩ x ⟨w', hw', g,hg,rfl⟩
  obtain rfl := Option.mem_unique hw hw'
  exact hm g (subset_closure hg) _ t.label

lemma Good.tier (h : X.Good U (v0.tariff k)) (ha : ∀ q : l.Quake, q.Ahead)
    (hq : ∀ᶠ i in U.f, ((v i).quake k).Toll (v0.quake k).toll) :
    ∃ n, ∀ᶠ i in U.f, ∀ d ∈ X.cone, ∀ x ∈ X.zone i d, x.Tier n := by
  obtain ⟨n,hn⟩ := h.root
  obtain ⟨m,hm⟩ := h.addresses
  refine ⟨max m n, ?_⟩
  filter_upwards [hq, hn, hm]
  rintro i hi ⟨w,hw,t⟩ hm d hd x hx
  replace hx := (X.mem_zone hw).mp hx
  have hd' := h.setBack.clear (fun o => ((v0.quake k).tariff_of_ordinary o).le) hd
  exact ⟨S.levels.subset (le_max_left ..) (hm ⟨_,hw,hx.2⟩),
    (ha _).tether hi hd' hx.1 (t.mono (le_max_right ..)).bound⟩

end Plinth

namespace Stand
variable {v : I → Venue l y} {v0 : Venue l y} {Z Z' : Finset ℕ} {B : Stand v Z}

lemma Good.tier (h : B.Good U v0.tariff) (ha : ∀ q : l.Quake, q.Ahead) (hz : Z' ⊆ Z)
    (hq : ∀ {k}, k ∈ Z' → ∀ᶠ i in U.f, ((v i).quake k).Toll (v0.quake k).toll) :
    ∃ n, ∀ᶠ i in U.f, ∀ d ∈ B.cone, ∀ P : (v i).Pose Z', P ∈ B.zone i d → P.Tier n := by
  choose n hn using fun k : Z' => (h ⟨_, hz k.2⟩).tier ha (hq k.2)
  refine ⟨Finset.univ.sup n, ?_⟩
  filter_upwards [eventually_all.mpr hn] with i hi d hd P hp k
  exact (hi k _ (hd _) _ (hp _ k.2)).mono (Finset.le_sup (Finset.mem_univ k))

end Stand

lemma BigMicro.rim {m : I → Micro} (h : BigMicro U m) (x : Chip) :
    Tendsto (fun i => x.rim (m i)) U.f (𝓝 0) := by
  simpa using ((h.eta x).const_add 1).mul
    (tendsto_nhds_of_tendsto_nhdsWithin (h.side_small x))

variable {r : Station I l y}

lemma Station.court_of_tier (hf : Flight U A r.x r.micro) (ok : S.OkLie) (n : ℕ) :
    ∃ m, ∀ᶠ i in U.f, ∀ P : r.poses A i, P.Tier n →
      (∀ b ∈ A, P.offset b ∈ (S.chartAt (r.x b).style).cube ((r.x b).rim (r.micro i b))) →
      r.Court A m i P := by
  obtain ⟨K,hK,h⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  have e : ∀ᶠ i in U.f, ∀ b ∈ A,
      ∀ g ∈ (S.chartAt (r.x b).style).cube ((r.x b).rim (r.micro i b)), g ∈ K := by
    rw [eventually_all_finset]
    intro b hb
    exact ((hf.big b hb).rim _).eventually
      ((ok.chartAt_ok (r.x b).style).toLocal.near_cube (eventually_mem_set.mpr h))
  obtain ⟨m,hm,t⟩ := S.levels_transport hK n
  refine ⟨m, ?_⟩
  filter_upwards [e] with i hi P hp ho
  exact ⟨fun k => (hp.mono hm k).bound,
    fun b hb => t _ (hi b hb _ (ho _ hb)) _ (hp _).label⟩

lemma Stand.Good.court {Z : Finset ℕ} {B : Stand r.v Z} (h : B.Good U r.v0.tariff)
    (hf : Flight U A r.x r.micro) (ok : S.OkLie)
    (ha : ∀ q : l.Quake, q.Ahead) (hz : A.slots ⊆ Z)
    (hq : ∀ {k}, k ∈ A.slots → ∀ᶠ i in U.f, ((r.v i).quake k).Toll (r.v0.quake k).toll) :
    ∃ n, ∀ᶠ i in U.f, ∀ z ∈ B.cone, ∀ β : I → ℝ, 0 < β i →
      ∀ P, ⟨i, P⟩ ∈ B.jobs r A β z → r.Court A n i P := by
  obtain ⟨m,t⟩ := h.tier ha hz hq
  obtain ⟨n,e⟩ := Station.court_of_tier hf ok m
  refine ⟨n, ?_⟩
  filter_upwards [t, e]
  rintro i ht he z hz β hβ P ⟨hi,hP⟩
  exact he P (ht _ (B.goodCone.smul_mem hβ hz) _ hP)
    (fun b hb => (S.chartAt (r.x b).style).cube_mono (Chip.side_le_rim ..) (hi b hb))

end OAI.NumberTheory.Langlands.LatticeModifications
