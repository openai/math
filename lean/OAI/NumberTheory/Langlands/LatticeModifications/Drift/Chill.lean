module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Placed
public import OAI.NumberTheory.Langlands.LatticeModifications.Chronicle
import OAI.NumberTheory.Langlands.LatticeModifications.Drift.Tray.Placement

/-! # Joint cold delivery on coast trays -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Drift

open CategoryTheory.Langlands Topology.Langlands

open FieldSetup Wall

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

open Filter

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {has : Rates.VoxPredicate R p}

lemma chill [HaveLocale] (hi : Rates.IcingPlus has l)
    {a : S.QuakeShape} {s : Bool} {h : Neutral l.perm (a.profile s).word}
    {A : Finset (a.one s h).Coast}
    (ha : (A : Set (a.one s h).Coast).Pairwise Shape.Coast.Apart)
    {T : Set S.clock.Color} (ht : IsCompact T) (ho : ∀ t ∈ T, Ordered p a s t)
    (k : ℕ) :
    ∃ j > (0 : ℝ), ∀ {x : Chip} {g : ℝ}, 0 < g →
    ∀ {N : ℕ} {c : ℝ}, 0 < c → c * N ≤ j * g * x.width → 0 < N →
    ∀ {r : Tray l (a.one s h)} {V}, r.Spaced A V → Fintype.card r.ι ≤ N →
    ∀ᶠ m in comap Micro.M atTop,
    ∀ {tags},
    let q : l.Quake := ⟨a,tags⟩
    q.Ahead →
    ∀ (hk : k < m.trunc), ∀ t ∈ T,
    ∀ {P : r.ι → SeedPatch q s} {d}, r.Placed (q := q) (s := s) (h := h) P d →
    ∀ {u : ℝ}, 0 < u → ∀ {v}, (∀ i, g ≤ v i) →
    ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C]
      (D : Vox R p C), has D →
      D.Cold x m (m.coldBank ⟨k,hk⟩ true) P t u v (u*c) := by
  obtain ⟨n,hn⟩ := (eventually_all.2 fun y : A => Tray.eventually_root y.1).exists
  obtain ⟨J,hJ,hs⟩ := exists_isCO_le
    (iInter_mem.2 fun y : A => (stab_isCO y.1).mem_nhds)
  obtain ⟨j,hj,w⟩ := hi a s T ht ho n k J hJ.isCompact hJ.isOpen
  refine ⟨j,hj, ?_⟩
  intro x g hg N c hc fee hN r V sp card
  classical
  filter_upwards [w x g hg N c hc fee hN V sp.nhd (Finset.univ.image r.foot)]
  intro m cold tags q hq hk t ht P d hP u hu v hv
  refine cold (q := q) rfl hk t ht u hu v P card ?_ ?_
    (fun i => hP.bounded (hn ⟨_,sp.mem i⟩) _)
    (fun i => (P i).clings hq hu hg hv) (hP.distinct sp ha)
  · intro i
    rw [hP.foot]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · intro i
    let := l.action
    rw [hP.foot]
    change (r.foot i).Reads J
    have e : (r.foot i).Reads (stab (r.root i)) := sp.reads i
    unfold Plaque.Geo.Foot.Reads at *
    refine e.mono (Set.prod_mono (by rfl) (Set.prod_mono ?_ (by rfl)))
    exact fun _ hw => Set.mem_iInter.mp (hs hw) (⟨_,sp.mem i⟩ : A)

end Drift
end OAI.NumberTheory.Langlands.LatticeModifications

