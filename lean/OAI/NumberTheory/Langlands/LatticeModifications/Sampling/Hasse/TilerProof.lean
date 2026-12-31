module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Tiler
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse.Front
import OAI.NumberTheory.Langlands.HassePure
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Welcoming Hasse systems via protected tile cuts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse

open AG Space GD Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}
  {s : Y.gd.Pixel} {d : ℕ} {H : Hasse s d}

def mist (Y : Special O) : Y.gd.Pixel where
  set := ptMap Y.base ⁻¹' S.fog O.level
  closed := (S.isClosed_fog _).preimage (continuous_ptMap _)
  stable := (S.stable_fog _).preimage Y.baseMap

lemma mist_mem {A : R.Alg} (x : RootPt Y A) (P : PrimeSpectrum A) :
    point x.pt P ∈ (mist Y).set := by
  change ptMap Y.base _ ∈ S.fog O.level
  rw [ptMap_point, ← x.low]
  exact S.mem_fog _ _ _

lemma mist_support (high : S.Altitude O.level) (t : Y.gd.Pixel) :
    CompactSupport (t ⊓ mist Y) := by
  obtain ⟨a,clear⟩ := high.clear
  intro A _ v y mem x h
  obtain ⟨b,e,-⟩ := clear v x (fun P => by
    rw [h]
    change point (Y.base.app y) P ∈ _
    rw [← ptMap_point]
    exact (mem P).2)
  exact ⟨b,e⟩

variable [ChartDimAPI R.k]

lemma welcoming (hy : Charted Y.space)
    (high : S.Altitude O.level)
    (shield : ∀ i, Shield (mist Y) (H.step i) (H.step (i+1))) :
    H.Welcoming := by
  intro i hi x on off
  let t := H.step i
  refine ⟨_, inf_le_left, mist_support high t, ?_⟩
  have mi := mist_mem x ⊥
  rw [← (H.step i).range] at on
  obtain ⟨z,eq⟩ := on
  rw [← eq] at off mi ⊢
  rw [← (H.step i).range]
  rintro _ ⟨y,rfl⟩ le
  have le := (inc_closed hy t).pt.isInducing.specializes_iff.mp le
  exact ⟨t.mem _, shield i z y le off mi⟩

lemma tiler [TileAPI R.k]
    (airy : ∀ {S : Shape R} {O : Layer S} (Y : Special O), Charted Y.space → Y.gd.Airy)
    (floor : ∀ {S : Shape R} {O : Layer S} (Y : Special O), Charted Y.space →
      S.Altitude O.level → ∀ t : Y.gd.Pixel, DimLE t.space (S.overhead O.level - 1) → t = ⊥) :
    Tiler R := by
  constructor
  intro S O Y hy s d pure high ht L hr hp
  obtain ⟨H,h,e,shield⟩ := protected_series hy (airy Y hy) (mist Y)
    ((stage hy s).dimLE_of_pure pure) (floor Y hy high) ht hp hr
  exact ⟨H,h,welcoming hy high shield,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Hasse
