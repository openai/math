module

public import OAI.NumberTheory.Langlands.Port.PortLat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Lat.LatSimilarity
public import OAI.NumberTheory.Langlands.BT.Similarity.SimilarityClosed
import OAI.NumberTheory.Langlands.ArithPortBasic

/-!
# Bundle ports are similarities on bounded lattices
-/

public section

namespace OAI.NumberTheory.Langlands.Port

open ArithmeticIntersections Arith Place

variable {R : Arith} {v : R.Place} {A B D : R.Bundle}

theorem lat_similarity_bmk (e : IsoA (A.tensor D).obj B.obj) :
    BT.Similarity ((bmk D e).lat (v := v)) D.rank := by
  rw [funext (lat_bmk e)]
  simpa only [one_mul] using!
    (Lat.tensor_similarity_left (A := A) (0 : v.Lat D)).trans (Lat.act_similarity (Arith.isoObj e))

variable (p : BPort A B)

theorem exists_lat_similarity :
    ∃ c, BT.Similarity (p.lat (v := v)) c := by
  obtain ⟨D,e,rfl⟩ := p.exists_bmk
  exact ⟨_, lat_similarity_bmk e⟩

theorem lat_similarity (ha : 0 < A.rank) :
    BT.Similarity (p.lat (v := v)) (B.rank / A.rank) := by
  obtain ⟨D,e,rfl⟩ := p.exists_bmk
  rw [← passive_rank ha e]
  exact lat_similarity_bmk e

theorem lat_sup (x y : v.Lat A) : p.lat (x ⊔ y) = p.lat x ⊔ p.lat y :=
  let ⟨_, h⟩ := p.exists_lat_similarity; h.sup ..

theorem lat_inf (x y : v.Lat A) : p.lat (x ⊓ y) = p.lat x ⊓ p.lat y :=
  let ⟨_, h⟩ := p.exists_lat_similarity; h.inf ..

theorem lat_continuous : Continuous (p.lat (v := v)) :=
  let ⟨_, h⟩ := p.exists_lat_similarity; h.continuous

theorem isClosed_range_lat [RankCC (v.Lat A)] :
    IsClosed (Set.range (p.lat (v := v))) :=
  let ⟨_, h⟩ := p.exists_lat_similarity
  h.isClosed_range 0 (Lat.scalarBound_all _)

theorem rank_lat (ha : 0 < A.rank) (x : v.Lat A) :
    Ranked.rk (p.lat x) = (B.rank / A.rank) * Ranked.rk x := by
  simpa only [lat_zero, Lat.rank_zero, sub_zero] using (p.lat_similarity ha).rk_sub x 0

theorem lat_injective (hb : 0 < B.rank) : Function.Injective (p.lat (v := v)) :=
  let ha := p.source_pos hb
  (p.lat_similarity ha).injective (div_pos hb ha)

theorem lat_le_lat (hb : 0 < B.rank) {x y : v.Lat A} :
    p.lat x ≤ p.lat y ↔ x ≤ y :=
  let ha := p.source_pos hb
  (p.lat_similarity ha).le_iff_le (div_pos hb ha)

end OAI.NumberTheory.Langlands.Port
