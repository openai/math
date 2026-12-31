module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slit
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlopeIdeal

/-!
# Analytic square

Apply the model solution on a finite affinoid cover.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open Slip
open _root_.WittVector (constantCoeff)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K]
  {A B D : Slip K}
  {p : ℕ} [Fact p.Prime] [CharP K p]
  {n : ℕ} {E : Type}
  {x y : Step n E} {γ α : Tag p K} {T : Tile p (unitBall K)}

local notation "r" f:max => WittVector.map (p:=p) (Slip.map f)
local notation "g" f:max => Gauge.map (n:=n) (E:=E) (r f)

omit [CharP K p] in
private lemma grid (f : A →ₐ[K] B) :
    (T.map A.includeBall).map (Slip.map f) = T.map B.includeBall := by
  have h : (Slip.map f).comp A.includeBall = B.includeBall :=
    RingHom.ext fun _ => Slip.map_include ..
  change T.map ((Slip.map f).comp A.includeBall) = _
  rw [h]

private lemma charts (x y : Step n E) (h : Slit γ α T)
    (v : Gauge n E (WittVector p A.ball)) :
    A.Locally fun B f => ∃ a b, Chart x y (T.map B.includeBall) ((g f) v) a b := by
  let s := probe y (Gauge.map constantCoeff v) '' {i | x.blockPred y.factor y.down i}
  have hs : s.Finite := (Set.toFinite _).image _
  refine (champion _ (h.notSmall A) hs).mono ?_
  rintro B f ⟨a,_,k⟩
  rw [← grid f]
  let u := Slip.map f
  obtain ⟨b,hb⟩ : u a ∣ u (T.map A.includeBall).t := by
    rw [← Ideal.mem_span_singleton,← k]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (.inl rfl))
  refine ⟨_,_,hb,?_⟩
  exact (map_center x y (T.map A.includeBall).t (Gauge.map constantCoeff v) u).symm.trans k

private def Can (x y : Step n E) (γ α : Tag p K) (v : Gauge n E (WittVector p A.ball)) :=
  ∃ d : Square n E _, d.g = v ∧ d.Valid x y (A.tag γ).α (A.tag α).α

private lemma can_chart (sol : LocalSolve) (hx : x.rank = 1) (hy : y.rank = 1) (h : Slit γ α T)
    {v : Gauge n E (WittVector p A.ball)} {a b} (chart : Chart x y (T.map A.includeBall) v a b) :
    A.Locally fun B f => Can (A:=B) x y γ α ((g f) v) := by
  let s := {z | ∀ (B : Slip K) (f : A →ₐ[K] B), IsUnit (Slip.map f z) →
    Can (A:=B) x y γ α ((g f) v)}
  have hs (I : Ideal A.ball) (hi : I.IsPrime) (ht : (T.map A.includeBall).t ∈ I) :
      ∃ z ∈ s, z ∉ I := by
    obtain ⟨z,hz,w⟩ := sol hx hy (h.good A) chart I hi ht
    refine ⟨_,fun B f u => ?_, hz⟩
    specialize w (Slip.map f) u
    rw [grid] at w
    obtain ⟨d,hd⟩ := w (h.good B)
    refine ⟨_,hd.left,?_⟩
    have k := hd.valid
    rw [Tile.map_γ,Tile.map_α,h.left,h.right] at k
    exact k
  exact (loc_unit _ (h.notSmall A) (h.stillSmall A) s hs).mono fun B f ⟨_,w,u⟩ => w B f u

public theorem Slitted.local_square (h : Slitted γ α) (sol : LocalSolve)
    (hx : x.rank = 1) (hy : y.rank = 1) (v : Gauge n E (WittVector p A.ball)) :
    A.Locally fun B f => ∃ d : Square n E _, d.g = Gauge.map (WittVector.map (Slip.map f)) v ∧
      d.Valid x y (B.tag γ).α (B.tag α).α := by
  obtain ⟨T,h⟩ := h
  refine (charts x y h v).bind ?_
  rintro B f ⟨a,b,chart⟩
  refine (can_chart sol hx hy h chart).mono fun D j hd => ?_
  rw [show Slip.map (j.comp f) = (Slip.map j).comp (Slip.map f) from
    RingHom.ext fun _ => Slip.map_comp ..]
  exact hd

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
