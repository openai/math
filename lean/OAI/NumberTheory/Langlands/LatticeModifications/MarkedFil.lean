module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil

/-! # Filtration and lattice bounds -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type}

namespace Lat

local notation "ι" => algebraMap (Laurent p k) (Ghost p k)
local notation "Λ" => std p n k

omit [ZeroCast k p] [PerfectRing k p] in
lemma pz_power (d) : ι (Laurent.pz p k d) = (power p k d).val := by
  let f := Units.map (ι).toMonoidHom
  have h : f (Laurent.pu p k) = (isUnit_p p k).unit := Units.ext (map_natCast ι p)
  show (f ((Laurent.pu p k)^d)).val = _
  rw [map_zpow,h]; rfl

lemma fil_iff {d : ℤ} {x : Laurent p k} :
    x.Fil d ↔ ∃ w : WittVector p k, algebraMap _ _ w = (power p k (-d)).val * ι x := by
  rw [← pz_power, ← map_mul]
  trans (Laurent.pz p k (-d) * x).Fil 0
  · simp [Laurent.fil_pz_mul]
  rw [Laurent.fil_zero_iff]
  exact exists_congr fun w => by
    rw [IsScalarTower.algebraMap_apply _ (Laurent p k) (Ghost p k), Ghost.laurent_inj.eq_iff]


lemma matrix_fil_iff (M : Matrix (Fin n) (Fin n) (Laurent p k)) (d) :
    (∀ i j, (M i j).Fil d) ↔
      ∀ x ∈ (Λ).sub, scale (-d) (((ι).mapMatrix M).mulVec x) ∈ (Λ).sub := by
  simp only [fil_iff, mem_std, scale_apply, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h x hx i
    choose m hm using h i
    choose y hy using hx
    refine ⟨∑ j, m j * y j, ?_⟩
    simp [Matrix.mulVec, dotProduct, hm, hy, Finset.mul_sum, mul_assoc]
  · intro h i j
    have H := h (Pi.single j 1) (fun s => ⟨if s=j then 1 else 0, by split <;> simp_all⟩) i
    simpa [Matrix.mulVec_single] using H

lemma laurent_bound (g : MatUnit n (Laurent p k)) (a : ℤ) :
    shrinkBy a (gauge (MatUnit.map ι g) Λ) ≤ Λ ↔
      ∀ i j, (g.val i j).Fil (-a) := by
  rw [shrink_le, matrix_fil_iff, neg_neg]
  refine ⟨fun h x hx => h _ ((mem_transport ..).mpr ⟨x,hx,rfl⟩), ?_⟩
  rintro h x hx
  obtain ⟨y,hy,rfl⟩ := (mem_transport ..).mp hx
  exact h y hy

end Lat

namespace Lats

lemma shrinkHom_ghostGauge (g : Gauge n E (Ghost p k)) : ShrinkHom (gauge g) :=
  ⟨fun _ _ h i => (Lat.shrinkHom_gauge _).mono (h i), fun _ _ =>
    funext fun _ => (Lat.shrinkHom_gauge _).shrink _ _⟩

lemma within_ghost_iff (g : Gauge n E (Laurent p k)) (a : ℕ) :
    Within a (gauge g.ghost (std p n E k)) (std p n E k) ↔ g.Bounded a := by
  let L := std p n E k
  have H (g : Gauge n E (Laurent p k)) :
      shrinkBy (a : ℤ) (gauge g.ghost L) ≤ L ↔ (g.matrix).Fil (-(a : ℤ)) :=
    forall_congr' fun e => Lat.laurent_bound (g e) a
  rw [Gauge.Bounded, ← H g, ← H g⁻¹]
  rw [map_inv]
  constructor
  · intro h
    have h' := h.map (shrinkHom_ghostGauge g.ghost⁻¹)
    rw [← gauge_mul, inv_mul_cancel, gauge_one] at h'
    exact ⟨h.1,h'.2⟩
  · rintro ⟨h,h'⟩
    have h'' := (shrinkHom_ghostGauge g.ghost).mono h'
    rw [(shrinkHom_ghostGauge _).shrink, ← gauge_mul, mul_inv_cancel, gauge_one] at h''
    exact ⟨h,h''⟩

end Lats


namespace latSpace
open Space

variable {σ : Equiv.Perm E} (j : J p k n σ)

lemma translateCoords {A : CommAlgCat.{0} k} [PerfectRing A p] (x : Lats p n E A) :
    (translate j).app x.pt = (x.gauge (j.map (algebraMap k A)).ghost).pt := by
  change (ghostAc ..).act (J.point _ j) _ = _
  rw [J.point_eq, ghost_pt]

lemma within_translate_iff (a : ℕ) :
    Within a ((translate j).app (std p n E (unitAlg k))) (std p n E _) ↔ j.gauge.Bounded a := by
  rw [← Lats.pt_std, translateCoords, Lats.within_pt]
  have : j.map (algebraMap k (unitAlg k)) = j := j.map_id
  rw [this]
  exact Lats.within_ghost_iff j.gauge a

lemma within_translate (A : CommAlgCat.{0} k) {a : ℕ} (h : j.gauge.Bounded a) :
    Within a ((translate j).app (std p n E A)) (std p n E _) := by
  rw [← map_std (unitMap A), (translate j).naturality]
  exact ((within_translate_iff ..).mpr h).map (shrinkHom_map _)

end latSpace
end OAI.NumberTheory.Langlands.LatticeModifications
