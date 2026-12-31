module

public import OAI.NumberTheory.Langlands.LatticeModifications.Translate

/-!
# Rationality with ghost coordinates
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type}

lemma Ghost.laurent_inj : Function.Injective (algebraMap (Laurent p k) (Ghost p k)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  obtain ⟨⟨a,b⟩,e⟩ := IsLocalization.surj (Submonoid.powers (p : WittVector p k)) x
  have : a = 0 := Ghost.witt_injective p k (by
    rw [map_zero, IsScalarTower.algebraMap_apply _ (Laurent p k), ← e, map_mul, h, zero_mul])
  subst a
  rw [map_zero] at e
  exact (IsLocalization.map_units (Laurent p k) b).mul_right_cancel (by rw [zero_mul]; exact e)

def Gauge.ghost : Gauge n E (Laurent p k) →* Gauge n E (Ghost p k) :=
  Gauge.map (algebraMap _ _)

lemma Gauge.ghost_inj : Function.Injective (Gauge.ghost (p := p) (k := k) (n := n) (E := E)) :=
  fun _ _ e => funext fun i => Units.ext (Matrix.ext fun a b =>
    Ghost.laurent_inj (congrArg (fun g => (g i).val a b) e))

namespace Lat

variable {g : MatUnit n (Ghost p k)}
local notation "Λ" => std p n k

private lemma rational_aux (h : Commens (gauge g Λ) Λ) :
    ∃ M : Matrix (Fin n) (Fin n) (Laurent p k),
      (algebraMap _ _).mapMatrix M = g.val := by
  obtain ⟨a,h,-⟩ := h
  let r := algebraMap (Laurent p k) (Ghost p k)
  have : ∀ i j, ∃ z, r z = g.val i j := by
    intro i j
    have e : Pi.single j 1 ∈ (std p n k).sub := by
      rw [mem_std]
      exact fun i => ⟨if i = j then 1 else 0, by split <;> simp_all⟩
    obtain ⟨b,hb⟩ := mem_std.mp ((shrink_le ..).mp h _
      ((mem_transport ..).mpr ⟨_,e,rfl⟩)) i
    rw [IsScalarTower.algebraMap_apply _ (Laurent p k), scale_nat, MatUnit.aut_apply,
       Matrix.mulVec_single] at hb
    let u := ((Laurent.isUnit_p (p := p) (R := k)).pow a).unit
    refine ⟨(u⁻¹.val) * Laurent.of b, ?_⟩
    have e : r (Laurent.of b) = r u * g.val i j := by
      simpa [u, r, Algebra.smul_def] using hb
    rw [map_mul, e, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  choose z hz using this
  exact ⟨z, Matrix.ext hz⟩


lemma rational (h : Commens (gauge g Λ) Λ) :
    ∃ x : MatUnit n (Laurent p k), MatUnit.map (algebraMap _ _) x = g := by
  have h' := h.symm.map (shrinkHom_gauge g⁻¹)
  rw [← gauge_mul, inv_mul_cancel, gauge_one] at h'
  obtain ⟨x,hx⟩ := rational_aux h
  obtain ⟨y,hy⟩ := rational_aux h'
  have inj : Function.Injective ((algebraMap (Laurent p k) (Ghost p k)).mapMatrix (m := Fin n)) :=
    fun _ _ e => Matrix.ext fun i j => Ghost.laurent_inj (congrArg (fun z => z i j) e)
  exact ⟨⟨x, y,
    inj (by rw [map_mul, hx, hy, map_one, Units.mul_inv]),
    inj (by rw [map_mul, hx, hy, map_one, Units.inv_mul])⟩,
    Units.ext hx⟩

end Lat

lemma Lats.commens_gauge_std_iff [Finite E] (g : Gauge n E (Ghost p k)) :
    Commens ((Lats.std p n E k).gauge g) (Lats.std p n E k) ↔ ∃ x, Gauge.ghost x = g := by
  constructor
  · rintro ⟨a,h,h'⟩
    choose x hx using fun i => Lat.rational (g := g i) ⟨a,h i, h' i⟩
    exact ⟨x, funext hx⟩
  · rintro ⟨x,rfl⟩
    exact Commens.pi fun i => Lat.laurent_gauge_commens (x i)

end OAI.NumberTheory.Langlands.LatticeModifications
