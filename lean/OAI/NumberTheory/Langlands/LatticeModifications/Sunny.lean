module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.HopLaurent
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Adapter
public import OAI.NumberTheory.Langlands.Witt.Adic

/-!
# Fair normalized representatives for generic lattices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt AG Filter

variable {p : ℕ} [Fact p.Prime]
  {k : Type} [Field k] [IsAlgClosed k] [CharP k p]
  {D : CFF.FunctionField k}

local notation "L" => Laurent p D.Generic

variable {n : ℕ} {E : Type}
local notation "A" => WittVector p D.Generic

open Gauge Wall.Weather

private lemma total_fair (w : D.Places) :
    RowPivot.Total (WittVector.constantCoeff.comp
      ((fair p D w).comap Laurent.of).subtype) := by
  let H := (fair p D w).comap Laurent.of
  let f : H →+* D.Generic := WittVector.constantCoeff.comp H.subtype
  intro x y
  by_cases hx : x = 0
  · exact Or.inl ⟨0,by simp [hx]⟩
  by_cases hy : y = 0
  · exact Or.inr ⟨0,by simp [hy]⟩
  have key (x y : D.Generic) (hx : x ≠ 0) (hy : y ≠ 0)
      (le : D.ord w y ≤ D.ord w x) : ∃ a, x = f a * y := by
    have hm : x/y ∈ D.localRing w := by
      rw [D.mem_localRing, div_eq_mul_inv,D.ord_mul w hx (inv_ne_zero hy),D.ord_inv]
      linarith
    refine ⟨⟨WittVector.teichmuller p (x/y),teich_fair hm⟩,?_⟩
    exact (div_mul_cancel₀ _ hy).symm
  exact (le_total ..).imp (key x y hx hy) (key y x hy hx)


lemma Step.Modifies.sunny_adapter (w : D.Places) {s : Step n E} {x : Gauge n E L} {Y}
    (h : s.Modifies (Laurent.pu p D.Generic) (Coset.mk A x) Y) :
    ∃ a : Gauge n E A, (laurent a).Sunny D w ∧
      Coset.mk A (x * laurent a * s.diag (Laurent.pu p D.Generic)) = Y := by
  let H := (fair p D w).comap Laurent.of
  have hg (b : A) (hb : WittVector.constantCoeff b = 0) : (p : A) ∣ b := by
    exact (Witt.p_dvd b).mpr hb
  obtain ⟨a,ha,he⟩ := Step.adapter _ _ (total_fair w) hg (map_natCast _ _) h
  refine ⟨Gauge.map H.subtype a,?_ , he⟩
  change (Gauge.map (Laurent.of.comp H.subtype) a).Sunny _ _
  refine ⟨atop_map _ (fun b => b.2) _, detNoPole_one ?_⟩
  intro e
  rw [matrix_map,MatFamily.map_apply, ← RingHom.map_det,ha,map_one]

private lemma exists_sunny_aux (w : D.Places) {X : Coset n E A L} {m}
    (h : Coset.Hop (Laurent.pu p D.Generic) (Coset.mk A 1) X m) :
    ∃ x, Coset.mk A x = X ∧ x.Sunny D w := by
  induction h with
  | refl => exact ⟨_,rfl,.one⟩
  | tail _ e ih =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨a,ha,rfl⟩ := e.sunny_adapter w
    exact ⟨_,rfl,(hx.mul ha).mul (.diag _)⟩

lemma Coset.exists_sunny [Fintype E] (X : Coset n E A L) (w : D.Places) :
    ∃ x, Coset.mk A x = X ∧ x.Sunny D w := by
  obtain ⟨x,rfl⟩ := mk_surjective X
  obtain ⟨_,hx⟩ := x.exists_bounded
  exact exists_sunny_aux w hx.hop

end OAI.NumberTheory.Langlands.LatticeModifications
