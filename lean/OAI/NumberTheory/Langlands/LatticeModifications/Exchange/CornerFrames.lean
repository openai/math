module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Separation

/-!
# Corner frames; perturbed corners

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

variable {n : ℕ} {E : Type}

variable {p : ℕ} {K : Type} [Fact p.Prime] [NormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

open Tags _root_.OAI.NumberTheory.Langlands.Witt
open _root_.WittVector (teichmuller)

variable {t : unitBall K} {s : ℝ} {γ α γ' α' : Tag p K}
variable {x y : Step n E}
variable {d : Square n E (WittVector p (unitBall K))} {f g u v : Gauge n E (Frame p K)}

local notation "A" => WittVector p (unitBall K)
local notation "R" => Frame p K
local notation "G" => Gauge.map (algebraMap A R)
local notation "L(" t ")" => -Real.log ‖t‖

/-- Integral comparison matrices in four corners, oriented to give a square. -/
structure Square.Encloses (d : Square n E A) (x y : Step n E) (γ α : Tag p K)
    (f g₀ u v : Gauge n E R) : Prop where
  g : f * x.diag γ.z * G d.g = g₀
  a : f * G d.a = u
  b : u * y.diag α.z * G d.b = v
  c : v * x.diag γ.z * G d.c = g₀ * y.diag α.z

lemma exists_encloses
    (hg : Coset.mk A (f * x.diag γ.z) = Coset.mk A g)
    (ha : Coset.mk A f = Coset.mk A u)
    (hb : Coset.mk A (u * y.diag α.z) = Coset.mk A v)
    (hc : Coset.mk A (v * x.diag γ.z) = Coset.mk A (g * y.diag α.z)) :
    ∃ d : Square n E A, d.Encloses x y γ α f g u v := by
  rw [Coset.mk_eq_mk] at hg ha hb hc
  obtain ⟨g', hg⟩ := hg
  obtain ⟨a, ha⟩ := ha
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := hc
  exact ⟨⟨g', a, b, c⟩, hg, ha, hb, hc⟩

lemma Square.Encloses.swap (h : d.Encloses x y γ α f g u v) :
    d.swap.Encloses y x α γ u v f g := by
  refine ⟨h.b, ?_, h.g, ?_⟩
  · change u * G d.a⁻¹ = _
    rw [← h.a, map_inv, mul_inv_cancel_right]
  · change _ * G d.c⁻¹ = _
    rw [← h.c, map_inv, mul_inv_cancel_right]

lemma Square.Encloses.valid (h : d.Encloses x y γ α f g u v) :
    d.Valid x y γ.α α.α := by
  apply (Square.valid_map_iff (f := (algebraMap A R)) Frame.algebraMap_injective).mp
  apply (Square.valid_unit_iff (u := γ.z) (v := α.z)).mpr
  apply mul_left_cancel (a := f)
  simp only [Square.map, ← mul_assoc, h.g, h.a, h.b, h.c]

lemma reverse {X Y : Coset n E A R} {z} (h : x.Modifies z X Y) :
    x.rev.Modifies z Y X := by
  obtain ⟨g, rfl, rfl⟩ := h
  exact ⟨_, rfl, by rw [Step.diag_rev, mul_inv_cancel_right]⟩

lemma retag {X Y' : Coset n E A R} (h : x.Modifies γ'.z X Y')
    (hg : γ.α - γ'.α ∈ integralDepth p K s) :
    ∃ Y, x.Modifies γ.z X Y ∧ Coset.Close (depth p K s) Y' Y := by
  obtain ⟨w, rfl, rfl⟩ := h
  refine ⟨_, ⟨w, rfl, rfl⟩, .symm <| Coset.close_mk_of_congr ?_⟩
  rw [Gauge.Congr, map_mul, map_mul, x.map_diag, x.map_diag]
  congr 2
  ext
  apply Ideal.Quotient.eq.mpr
  change algebraMap A R γ.α - algebraMap A R γ'.α ∈ _
  rw [← map_sub]
  exact map_depth_iff.mpr hg

/-- Perturbed corners. Loss controlled only by separation of the original pair. -/
lemma ActualKit.corner_perturb (kit : ActualKit)
    (h : Separates γ α t)
    {X X' Y Y' Z Z' : Coset n E A R}
    (hY : x.Modifies γ.z X Y) (hZ : y.Modifies α.z X Z)
    (hY' : x.Modifies γ'.z X' Y') (hZ' : y.Modifies α'.z X' Z')
    (hs : L(t) < s)
    (hg : γ.α - γ'.α ∈ integralDepth p K s)
    (ha : α.α - α'.α ∈ integralDepth p K s)
    (hYY' : Coset.Close (depth p K s) Y Y')
    (hZZ' : Coset.Close (depth p K s) Z Z') :
    Coset.Close (depth p K (s - L(t))) X X' := by
  obtain ⟨_, hYr, eY⟩ := retag hY' hg
  obtain ⟨_, hZr, eZ⟩ := retag hZ' ha
  exact kit.corner h hY hZ hYr hZr hs (hYY'.trans eY) (hZZ'.trans eZ)

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
