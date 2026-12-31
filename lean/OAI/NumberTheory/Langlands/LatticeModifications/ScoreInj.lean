module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Score
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil

/-!
# Rational strings and injective maps
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt AG

section

variable {n p : ℕ} {E R S : Type} [Fact p.Prime]
  [CommRing R] [PerfectRing R p] [ZeroCast R p]
  [CommRing S] [PerfectRing S p] [ZeroCast S p]
  {f : R →+* S}

namespace Gauge

lemma bounded_laurent_map_iff (hf : Function.Injective f) (x : Gauge n E (Laurent p R)) (a) :
    Bounded (map (Laurent.map f) x) a ↔ x.Bounded a := by
  refine ⟨?_, fun h => h.map f⟩
  rw [Bounded, ← map_inv]
  exact fun h => ⟨fun e i j => (Laurent.fil_map_iff hf).mp (h.1 e i j),
    fun e i j => (Laurent.fil_map_iff hf).mp (h.2 e i j)⟩

end Gauge

namespace Coset

lemma rational_map_injective (hf : Function.Injective f) :
    Function.Injective (map (WittVector.map (p := p) f) (Laurent.map f)
      (Laurent.map_of f) (n := n) (E := E)) := by
  intro x y
  cases x; cases y; rename_i u v
  rw [map_mk, map_mk, mk_eq_mk, mk_eq_mk]
  rintro ⟨g,hg⟩
  have h : Gauge.Bounded (u⁻¹ * v) 0 := by
    rw [← Gauge.bounded_laurent_map_iff hf, map_mul, map_inv, ← hg, inv_mul_cancel_left]
    exact Gauge.bounded_laurent g
  obtain ⟨a,ha⟩ := Gauge.bounded_zero_iff.mp h
  exact ⟨a, mul_eq_of_eq_inv_mul ha⟩

end Coset
end

namespace Wall.Shape.RatStrings

variable {R : Roster} {S : Shape R}
  {A B : Type}
  [CommRing A] [PerfectRing A R.p] [ZeroCast A R.p]
  [CommRing B] [PerfectRing B R.p] [ZeroCast B R.p]

lemma map_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (map (S := S) f) := by
  intro x y h
  funext i
  apply Tags.String.ext
  · funext j
    exact Coset.rational_map_injective hf (congrArg (fun a => (a i).lat j) h)
  · funext j
    exact Coset.rational_map_injective hf (congrArg (fun a => (a i).aux j) h)

end Wall.Shape.RatStrings
end OAI.NumberTheory.Langlands.LatticeModifications
