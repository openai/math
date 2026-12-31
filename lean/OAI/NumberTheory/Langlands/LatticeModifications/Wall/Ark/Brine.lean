module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark.Basin
public import OAI.NumberTheory.Langlands.Backdrop
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor

/-! Temper and balance pass up to a larger perfected curve field. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark

open AlgebraicGeometry.Langlands
open CategoryTheory Shape _root_.OAI.NumberTheory.Langlands.Witt
section
variable {k : Type} [Field k] [IsAlgClosed k] {D E : CFF.FunctionField k}
  (f : D.Gen ⟶ E.Gen)

lemma carry (v : E.Places) :
    ∃ (w : D.Places) (g : D.Loc w ⟶ E.Loc v), g ≫ E.locGen v = D.locGen w ≫ f :=
  beneath f (E.perfectPlace v)

private lemma ordCarry (v : E.Places) : ∃ w : D.Places, ∀ x,
    0 ≤ D.ord w x → 0 ≤ E.ord v (f x) := by
  obtain ⟨w,g,h⟩ := carry f v
  refine ⟨w,fun x hx => (E.mem_localRing v).mp ?_⟩
  let y : D.Loc w := ⟨x,(D.mem_localRing w).mpr hx⟩
  change (D.locGen w ≫ f) y ∈ E.localRing v
  rw [← h]
  exact (g y).2

private lemma lowerCarry (v : E.Places) : ∃ w : D.Places, ∀ c, ∃ d, ∀ x,
    c ≤ D.ord w x → d ≤ E.ord v (f.hom x) := by
  obtain ⟨w,h⟩ := ordCarry f v
  refine ⟨w,fun c => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (-c)
  let t := D.incl (CFF.Place.param w) ^ n
  have ht : t ≠ 0 := pow_ne_zero n ((map_ne_zero D.incl).mpr (CFF.Place.coe_param_ne_zero w))
  refine ⟨min 0 (-E.ord v (f.hom t)),fun x hx => ?_⟩
  by_cases e : x = 0
  · subst x; rw [map_zero,E.ord_zero]; exact min_le_left _ _
  refine (min_le_right _ _).trans ?_
  rw [neg_le_iff_add_nonneg', ← E.ord_mul v ((map_ne_zero f.hom).mpr ht) ((map_ne_zero f.hom).mpr e),
      ← map_mul]
  apply h
  rw [D.ord_mul w ht e,D.ord_pow,D.ord_incl,CFF.Place.ord_param,Int.cast_one,mul_one]
  exact neg_le_iff_add_nonneg'.mp ((neg_le.mp hn.le).trans hx)

variable {p : ℕ} [Fact p.Prime] [CharP k p]

private lemma noPole {x : Laurent p D.Generic} (h : x.NoPole D) :
    (Laurent.map f.hom.toRingHom x).NoPole E := by
  intro v i
  obtain ⟨w,e⟩ := ordCarry f v
  rw [Laurent.digit_map]
  exact e _ (h w i)

private lemma temper {x : Laurent p D.Generic} (h : x.Temper D) :
    (Laurent.map f.hom.toRingHom x).Temper E := by
  intro v
  obtain ⟨w,e⟩ := lowerCarry f v
  obtain ⟨c,hc⟩ := h w
  obtain ⟨d,hd⟩ := e c
  exact ⟨d,fun i => by rw [Laurent.digit_map]; exact hd _ (hc i)⟩

variable {n : ℕ} {I : Type} {x : Gauge n I (Laurent p D.Generic)}

private lemma gaugeTemper (h : x.Temper D) :
    (Gauge.map (Laurent.map f.hom.toRingHom) x).Temper E := by
  constructor
  · intro e i j; rw [Gauge.matrix_map]; exact temper f (h.1 e i j)
  · intro e i j; rw [← map_inv,Gauge.matrix_map]; exact temper f (h.2 e i j)

private lemma detNoPole (h : x.DetNoPole D) :
    (Gauge.map (Laurent.map f.hom.toRingHom) x).DetNoPole E := by
  constructor
  · intro e; rw [Gauge.matrix_map]
    have hh := noPole f (h.1 e)
    rw [RingHom.map_det] at hh
    exact hh
  · intro e; rw [← map_inv,Gauge.matrix_map]
    have hh := noPole f (h.2 e)
    rw [RingHom.map_det] at hh
    exact hh

end

variable {R : Roster} {S : Shape R} {D E : CFF.FunctionField R.k}
  (f : D.Gen ⟶ E.Gen) {x : S.Score D.Generic}

lemma temperCarry (h : x.Temper D) : (x.map f.hom.toRingHom).Temper E where
  before i j := by
    have hh := gaugeTemper f (h.before i j)
    rw [← Gauge.laurent_map] at hh
    exact hh
  last i := by
    have hh := gaugeTemper f (h.last i)
    rw [← Gauge.laurent_map] at hh
    exact hh
  close i := gaugeTemper f (h.close i)

lemma balanceCarry (h : x.Balanced D) : (x.map f.hom.toRingHom).Balanced E := by
  intro i j
  unfold Score.map
  rw [Tags.Framed.map_post]
  exact detNoPole f (h i j)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ark
