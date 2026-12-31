module

public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeLaws
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect
import OAI.NumberTheory.Langlands.LatticeModifications.FrameGhost

/-! # Congruence laws on internal gauges -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}

private lemma lat.back_le {x y : lat p k n (core p A)}
    (h : (lat ..).map (core.proj p A) x ≤ (lat ..).map (core.proj p A) y) :
    ZLocal A (fun φ => (lat ..).map (core.map p φ) x ≤ (lat ..).map (core.map p φ) y) := by
  obtain ⟨x,rfl⟩ := Lat.pt_surjective x
  obtain ⟨y,rfl⟩ := Lat.pt_surjective y
  apply (lat.local_of_eta_le (x := x) (y := y) ?_).mono
  · intro B φ hh
    erw [← Lat.pt_map, ← Lat.pt_map]
    exact Lat.pt_le.mpr hh
  · erw [← (Lat.onPerfect ..).proj_point, ← (Lat.onPerfect ..).proj_point]
    exact h

namespace latSpace
variable [Finite E]

lemma lift_le {x y : latSpace p k n E (core p A)}
    (h : (latSpace ..).map (core.proj p A) x ≤ (latSpace ..).map (core.proj p A) y) :
    ZLocal A (fun φ => (latSpace ..).map (core.map p φ) x ≤
      (latSpace ..).map (core.map p φ) y) :=
  ZLocal.all fun i => lat.back_le (x := x i) (y := y i) (h i)


lemma lift_within {x y : latSpace p k n E (core p A)} {a}
    (h : Within a ((latSpace ..).map (core.proj p A) x)
      ((latSpace ..).map (core.proj p A) y)) :
    ZLocal A (fun φ => Within a ((latSpace ..).map (core.map p φ) x)
      ((latSpace ..).map (core.map p φ) y)) := by
  rcases h with ⟨h,g⟩
  rw [← (shrinkHom_map _).shrink] at h g
  refine ((lift_le h).and (lift_le g)).mono ?_
  rintro _ φ ⟨h,g⟩
  rw [(shrinkHom_map _).shrink] at h g
  exact ⟨h,g⟩

open isoJet

namespace SameJet

variable {L M : latSpace p k n E A} {x y z : ghostGauge p k n E A}

@[refl] lemma refl (l) (L : latSpace p k n E A) (x) : SameJet l L x x := rfl
@[symm] lemma symm (h : SameJet l L x y) : SameJet l L y x := Eq.symm h
lemma trans (h : SameJet l L x y) (h' : SameJet l L y z) : SameJet l L x z := Eq.trans h h'

lemma map (h : SameJet l L x y) (φ : A ⟶ B) :
    SameJet l ((latSpace ..).map φ L) ((ghostGauge ..).map φ x) ((ghostGauge ..).map φ y) := by
  rw [SameJet, ← map_ofGauge, ← map_ofGauge, h]

lemma lower (h : SameJet l L x y) (e : m ≤ l) : SameJet m L x y := by
  rw [SameJet, ← lower_ofGauge _ _ e, ← lower_ofGauge L y e, h]


lemma tgt (h : SameJet l L x y) : (ghostAc ..).act x L = (ghostAc ..).act y L := by
  rw [← tgt_ofGauge (l := l), ← tgt_ofGauge (l := l), h]

lemma inv (h : SameJet l L x y) :
    SameJet l ((ghostAc ..).act x L) x⁻¹ y⁻¹ := by
  rw [SameJet, ← reverse_ofGauge, h, h.tgt, reverse_ofGauge]

lemma mul {g g'} (h : SameJet l L x y) (hg : SameJet l ((ghostAc ..).act x L) g g') :
    SameJet l L (g*x) (g'*y) := by
  unfold SameJet at *
  rw [← follow_ofGauge L x ((ghostAc ..).act x L) g (by simp)]
  simp only [h, hg, follow_ofGauge]

lemma local_of (h : ZLocal A (fun φ => SameJet l ((latSpace ..).map φ L)
    ((ghostGauge ..).map φ x) ((ghostGauge ..).map φ y))) :
    SameJet l L x y :=
  ZariskiSep.eq_of_locEq (h.mono fun _ h => by rw [map_ofGauge,map_ofGauge]; exact h)

lemma back {L : latSpace p k n E (core p A)} {x y : ghostGauge p k n E (core p A)}
    (h : SameJet l ((latSpace ..).map (core.proj p A) L)
      ((ghostGauge ..).map (core.proj p A) x) ((ghostGauge ..).map (core.proj p A) y)) :
    ZLocal A (fun φ => SameJet l ((latSpace ..).map (core.map p φ) L)
      ((ghostGauge ..).map (core.map p φ) x) ((ghostGauge ..).map (core.map p φ) y)) := by
  simp only [SameJet, ← map_ofGauge] at h ⊢
  exact PerfectLocal.back_eq p h


private lemma nearby_perfect [PerfectRing A p] (h : SameJet l L x y)
    {a} (w : Within a L M) (le : m + a + a ≤ l) :
    SameJet m M x y := by
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective L
  obtain ⟨M,rfl⟩ := Lats.pt_bijective.surjective M
  obtain ⟨x,rfl⟩ := ghostGauge.pt_bijective.surjective x
  obtain ⟨y,rfl⟩ := ghostGauge.pt_bijective.surjective y
  rw [sameJet_pt] at h ⊢
  refine h.nearby ?_ le
  rcases w with ⟨f,b⟩
  rw [← Lats.shrinkHom_pt.shrink,Lats.pt_le] at f b
  exact ⟨f,b⟩

private lemma nearby_core {L M : latSpace p k n E (core p A)}
    {x y : ghostGauge p k n E (core p A)}
    (h : SameJet l ((latSpace ..).map (core.proj p A) L)
      ((ghostGauge ..).map (core.proj p A) x) ((ghostGauge ..).map (core.proj p A) y))
    {a} (w : Within a ((latSpace ..).map (core.proj p A) L)
      ((latSpace ..).map (core.proj p A) M))
    (le : m + a + a ≤ l) :
    SameJet m ((latSpace ..).map (core.proj p A) M)
      ((ghostGauge ..).map (core.proj p A) x) ((ghostGauge ..).map (core.proj p A) y) := by
  refine local_of ((h.back.and (lift_within w)).mono ?_)
  rintro B φ ⟨h,w⟩
  simpa only [← Space.map_comp, core.map_proj] using
    ((nearby_perfect h w le).map (core.proj p B))


/-- Changing lattice costs twice the distance bound. -/
lemma nearby (h : SameJet l L x y)
    {a} (w : Within a L M) (le : m + a + a ≤ l) :
    SameJet m M x y := by
  have J := (PerfectLocal.zarEquiv (p := p) (X := latSpace p k n E)).surj
  have G := (PerfectLocal.zarEquiv (p := p) (X := ghostGauge p k n E)).surj
  refine local_of ((((J L).and (J M)).and ((G x).and (G y))).mono ?_)
  rintro B φ ⟨⟨⟨L,hL⟩,⟨M,hM⟩⟩,⟨x,hx⟩,⟨y,hy⟩⟩
  have h' := h.map φ
  have w' := w.map (shrinkHom_map φ)
  rw [← hL, ← hx, ← hy] at h'
  rw [← hL, ← hM] at w'
  rw [← hM, ← hx, ← hy]
  exact nearby_core h' w' le

end SameJet
end latSpace
end OAI.NumberTheory.Langlands.LatticeModifications
