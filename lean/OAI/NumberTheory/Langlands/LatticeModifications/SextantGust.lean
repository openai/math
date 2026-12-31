module

public import OAI.NumberTheory.Langlands.LatticeModifications.SeatWind
public import OAI.NumberTheory.Langlands.LatticeModifications.Polygon.Lay

/-!
# Gauges on arcs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace uAtlas
open _root_.OAI.NumberTheory.Langlands.Witt isoJet
variable [Finite E] {σ : E ≃ E} {m : ℕ∞} (h : Room w 1 m)

variable {x y : (uAtlas p k σ w 1) A} {r : ((action p k σ h).gd).arr A}

variable (b : Polygon w)

variable (p k σ w) in
abbrev atlasPath : (uAtlas p k σ w 1) ⟶ chain p k w := returnLeg.path ..

omit [Finite E] in
private lemma lat_shrink [PerfectRing A p] (d) (z : lat p k n A) :
    lat.lattice (shrinkBy d z) = shrinkBy d (lat.lattice z) := by
  symm; apply lat.lattice_eq
  rw [Lat.shrinkHom_pt.shrink,lat.pt_lattice]

variable (p k σ) in
omit [Finite E] in
lemma seatArc (v) : VertexSeat ((atlasPath p k w σ) ≫ b.orbit p k v) b.factor (lat.universal p k n) :=
  ⟨_,_,fun _ => lat_shrink ..⟩

variable (p k σ) in
omit [Finite E] in
lemma seatWest : VertexSeat ((atlasPath p k w σ) ≫ b.wake p k) b.factor (lat.universal p k n) := by
  obtain ⟨j,d,e⟩ := seatArc p k σ b (Fin.last _)
  refine ⟨j,-1+d,fun x => (lat_shrink ..).trans ?_⟩
  rw [shrinkBy_add,← e]; rfl

variable (p k σ) in
abbrev eastWind := seatWind h (seatArc p k σ b 0)
variable (p k σ) in
abbrev westWind := seatWind h (seatWest p k σ b)


variable [PerfectRing A p] (e : ((action p k σ h).gd).Edge r x y)

include e
lemma arc_gauge {g} (j : Imprint ((passportDry p k σ h).app r) g)
    (v) (t) :
    MatUnit.aut (g b.factor) t ∈ (b.arcLat y.path v).sub ↔ t ∈ (b.arcLat x.path v).sub := by
  have E : (b.arcLat x.path v).gauge _ = b.arcLat y.path v :=
    (seatArc p k σ b v).moveGauge h e j
  rw [← E,Lat.gauge,Lat.mem_transport_iff]
  simp

lemma lay_gauge {t : (b.dusk p k).obj x.path → (b.dawn p k).obj x.path}
    {t' : (b.dusk p k).obj y.path → (b.dawn p k).obj y.path}
    (ht : b.Lay x.path t)
    (et : ∀ v, t' ((westWind p k σ h b).act e v) = (eastWind p k σ h b).act e (t v)) :
    b.Lay y.path t' := by
  obtain ⟨g,j⟩ := imprint h.pos_one ((passportDry p k σ h).app r)
  intro i u hu
  have l : u.val ∈ ((lat.lattice ((b.wake p k).app x.path)).gauge (g b.factor)).sub :=
    by rw [show (lat.lattice ((b.wake p k).app x.path)).gauge (g b.factor) =
      lat.lattice ((b.wake p k).app y.path) from (seatWest p k σ b).moveGauge h e j]; exact u.2
  rw [Lat.gauge,Lat.mem_transport] at l
  obtain ⟨v,hv,s⟩ := l
  obtain ⟨u',tu,s'⟩ := seatLift h (seatWest p k σ b) e j ⟨v,hv⟩
  obtain rfl : u' = u := Subtype.ext (s'.trans s)
  obtain ⟨z,tz,hz⟩ := ht i ⟨v,hv⟩ ((arc_gauge h b e j _ v).mp (by rw [s]; exact hu))
  obtain ⟨z',tz',hz'⟩ := seatLift h (seatArc p k σ b 0) e j z
  exact ⟨z',(congrArg t' tu.symm).trans ((et _).trans ((congrArg _ tz).trans tz')),
    hz'.symm ▸ (arc_gauge h b e j _ _).mpr hz⟩

lemma horizon_gauge (t) :
    (b.horizon p k).app y.path ((westWind p k σ h b).act e t) =
      (eastWind p k σ h b).act e ((b.horizon p k).app x.path t) := by
  obtain ⟨g,j⟩ := imprint h.pos_one ((passportDry p k σ h).app r)
  obtain ⟨v,rfl⟩ := lat.residue_surj (lat.pt_lattice ((b.wake p k).app x.path)) t
  have hw := b.reaches p k A x.path _ v.2
  rw [Lat.scale_one] at hw
  obtain ⟨v',tv,hv⟩ := seatLift h (seatWest p k σ b) e j v
  obtain ⟨u,tu,hu⟩ := seatLift h (seatArc p k σ b 0) e j ⟨_,hw⟩
  exact (congrArg ((b.horizon p k).app y.path) tv).trans
    (((b.horizon_residue (x := y.path) _ _ v' u (by
      rw [hu,hv]; simp only [Nat.cast_smul_eq_nsmul,map_nsmul])).trans tu.symm).trans
    (congrArg _ (b.horizon_residue _ _ v ⟨_,hw⟩ rfl).symm))

end OAI.NumberTheory.Langlands.LatticeModifications.uAtlas
