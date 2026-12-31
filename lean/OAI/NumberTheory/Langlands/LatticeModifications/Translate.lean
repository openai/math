module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.JBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction

/-! # Rational translations of marked chains -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

namespace Lat

variable (g : MatUnit n (Laurent p k))

local notation "i" => algebraMap (Laurent p k) (Ghost p k)

lemma laurent_gauge_std_bound :
    ∃ a : ℕ, shrinkBy a (gauge (MatUnit.map i g) (std p n k)) ≤ std p n k := by
  obtain ⟨⟨_, a, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite
    (Submonoid.powers (p : WittVector p k))
    (fun x : Fin n × Fin n => g.val x.1 x.2)
  have h' : ∀ s t, ∃ b : WittVector p k,
      algebraMap _ _ b = (p : Ghost p k) ^ a * i (g.val s t) := by
    intro s t
    obtain ⟨b, hb⟩ := h (s,t)
    refine ⟨b, ?_⟩
    rw [IsScalarTower.algebraMap_apply _ (Laurent p k), hb, Algebra.smul_def]
    simp
  choose b hb using h'
  refine ⟨a, (shrink_le ..).mpr ?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := (mem_transport ..).mp hx
  choose z hz using (mem_std.mp hy)
  rw [mem_std, scale_nat, MatUnit.aut_apply]
  intro s
  refine ⟨∑ t, b s t * z t, ?_⟩
  change _ = (p : WittVector p k)^a • ∑ t, i (g.val s t) * y t
  simp [Algebra.smul_def, Finset.mul_sum, hb, hz, mul_assoc]

lemma laurent_gauge_commens :
    Commens (gauge (MatUnit.map i g) (std p n k)) (std p n k) := by
  obtain ⟨a,h⟩ := laurent_gauge_std_bound g
  obtain ⟨b,h'⟩ := laurent_gauge_std_bound g⁻¹
  have H := (shrinkHom_gauge (MatUnit.map i g)).mono h'
  rw [(shrinkHom_gauge _).shrink, ← gauge_mul, ← map_mul, mul_inv_cancel, map_one,
    gauge_one] at H
  exact ⟨a+b, (shrinkBy_anti _ (by omega : (a : ℤ) ≤ (a+b : ℕ))).trans h,
    (shrinkBy_anti _ (by omega : (b : ℤ) ≤ (a+b : ℕ))).trans H⟩

end Lat

abbrev unitAlg (k : Type) [CommRing k] := CommAlgCat.of k k

def unitMap (A : CommAlgCat.{0} k) : unitAlg k ⟶ A :=
  CommAlgCat.ofHom (Algebra.ofId k A)

lemma unitMap_comp (f : A ⟶ B) : unitMap A ≫ f = unitMap B := by
  ext

variable {σ : Equiv.Perm E}

namespace J

def ghost : J p k n σ →* Gauge n E (Ghost p k) :=
  (Gauge.map (algebraMap _ _)).comp gauge

lemma ghost_map (j : J p k n σ) [PerfectRing A p] :
    Gauge.map (Ghost.map (algebraMap k A)) j.ghost =
      (j.map (algebraMap k A)).ghost :=
  funext fun _ => Units.ext (Matrix.ext fun _ _ => Ghost.map_laurent _ _)

lemma ghost_fixed (j : J p k n σ) :
    Gauge.shiftMap σ (Ghost.map (pfrob k p)) j.ghost = j.ghost := by
  have e :
      Gauge.shiftMap σ (Ghost.map (pfrob k p)) j.ghost =
      Gauge.map (algebraMap _ _) (Gauge.shiftMap σ Laurent.frob.toRingHom j.gauge) :=
    funext fun _ => Units.ext (Matrix.ext fun _ _ => Ghost.map_laurent _ _)
  rw [e, fixed]
  rfl

def point (A : CommAlgCat.{0} k) : J p k n σ →* ghostGauge p k n E A :=
  (Gr.mapHom _ (unitMap A)).comp (ghostGauge.pt.comp ghost)

lemma point_map (j : J p k n σ) (φ : A ⟶ B) :
    (ghostGauge p k n E).map φ (point A j) = point B j := by
  change (ghostGauge p k n E).map φ ((ghostGauge p k n E).map (unitMap A) _) = _
  rw [← Space.map_comp, unitMap_comp]
  rfl

lemma point_eq (j : J p k n σ) [PerfectRing A p] :
    point A j = ghostGauge.pt (j.map (algebraMap k A)).ghost := by
  rw [← ghost_map]; exact (ghostGauge.pt_map (unitMap A) j.ghost).symm

def translateOn {X : Space k} (j : J p k n σ) (a : Gr.Ac (ghostGauge p k n E) X) :
    X ⟶ X where
  app x := a.act (point _ j) x
  naturality φ x := by rw [a.natural, point_map]

end J

namespace lat

def translate (j : J p k n σ) (i : E) : lat p k n ⟶ lat p k n :=
  j.translateOn (ghostAc p k n i)

lemma translate_pt [PerfectRing A p] (j : J p k n σ) (i : E) (L : Lat p n A) :
    (translate j i).app L.pt =
    (L.gauge ((j.map (algebraMap k A)).ghost i)).pt := by
  unfold translate J.translateOn
  dsimp
  rw [J.point_eq, ghost_pt]

lemma frob_translate (j : J p k n σ) (i : E) :
    translate j (σ.symm i) ≫ frob p k n 1 = frob p k n 1 ≫ translate j i := by
  refine hom_ext fun A _ L => ?_
  simp only [comp_app, frob_pt, translate_pt, Lat.map_gauge, pfrobPow_one]
  congr 2
  exact congrFun ((j.map (algebraMap k A)).ghost_fixed) i

end lat

namespace latSpace

def translate (j : J p k n σ) : latSpace p k n E ⟶ latSpace p k n E :=
  j.translateOn (ghostAc p k n E)

lemma F_translate (j : J p k n σ) :
    translate j ≫ F p k n 1 σ = F p k n 1 σ ≫ translate j :=
  Space.hom_ext fun _ L => funext fun i =>
    congrArg (fun g => Hom.app g (L (σ.symm i))) (lat.frob_translate j i)


lemma shrinkHom_translate (j : J p k n σ) :
    ShrinkHom ((translate j).app (A := A)) :=
  shrinkHom_ghost _

lemma translate_std [Finite E] (j : J p k n σ) :
    Commens ((translate j).app (std p n E A)) (std p n E A) := by
  let u := unitMap A
  rw [← map_std u, (translate j).naturality]
  refine Commens.map (Commens.pi fun i => ?_) (shrinkHom_map _)
  change Commens ((lat.translate j i).app (lat.std p n (unitAlg k))) (lat.std ..)
  rw [← Lat.pt_std, lat.translate_pt]
  exact Commens.map (Lat.laurent_gauge_commens _) Lat.shrinkHom_pt

end latSpace

variable {w : List (Step n E)}

namespace chain

def translate (j : J p k n σ) (w : List (Step n E)) : chain p k w ⟶ chain p k w :=
  j.translateOn (ghostAc p k w)

end chain

lemma IsMarked.translate [Finite E] (j : J p k n σ) {x : chain p k w A} (h : IsMarked σ x) :
    IsMarked σ ((chain.translate j w).app x) where
  equation := by
    change (latSpace.translate j).app x.src = _
    rw [h.equation]
    exact congrArg (fun g => Hom.app g x.tgt) (latSpace.F_translate j).symm
  finite := (h.finite.map (latSpace.shrinkHom_translate j)).trans (latSpace.translate_std j)

namespace marked

variable [Finite E]

def translate (j : J p k n σ) (w : List (Step n E)) : marked p k σ w ⟶ marked p k σ w where
  app x := ⟨_, (isMarked x).translate j⟩
  naturality φ x := Subtype.ext ((chain.translate j w).naturality φ x.val)


lemma translate_one :
    translate (1 : J p k n σ) w = 𝟙 _ := by
  refine Space.hom_ext fun _ x => Subtype.ext ?_
  change (chain.ghostAc p k w).act (J.point _ (1 : J p k n σ)) x.val = x.val
  rw [map_one, Gr.Ac.one_act]

lemma translate_mul (i j : J p k n σ) :
    translate (i * j) w = translate j w ≫ translate i w := by
  refine Space.hom_ext fun _ x => Subtype.ext ?_
  change (chain.ghostAc p k w).act (J.point _ (i*j)) x.val = _
  rw [map_mul, Gr.Ac.mul_act]; rfl

instance (j : J p k n σ) : IsIso (translate j w) :=
  ⟨translate j⁻¹ w, by rw [← translate_mul, inv_mul_cancel, translate_one],
    by rw [← translate_mul, mul_inv_cancel, translate_one]⟩

end marked
end OAI.NumberTheory.Langlands.LatticeModifications
