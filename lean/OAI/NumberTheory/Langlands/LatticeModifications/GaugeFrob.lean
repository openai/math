module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction
public import OAI.NumberTheory.Langlands.LatticeModifications.LatFrob

/-! # Frobenius relabelling of gauges -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

section Affine

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {E E' E'' : Type}
  {R S : Type} [CommRing R] [CommRing S]
  [ZeroCast R p] [PerfectRing R p] [ZeroCast S p] [PerfectRing S p]
  (d : ℤ) (σ : E ≃ E')

@[expose] def Lats.frob (L : Lats p n E R) : Lats p n E' R :=
  fun i => L.map (pfrobPow R p d) (σ.symm i)

@[expose] def Gauge.ghostFrob :
    Gauge n E (Ghost p R) →* Gauge n E' (Ghost p R) where
  toFun g i := Gauge.map (Ghost.map (pfrobPow R p d)) g (σ.symm i)
  map_one' := funext fun i => by rw [map_one]; rfl
  map_mul' _ _ := funext fun i => by rw [map_mul]; rfl

lemma Lats.frob_gauge (L : Lats p n E R) (g) :
    (L.gauge g).frob d σ = (L.frob d σ).gauge (Gauge.ghostFrob d σ g) :=
  funext fun i => congrFun (Lats.map_gauge g (pfrobPow R p d) L) (σ.symm i)


lemma Lats.map_frob (L : Lats p n E R) (f : R →+* S) :
    (L.frob d σ).map f = (L.map f).frob d σ := by
  funext i
  change ((L (σ.symm i)).map (pfrobPow ..)).map _ =
    ((L (σ.symm i)).map f).map _
  rw [← Lat.map_comp, ← Lat.map_comp]
  exact congrArg (fun t => (L _).map t) (RingHom.ext fun _ => map_pfrobPow ..)

lemma Gauge.map_ghostFrob (g : Gauge n E (Ghost p R)) (f : R →+* S) :
    map (Ghost.map f) (ghostFrob d σ g) =
      ghostFrob d σ (map (Ghost.map f) g) := by
  have h : f.comp (pfrobPow R p d) = (pfrobPow S p d).comp f :=
    RingHom.ext fun _ => map_pfrobPow ..
  funext i
  change map (Ghost.map f) (map (Ghost.map (pfrobPow R p d)) g) (σ.symm i) =
    map (Ghost.map (pfrobPow S p d)) (map (Ghost.map f) g) _
  rw [← map_comp_apply, ← map_comp_apply, ← Ghost.map_comp, ← Ghost.map_comp, h]

lemma Gauge.ghostFrob_refl (g : Gauge n E (Ghost p R)) :
    ghostFrob 0 (Equiv.refl E) g = g := by
  funext i
  change map (Ghost.map (pfrobPow R p 0)) g i = _
  simp


lemma Gauge.ghostFrob_trans (g : Gauge n E (Ghost p R)) (d') (τ : E' ≃ E'') :
    ghostFrob (d'+d) (σ.trans τ) g = ghostFrob d' τ (ghostFrob d σ g) := by
  funext i
  change map (Ghost.map (pfrobPow R p (d'+d))) g (σ.symm (τ.symm i)) =
    map (Ghost.map (pfrobPow R p d')) (map (Ghost.map (pfrobPow R p d)) g)
      (σ.symm (τ.symm i))
  rw [pfrobPow_add, Ghost.map_comp, map_comp_apply]

end Affine

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}
  {E' E'' : Type} (d : ℤ) (σ : E ≃ E')

@[simp] lemma latSpace.F_pt [PerfectRing A p] (L : Lats p n E A) :
    (F p k n d σ).app L.pt = (L.frob d σ).pt :=
  funext fun i => lat.frob_pt d (L (σ.symm i))

namespace ghostGauge

private lemma Fn [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B) (g : Gauge n E (Ghost p A)) :
    pt (Gauge.ghostFrob d σ (Gauge.map (Ghost.map φ.hom.toRingHom) g)) =
      (ghostGauge ..).map φ (pt (Gauge.ghostFrob d σ g)) := by
  rw [← pt_map, Gauge.map_ghostFrob]

variable (p k n) in
def F : ghostGauge p k n E ⟶ ghostGauge p k n E' :=
  (onPerfect ..).lift (fun g => pt (Gauge.ghostFrob d σ g)) (fun φ g => Fn d σ φ g)

@[simp] lemma F_pt [PerfectRing A p] (g : Gauge n E (Ghost p A)) :
    (F p k n d σ).app (pt g) = pt (Gauge.ghostFrob d σ g) := by
  change (F p k n d σ).app ((onPerfect ..).point g) = _
  unfold F
  erw [OnPerfect.lift_point]

lemma hom_ext {X : Space k} [ZariskiSep X] {f g : ghostGauge p k n E ⟶ X}
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] a,
      f.app (A := A) (pt a) = g.app (pt a)) : f = g :=
  (onPerfect ..).hom_ext h

@[simp] lemma F_refl : F p k n 0 (Equiv.refl E) = 𝟙 _ :=
  hom_ext (by intros; simp [Gauge.ghostFrob_refl])

lemma F_trans (d' : ℤ) (τ : E' ≃ E'') :
    F p k n (d'+d) (σ.trans τ) = F p k n d σ ≫ F p k n d' τ :=
  hom_ext (by intros; simp [Gauge.ghostFrob_trans])

@[reassoc (attr := simp)] lemma F_symm :
    F p k n d σ ≫ F p k n (-d) σ.symm = 𝟙 _ := by
  rw [← F_trans]; simp

@[reassoc (attr := simp)] lemma symm_F :
    F p k n (-d) σ.symm ≫ F p k n d σ = 𝟙 _ := by
  rw [← F_trans]; simp

instance : IsIso (F p k n d σ) := ⟨_, F_symm .., symm_F ..⟩

end ghostGauge
end OAI.NumberTheory.Langlands.LatticeModifications
