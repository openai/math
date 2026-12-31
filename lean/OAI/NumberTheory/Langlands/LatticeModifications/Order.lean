module

public import OAI.NumberTheory.Langlands.LatticeModifications.LatSpace
public import OAI.NumberTheory.Langlands.LatticeModifications.Lat.Scale

/-! # Order and scaling on the lattice space -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {A B : CommAlgCat.{0} k}

namespace lat

/-- Present by lattices over the perfect core. -/
abbrev Raw (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) := (Lat.onPerfect p k n).raw

variable (p k n) in
/-- Presentation map. -/
abbrev eta : Raw p k n ⟶ lat p k n := (Raw p k n).toSheafify

instance : PartialOrder (Raw p k n A) :=
  inferInstanceAs (PartialOrder (Lat p n (core p A)))

instance : ShrinkAction (Raw p k n A) :=
  inferInstanceAs (ShrinkAction (Lat p n (core p A)))

lemma rawMap_shrinkHom (φ : A ⟶ B) : ShrinkHom ((Raw p k n).map φ) :=
  Lat.shrinkHom_map _

lemma zar_eta : ZarEquiv (eta p k n) := (Raw p k n).zarEquiv_toSheafify

def PreLe (x y : lat p k n A) : Prop :=
  ∃ u v, (eta p k n).app u = x ∧ (eta p k n).app v = y ∧ u ≤ v

lemma PreLe.map {x y : lat p k n A} (h : PreLe x y) (φ : A ⟶ B) :
    PreLe ((lat p k n).map φ x) ((lat p k n).map φ y) := by
  obtain ⟨u, v, rfl, rfl, h⟩ := h
  rw [← Hom.naturality, ← Hom.naturality]
  exact ⟨_, _, rfl, rfl, (rawMap_shrinkHom φ).mono h⟩

instance : LE (lat p k n A) where
  le x y := ZLocal A fun φ => PreLe ((lat p k n).map φ x) ((lat p k n).map φ y)

lemma le_def (x y : lat p k n A) :
    x ≤ y ↔ ZLocal A fun φ => PreLe ((lat p k n).map φ x) ((lat p k n).map φ y) :=
  Iff.rfl

lemma PreLe.le {x y : lat p k n A} (h : PreLe x y) : x ≤ y :=
  (le_def ..).mpr (.of_forall h.map)

lemma map_le {x y : lat p k n A} (φ : A ⟶ B) (h : x ≤ y) :
    (lat p k n).map φ x ≤ (lat p k n).map φ y := by
  rw [le_def] at *
  exact (h.base φ).mono fun _ h => by rwa [← map_comp, ← map_comp]

lemma le_local {x y : lat p k n A}
    (h : ZLocal A fun φ => (lat p k n).map φ x ≤ (lat p k n).map φ y) : x ≤ y := by
  simp only [le_def] at *
  exact h.bind fun _ h => h.mono fun _ h => by rwa [map_comp, map_comp]

lemma eta_le {x y : Raw p k n A} (h : x ≤ y) :
    (eta p k n).app x ≤ (eta p k n).app y :=
  PreLe.le ⟨_, _, rfl, rfl, h⟩

lemma local_of_eta_le {x y : Raw p k n A}
    (h : (eta p k n).app x ≤ (eta p k n).app y) :
    ZLocal A fun φ => (Raw p k n).map φ x ≤ (Raw p k n).map φ y := by
  rw [le_def] at h
  apply h.bind
  intro _ φ h
  rw [← Hom.naturality, ← Hom.naturality] at h
  obtain ⟨u, v, e, e', h⟩ := h
  apply ((zar_eta.inj e).and (zar_eta.inj e')).mono
  rintro _ ψ ⟨t, t'⟩
  rw [map_comp, map_comp, ← t, ← t']
  exact (rawMap_shrinkHom ψ).mono h

instance : PartialOrder (lat p k n A) where
  le_refl x := by
    rw [le_def]
    apply (zar_eta.surj x).mono
    rintro _ _ ⟨u,e⟩
    exact ⟨u,u,e,e,le_rfl⟩
  le_trans x y z h k := by
    rw [le_def] at h k ⊢
    apply (h.and k).bind
    rintro _ φ ⟨⟨a,b,ea,eb,s⟩, ⟨c,d,ec,ed,t⟩⟩
    apply (zar_eta.inj (eb.trans ec.symm)).mono
    intro _ ψ e
    rw [map_comp, map_comp, ← ea, ← ed, ← Hom.naturality, ← Hom.naturality]
    refine ⟨_, _, rfl, rfl, ((rawMap_shrinkHom ψ).mono s).trans ?_⟩
    rw [e]
    exact (rawMap_shrinkHom ψ).mono t
  le_antisymm x y h k := by
    apply LocEq.eq
    apply ((le_def ..).mp h).bind
    rintro _ φ ⟨u,v,eu,ev,h⟩
    have t := map_le φ k
    rw [← eu, ← ev] at t
    apply (local_of_eta_le t).mono
    intro _ ψ r
    rw [map_comp, map_comp, ← eu, ← ev, ← Hom.naturality, ← Hom.naturality,
      le_antisymm ((rawMap_shrinkHom ψ).mono h) r]

variable (p k n) in
/-- Scaling morphism. -/
def shrink (i : ℤ) : lat p k n ⟶ lat p k n :=
  zar_eta.desc (⟨fun x => (eta p k n).app (shrinkBy i x), fun φ x => by
    rw [← (rawMap_shrinkHom φ).shrink, Hom.naturality]⟩)

lemma shrink_eta (i : ℤ) (x : Raw p k n A) :
    (shrink p k n i).app ((eta p k n).app x) = (eta p k n).app (shrinkBy i x) := by
  unfold shrink
  exact ZarEquiv.desc_app ..

lemma shrink_zero : shrink p k n 0 = 𝟙 _ :=
  zar_eta.surj.hom_ext (hom_ext fun _ _ => by simp only [comp_app, shrink_eta,
    shrinkBy_zero, id_app])

lemma shrink_add (i j : ℤ) :
    shrink p k n (i+j) = shrink p k n j ≫ shrink p k n i :=
  zar_eta.surj.hom_ext (hom_ext fun _ _ => by simp only [comp_app, shrink_eta, shrinkBy_add])

instance : ShrinkAction (lat p k n A) where
  shrinkBy i := (shrink p k n i).app
  shrinkBy_zero x := by rw [shrink_zero, id_app]
  shrinkBy_add _ _ _ := by rw [shrink_add, comp_app]
  shrinkBy_mono i x y h := by
    apply le_local
    apply ((le_def ..).mp h).mono
    rintro _ φ ⟨u,v,e,e',h⟩
    rw [← Hom.naturality, ← Hom.naturality, ← e, ← e', shrink_eta, shrink_eta]
    exact eta_le (shrinkBy_mono i h)
  shrinkBy_one_le x := by
    apply le_local
    apply (zar_eta.surj x).mono
    rintro _ φ ⟨u,e⟩
    rw [← Hom.naturality, ← e, shrink_eta]
    exact eta_le (shrinkBy_one_le u)

@[simp] lemma shrink_app (i : ℤ) (x : lat p k n A) :
    (shrink p k n i).app x = shrinkBy i x := rfl

lemma shrinkHom_map (φ : A ⟶ B) : ShrinkHom ((lat p k n).map φ) :=
  ⟨fun _ _ => map_le φ, fun i x => ((shrink p k n i).naturality φ x).symm⟩

lemma shrinkHom_eta : ShrinkHom ((eta p k n).app (A := A)) :=
  ⟨fun _ _ => eta_le, fun i x => (shrink_eta i x).symm⟩

end lat

lemma Lat.shrinkHom_pt [PerfectRing A p] :
    ShrinkHom (Lat.pt : Lat p n A → lat p k n A) := by
  let f := (inv (core.proj p A)).hom.toRingHom
  change ShrinkHom (fun x => (lat.eta p k n).app (Lat.map f x))
  exact ⟨fun _ _ h => lat.eta_le (Lat.map_mono f h), fun i x => by
    rw [Lat.map_shrink]
    exact lat.shrinkHom_eta.shrink ..⟩

instance : PartialOrder (latSpace p k n E A) :=
  inferInstanceAs (PartialOrder (E → lat p k n A))

instance : ShrinkAction (latSpace p k n E A) :=
  inferInstanceAs (ShrinkAction (E → lat p k n A))

lemma latSpace.shrinkHom_map (φ : A ⟶ B) : ShrinkHom ((latSpace p k n E).map φ) :=
  ShrinkHom.pi fun _ => lat.shrinkHom_map φ

lemma Lats.shrinkHom_pt [PerfectRing A p] :
    ShrinkHom (Lats.pt : Lats p n E A → latSpace p k n E A) :=
  ShrinkHom.pi fun _ => Lat.shrinkHom_pt

end OAI.NumberTheory.Langlands.LatticeModifications
