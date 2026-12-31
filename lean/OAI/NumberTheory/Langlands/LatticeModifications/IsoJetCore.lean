module

public import OAI.NumberTheory.Langlands.LatticeModifications.SameJet

/-!
# Space of jet isomorphisms

Defined as full lattice isomorphisms modulo congruence, sheafified.
-/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l l' l'' : ℕ∞} {A B : CommAlgCat.{0} k}

namespace isoJet

variable (p n E l A) in
def setoid [PerfectRing A p] : Setoid (Lats p n E A × Gauge n E (Ghost p A)) where
  r x y := x.1 = y.1 ∧ x.1.SameJet l x.2 y.2
  iseqv := {
    refl _ := ⟨rfl, .refl _ _ _⟩
    symm := fun h => ⟨h.1.symm, h.1 ▸ h.2.symm⟩
    trans := fun h h' => ⟨h.1.trans h'.1, h.2.trans (h.1.symm ▸ h'.2)⟩
  }

variable (p k n E l) in
def onPerfect : OnPerfect p k where
  obj A _ := Quotient (setoid p n E l A)
  map φ := Quotient.map
    (fun x => (x.1.map φ.hom.toRingHom, Gauge.map (Ghost.map φ.hom.toRingHom) x.2))
    (fun _ _ h => ⟨congrArg (Lats.map _) h.1, h.2.map _⟩)

  map_id {A} _ := Quotient.ind fun x => by
    change Quotient.mk _ (x.1.map (RingHom.id _), Gauge.map (Ghost.map (RingHom.id _)) x.2) = _
    exact congrArg (Quotient.mk _) (Prod.ext (funext fun i => Lat.map_id _) (by simp))
  map_comp φ ψ := Quotient.ind fun x => by
    exact congrArg (Quotient.mk _) (Prod.ext
      (funext fun i => Lat.map_comp ψ.hom.toRingHom φ.hom.toRingHom _)
      (show Gauge.map (Ghost.map (ψ.hom.toRingHom.comp φ.hom.toRingHom)) x.2 = _ from
        by rw [Ghost.map_comp, Gauge.map_comp_apply]))

end isoJet

variable (p k n E l) in
/-- Triples (source lattice, target lattice, isomorphism to precision l). -/
def isoJet : Space k := (isoJet.onPerfect p k n E l).space

namespace isoJet

instance : Zariski (isoJet p k n E l) := inferInstanceAs (Zariski (onPerfect ..).space)

/-- The point given by source lattice and full ghost gauge. -/
def pt (l : ℕ∞) [PerfectRing A p] (L : Lats p n E A) (g : Gauge n E (Ghost p A)) :
    isoJet p k n E l A :=
  (onPerfect ..).point (A := A) (Quotient.mk _ (L,g))

variable [PerfectRing A p]

lemma map_pt [PerfectRing B p] (φ : A ⟶ B) (L : Lats p n E A) (g) :
    (isoJet p k n E l).map φ (pt l L g) =
      pt l (L.map φ.hom.toRingHom) (Gauge.map (Ghost.map φ.hom.toRingHom) g) :=
  ((onPerfect ..).point_map φ (Quotient.mk _ (L,g))).symm


lemma pt_same {L : Lats p n E A} {g g'} (h : L.SameJet l g g') :
    pt l L g = pt l L g' :=
  congrArg (fun x => (onPerfect ..).point (A := A) x) (Quotient.sound ⟨rfl,h⟩)

section
variable {X : Space k}

lemma hom_ext [ZariskiSep X] {f f' : isoJet p k n E l ⟶ X}
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (L : Lats p n E A) g,
      f.app (pt l L g) = f'.app (pt l L g)) :
    f = f' :=
  (onPerfect ..).hom_ext fun _ _ => Quotient.ind fun x => h _ x.1 x.2

variable [Zariski X]
    (f : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p],
      Lats p n E A → Gauge n E (Ghost p A) → X A)
    (nat : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (φ : A ⟶ B) L g, f (Lats.map φ.hom.toRingHom L) (Gauge.map (Ghost.map φ.hom.toRingHom) g) =
        X.map φ (f L g))
    (resp : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] {L : Lats p n E A} {g g'},
      L.SameJet l g g' → f L g = f L g')
include nat resp

@[no_expose] def lift : isoJet p k n E l ⟶ X :=
  (onPerfect ..).lift (Quotient.lift (fun x => f x.1 x.2) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ ⟨e,h⟩; cases e; exact resp h)) (fun φ => Quotient.ind fun _ => nat φ _ _)


@[simp]
lemma lift_pt (L : Lats p n E A) (g) :
    (lift @f @nat @resp).app (pt l L g) = f L g := by
  erw [lift, pt, OnPerfect.lift_point]; rfl
  exact fun φ => Quotient.ind fun _ => nat φ _ _

end

variable (p k n E l) in
@[no_expose]
def src : isoJet p k n E l ⟶ latSpace p k n E :=
  pi.lift fun i => lift (fun L _ => (L i).pt)
    (fun φ L _ => Lat.pt_map φ (L i)) (fun _ => rfl)

variable (p k n E l) in
@[no_expose]
def tgt : isoJet p k n E l ⟶ latSpace p k n E :=
  pi.lift fun i => lift (fun L g => ((L.gauge g) i).pt) (by
    intro _ _ _ _ φ L g; rw [← Lats.map_gauge]; exact Lat.pt_map ..)
    (fun h => by rw [h.tgt])

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma src_pt (L : Lats p n E A) (g) :
    (src p k n E l).app (pt l L g) = L.pt := by
  funext i; simp [src]

@[simp] lemma tgt_pt (L : Lats p n E A) (g) :
    (tgt p k n E l).app (pt l L g) = (L.gauge g).pt := by
  funext i; simp [tgt]


@[no_expose]
def lower (h : l' ≤ l) : isoJet p k n E l ⟶ isoJet p k n E l' :=
  lift (pt l') (fun φ L g => (map_pt φ L g).symm) (fun hh => pt_same (hh.lower h))

@[simp] lemma lower_pt (h : l' ≤ l) (L : Lats p n E A) (g) :
    (lower h).app (pt l L g) = pt l' L g := by simp [lower]

@[reassoc (attr := simp)] lemma lower_src (h : l' ≤ l) :
    lower h ≫ src p k n E l' = src .. := by
  apply pi.hom_ext
  exact fun i => hom_ext (by intros; simp)

@[reassoc (attr := simp)] lemma lower_tgt (h : l' ≤ l) :
    lower h ≫ tgt p k n E l' = tgt .. := by
  apply pi.hom_ext
  exact fun i => hom_ext (by intros; simp)

@[simp] lemma lower_refl :
    lower le_rfl = 𝟙 (isoJet p k n E l) := hom_ext (by intros; simp)

@[reassoc (attr := simp)] lemma lower_lower (h : l' ≤ l) (h' : l'' ≤ l') :
    (lower h : isoJet p k n E l ⟶ _) ≫ lower h' = lower (h'.trans h) :=
  hom_ext (by intros; simp)

variable (p k n E l) in
@[no_expose] def reverse : isoJet p k n E l ⟶ isoJet p k n E l :=
  lift (fun L g => pt l (L.gauge g) g⁻¹)
    (fun _ _ _ => by rw [map_pt, Lats.map_gauge, map_inv])
    (fun h => by rw [pt_same h.inv, h.tgt])


@[simp] lemma reverse_pt (L : Lats p n E A) (g) :
    (reverse p k n E l).app (pt l L g) = pt l (L.gauge g) g⁻¹ := by simp [reverse]

@[reassoc (attr := simp)] lemma reverse_src :
    reverse p k n E l ≫ src .. = tgt .. := by
  apply pi.hom_ext
  exact fun _ => hom_ext (by intros; simp)

@[reassoc (attr := simp)] lemma reverse_tgt :
    reverse p k n E l ≫ tgt .. = src .. := by
  apply pi.hom_ext
  exact fun _ => hom_ext (by intros; simp [← Lats.gauge_mul])

@[reassoc (attr := simp)] lemma reverse_reverse :
    reverse p k n E l ≫ reverse .. = 𝟙 _ :=
  hom_ext (by intros; simp [← Lats.gauge_mul])

end isoJet
end OAI.NumberTheory.Langlands.LatticeModifications

