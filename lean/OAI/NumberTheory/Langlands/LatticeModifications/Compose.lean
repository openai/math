module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetCore
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! # Composition of iso-jets -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k}

private def rule : PerfectRule p (pb (tgt p k n E l) (src p k n E l)) (isoJet p k n E l) :=
  fun x y => ∃ L g h, x.val.1 = pt l L g ∧ x.val.2 = pt l (L.gauge g) h ∧ y = pt l L (h*g)

private lemma valid : PerfectRule.Valid (@rule p _ k _ _ _ n E l) where
  map φ := by
    rintro x _ ⟨L,g,h,e₁,e₂,rfl⟩
    refine ⟨Lats.map φ.hom.toRingHom L, Gauge.map (Ghost.map φ.hom.toRingHom) g, Gauge.map (Ghost.map φ.hom.toRingHom) h, ?_⟩
    change (isoJet ..).map φ x.val.1 = _ ∧ (isoJet ..).map φ x.val.2 = _ ∧ _
    rw [e₁,e₂,map_pt,map_pt,map_pt,Lats.map_gauge,map_mul]
    exact ⟨rfl,rfl,rfl⟩
  uniq := by
    rintro A _ x _ _ ⟨L,g,h,e₁,e₂,rfl⟩ ⟨M,g',h',e₁',e₂',rfl⟩
    obtain ⟨rfl,hg⟩ := pt_eq_iff.mp (e₁.symm.trans e₁')
    exact pt_same (hg.mul (pt_eq_iff.mp (e₂.symm.trans e₂')).2)

  domain x := by
    refine ((pLocal x.val.1).and (pLocal x.val.2)).mono ?_
    rintro _ _ φ ⟨⟨L,g,e₁⟩,⟨M,h,e₂⟩⟩
    have w := congrArg ((latSpace ..).map φ) x.property
    rw [← Hom.naturality, ← Hom.naturality, ← e₁, ← e₂, tgt_pt, src_pt] at w
    cases Lats.pt_bijective.injective w
    exact ⟨_, L,g,h,e₁.symm,e₂.symm,rfl⟩


variable [Finite E] {T : Space k}

variable (p k n E l) in
/-- Universal composition. -/
def joint : pb (tgt p k n E l) (src p k n E l) ⟶ isoJet p k n E l := valid.lift

@[expose] def follow (x y : isoJet p k n E l A)
    (h : (tgt ..).app x = (src ..).app y) : isoJet p k n E l A :=
  (joint ..).app ⟨(x,y),h⟩

lemma follow_pt [PerfectRing A p] (L : Lats p n E A) (g h) (e) :
    follow (pt l L g) (pt l (L.gauge g) h) e = pt l L (h*g) :=
  valid.lift_app ⟨L,g,h,rfl,rfl,rfl⟩

lemma map_follow (φ : A ⟶ B) (x y : isoJet p k n E l A) (e) :
    (isoJet ..).map φ (follow x y e) =
      follow ((isoJet ..).map φ x) ((isoJet ..).map φ y)
        (by rw [Hom.naturality, Hom.naturality, e]) :=
  ((joint ..).naturality φ ⟨_,e⟩).symm


@[expose] def comp (x y : T ⟶ isoJet p k n E l)
    (e : x ≫ tgt .. = y ≫ src ..) : T ⟶ isoJet p k n E l :=
  pb.lift x y e ≫ joint ..

@[simp] lemma comp_app (x y : T ⟶ isoJet p k n E l) (e) (z : T A) :
    (comp x y e).app z =
      follow (x.app z) (y.app z) (congrArg (·.app z) e) := rfl

lemma precomp_comp {U : Space k} (f : U ⟶ T) (x y : T ⟶ isoJet p k n E l) (e) :
    f ≫ comp x y e = comp (f ≫ x) (f ≫ y) (by simp only [Category.assoc, e]) := rfl

variable (p k n E l) in
private def idRule (x : latSpace p k n E A) [PerfectRing A p] : isoJet p k n E l A :=
  pt l (Lats.pt_bijective.surjective x).choose 1

omit [Finite E] in
private lemma idRule_pt [PerfectRing A p] (L : Lats p n E A) :
    idRule p k n E l L.pt = pt l L 1 :=
  congrArg (fun z => pt l z 1)
    (Lats.pt_bijective.injective (Lats.pt_bijective.surjective L.pt).choose_spec)


omit [Finite E] in
private lemma idRule_nat [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    (x : latSpace p k n E A) :
    idRule p k n E l ((latSpace ..).map φ x) = (isoJet ..).map φ (idRule p k n E l x) := by
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  rw [← Lats.pt_map, idRule_pt, idRule_pt, map_pt, map_one]

variable (p k n E l) in
/-- Identity jet. -/
def refl : latSpace p k n E ⟶ isoJet p k n E l :=
  PerfectLocal.lift p (fun x => idRule p k n E l x) (fun φ x => idRule_nat φ x)

@[simp] lemma refl_pt [PerfectRing A p] (L : Lats p n E A) :
    (refl p k n E l).app L.pt = pt l L 1 := by
  rw [refl, PerfectLocal.lift_app]
  exact idRule_pt L

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
