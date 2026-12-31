module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compose
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! # Laws of iso-jet composition -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.isoJet
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A B : CommAlgCat.{0} k} [Finite E] {T : Space k}

lemma joint_ext [ZariskiSep T]
    {f g : pb (tgt p k n E l) (src p k n E l) ⟶ T}
    (h : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p]
      (L : Lats p n E A) a b e,
      f.app ⟨(pt l L a, pt l (L.gauge a) b), e⟩ =
        g.app ⟨(pt l L a, pt l (L.gauge a) b), e⟩) :
    f = g := by
  apply PerfectLocal.hom_ext p
  intro A _ x
  refine ((pLocal x.val.1).and (pLocal x.val.2)).eq ?_
  rintro _ _ φ ⟨⟨L,a,e₁⟩,⟨M,b,e₂⟩⟩
  rw [← Hom.naturality, ← Hom.naturality]
  let z := (pb ..).map φ x
  have w := z.property
  change (tgt ..).app ((isoJet ..).map φ _) = (src ..).app ((isoJet ..).map φ _) at w
  rw [← e₁, ← e₂, tgt_pt, src_pt] at w
  cases Lats.pt_bijective.injective w
  have ez : z = ⟨(pt l L a, pt l (L.gauge a) b), by simp⟩ :=
    Subtype.ext (Prod.ext e₁.symm e₂.symm)
  change f.app z = g.app z
  erw [ez, h]


@[simp] lemma joint_pt [PerfectRing A p] (L : Lats p n E A) (a b) (e) :
    (joint p k n E l).app ⟨(pt l L a, pt l (L.gauge a) b), e⟩ = pt l L (b*a) :=
  follow_pt ..
@[reassoc (attr := simp)] lemma refl_src :
    refl p k n E l ≫ src .. = 𝟙 _ := by
  apply PerfectLocal.hom_ext p
  intro A _ x
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  simp

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] lemma joint_src :
    joint p k n E l ≫ src .. = pb.fst .. ≫ src .. :=
  joint_ext (by intros; simp)

@[reassoc (attr := simp)] lemma comp_src (x y : T ⟶ isoJet p k n E l) (e) :
    comp x y e ≫ src .. = x ≫ src .. := by
  rw [comp, Category.assoc, joint_src]
  rfl


@[reassoc (attr := simp)] lemma refl_tgt :
    refl p k n E l ≫ tgt .. = 𝟙 _ := by
  apply PerfectLocal.hom_ext p
  intro A _ x
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  simp

set_option backward.isDefEq.respectTransparency.types false in
@[reassoc (attr := simp)] lemma joint_tgt :
    joint p k n E l ≫ tgt .. = pb.snd .. ≫ tgt .. :=
  joint_ext (by intros; simp [Lats.gauge_mul])

@[reassoc (attr := simp)] lemma comp_tgt (x y : T ⟶ isoJet p k n E l) (e) :
    comp x y e ≫ tgt .. = y ≫ tgt .. := by
  rw [comp, Category.assoc, joint_tgt]
  rfl


lemma follow_pt_eq [PerfectRing A p] (L M : Lats p n E A) (a b) (e) :
    follow (pt l L a) (pt l M b) e = pt l L (b*a) := by
  have h : (L.gauge a).pt = M.pt := by rwa [tgt_pt, src_pt] at e
  cases Lats.pt_bijective.injective h
  exact follow_pt ..

attribute [simp] follow_pt_eq

@[simp] lemma comp_refl (x : T ⟶ isoJet p k n E l) (f : T ⟶ latSpace p k n E) (e) :
    comp x (f ≫ refl ..) e = x := by
  have h : x ≫ tgt .. = f := by simpa using e
  subst f
  have h : comp (𝟙 (isoJet p k n E l)) (tgt .. ≫ refl ..) (by simp) = 𝟙 _ :=
    isoJet.hom_ext (by intros; simp)
  exact congrArg (x ≫ ·) h

@[simp] lemma refl_comp (x : T ⟶ isoJet p k n E l) (f : T ⟶ latSpace p k n E) (e) :
    comp (f ≫ refl ..) x e = x := by
  have h : f = x ≫ src .. := by simpa using e
  subst f
  have h : comp (src .. ≫ refl ..) (𝟙 (isoJet p k n E l)) (by simp) = 𝟙 _ :=
    isoJet.hom_ext (by intros; simp)
  exact congrArg (x ≫ ·) h


lemma comp_reverse (x : T ⟶ isoJet p k n E l) :
    comp x (x ≫ reverse ..) (by simp) =
      x ≫ src .. ≫ refl .. := by
  have h : comp (𝟙 (isoJet p k n E l)) (reverse ..)
      (by simp) = src .. ≫ refl .. :=
    isoJet.hom_ext (by intros; simp)
  exact congrArg (x ≫ ·) h


lemma reverse_comp (x : T ⟶ isoJet p k n E l) :
    comp (x ≫ reverse ..) x (by simp) =
      x ≫ tgt .. ≫ refl .. := by
  have h : comp (reverse ..) (𝟙 (isoJet p k n E l))
      (by simp) = tgt .. ≫ refl .. :=
    isoJet.hom_ext (by intros; simp)
  exact congrArg (x ≫ ·) h

set_option backward.isDefEq.respectTransparency.types false in
lemma comp_lower (x y : T ⟶ isoJet p k n E l) (e) (h : m ≤ l) :
    comp x y e ≫ lower h = comp (x ≫ lower h) (y ≫ lower h) (by simpa using e) := by
  have g : joint p k n E l ≫ lower h =
      comp (pb.fst .. ≫ lower h) (pb.snd .. ≫ lower h) (by simpa using pb.condition _ _) :=
    joint_ext (by intros; simp)
  exact congrArg (pb.lift x y e ≫ ·) g


private lemma assoc_aux [PerfectLocal p T] (x y z : T ⟶ isoJet p k n E l)
    (e : x ≫ tgt .. = y ≫ src ..) (e' : y ≫ tgt .. = z ≫ src ..) :
    comp (comp x y e) z (by simpa using e') = comp x (comp y z e') (by simpa using e) := by
  apply PerfectLocal.hom_ext p
  intro A _ t
  refine (((pLocal (x.app t)).and (pLocal (y.app t))).and (pLocal (z.app t))).eq ?_
  rintro _ _ φ ⟨⟨⟨L,a,hx⟩,⟨M,b,hy⟩⟩,⟨N,c,hz⟩⟩
  simp only [comp_app, map_follow, ← hx, ← hy, ← hz, follow_pt_eq, mul_assoc]

lemma assoc (x y z : T ⟶ isoJet p k n E l)
    (e : x ≫ tgt .. = y ≫ src ..) (e' : y ≫ tgt .. = z ≫ src ..) :
    comp (comp x y e) z (by simpa using e') = comp x (comp y z e') (by simpa using e) := by
  let f := tgt p k n E l
  let g := src p k n E l
  let t : T ⟶ pb (pb.snd f g ≫ f) g := pb.lift (pb.lift x y e) z e'
  exact congrArg (t ≫ ·) (assoc_aux (pb.fst .. ≫ pb.fst ..) (pb.fst .. ≫ pb.snd ..)
    (pb.snd ..) (congrArg (pb.fst .. ≫ ·) (pb.condition ..)) (pb.condition ..))

end OAI.NumberTheory.Langlands.LatticeModifications.isoJet
