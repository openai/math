module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Spread
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Residue

/-!
# Comparing torsor presentations via common model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable {G E : Type} [Group G] [Field E] [Gates]

/-- The locally constant difference between two maps to a torsor. -/
lemma difference {X Y : Spc} (T : TorsorCover G X) (a b : Y ⟶ T.Y)
    (w : b ≫ T.π = a ≫ T.π) :
    ∃ δ : Y.Pt → G, IsLocallyConstant δ ∧
      ∀ (K : GeoFld) (q : spec K ⟶ Y) (x) (g),
        δ (ptMap q x) = g ↔ (q ≫ b) ≫ T.right g = q ≫ a := by
  have h (g) : (b ≫ T.right g) ≫ T.π = a ≫ T.π := by rw [Category.assoc,T.over,w]
  let U g := Gate.locus T.π _ _ (h g)
  have e (y) : ∃! g, y ∈ U g := by
    obtain ⟨K,q,x,rfl⟩ := Gates.probe y
    exact (existsUnique_congr (fun g => Gate.mem_field _ _ _ (h g) T.etale q x)).mpr
      (T.fibers.transport (q ≫ b) (q ≫ a) (by rw [Category.assoc,w,Category.assoc]))
  choose δ hd using fun y => (e y).exists
  have eq (g y) : δ y = g ↔ y ∈ U g :=
    ⟨by rintro rfl; exact hd y, (e y).unique (hd y)⟩
  refine ⟨δ,?_, fun _ q x g => (eq _ _).trans (Gate.mem_field _ _ _ _ T.etale q x)⟩

  exact (IsLocallyConstant.iff_exists_open _).mpr fun y =>
    ⟨_,(Gate.clopen _ _ _ (h (δ y)) T.etale T.finite).isOpen,hd y,fun _ => (eq _ _).mpr⟩

lemma identify {X Y : Spc} (T : TorsorCover G X) {i : Y ⟶ X}
    {S S' : TorsorCover G Y} (a : TMap S T i) (b : TMap S' T i)
    (U : FRep E G) : S.Identify S' U U := by
  obtain ⟨j,wj,cj⟩ := a
  obtain ⟨k,wk,ck⟩ := b
  let l : S.pairSpace S' ⟶ T.Y := pb.fst .. ≫ j
  let r : S.pairSpace S' ⟶ T.Y := pb.snd .. ≫ k
  have w : r ≫ T.π = l ≫ T.π := by
    unfold r l
    rw [Category.assoc,Category.assoc,wj,wk,← Category.assoc,
      ← pb.condition, Category.assoc]
  obtain ⟨δ,loc,d⟩ := difference T l r w
  let e (g : G) : U ≃ₗ[E] U := LinearEquiv.ofLinearMap (U.ρ g) (U.ρ g⁻¹)
    (by change U.ρ g * U.ρ g⁻¹ = _; rw [← map_mul,mul_inv_cancel,map_one]; rfl)
    (by change U.ρ g⁻¹ * U.ρ g = _; rw [← map_mul,inv_mul_cancel,map_one]; rfl)
  refine ⟨e ∘ δ,(fun s => loc (e ⁻¹' s)),?_⟩
  intro g y u
  let z := S.pairRight S' g
  have hl : z ≫ l = l ≫ T.right g.1 :=
    congrArg (pb.fst .. ≫ ·) (cj _)

  have hr : z ≫ r = r ≫ T.right g.2 :=
    congrArg (pb.snd .. ≫ ·) (ck _)
  change (U.ρ (δ y) * U.ρ g.1) u = (U.ρ g.2 * U.ρ (δ (ptMap z y))) u
  rw [← map_mul,← map_mul]
  suffices δ y * g.1 = g.2 * δ (ptMap z y) by rw [this]
  obtain ⟨K,q,x,rfl⟩ := Gates.probe y
  rw [← ptMap_comp]
  apply (T.fibers.transport (q ≫ r) ((q ≫ z) ≫ l) (by
    rw [Category.assoc q z,hl, Category.assoc q,Category.assoc q,Category.assoc l,T.over,w])).unique
  · rw [T.mul, ← Category.assoc, (d K q x _).mp rfl, Category.assoc,
      ← hl, Category.assoc]
  · rw [T.mul, ← Category.assoc, Category.assoc q, ← hr, ← Category.assoc q]
    exact (d K _ x _).mp rfl


variable {F : Type} [Field F]

def Aligned (P Q : Datum F E) : Prop :=
  ∃ f : P.X.obj ⟶ Q.X.obj, IsIso f.left ∧
    (P.T.pull (𝟙 _)).Identify (Q.T.pull f.left) P.U Q.U

omit [Gates] in
private lemma iso_pieces {I : Type} [Subsingleton I] {X : Var F} {Y : I → Var F}
    (i : ∀ a, (Y a).obj ⟶ X.obj) (h : ∀ a, IsIso (i a).left)
    (a : I) : HTheory.Pieces i where
  openImm b := by
    have := h b
    exact .of_isIso _
  disjoint e := (e (Subsingleton.elim ..)).elim
  cover x := by
    have := h a
    refine ⟨a,ptMap (inv (i a).left) x, ?_⟩
    rw [← ptMap_comp, IsIso.inv_hom_id,ptMap_id]


omit [Gates] in
lemma aligned_family {I : Type} [Fintype I] (P Q : I → Datum F E)
    (h : ∀ a, Aligned (P a) (Q a)) :
    Nonempty (CoeffSystem.Identification ⟨I,P⟩ ⟨I,Q⟩) := by
  have h' (a b) (e : a = b) : Aligned (P a) (Q b) := by cases e; exact h a
  choose f hf k using h'
  exact ⟨{
    mask := fun a b => (a : I) = b
    W := fun a _ _ => (P a).X
    l := fun _ _ _ => 𝟙 _
    r := f
    left a := by
      have : Subsingleton {b : I // a = b} :=
        ⟨fun x y => Subtype.ext (x.2.symm.trans y.2)⟩
      exact iso_pieces (I := {b : I // a = b}) (fun _ => 𝟙 (P a).X.obj)
        (fun _ => inferInstanceAs (IsIso (𝟙 _))) ⟨a,rfl⟩
    right b := by
      have : Subsingleton {a : I // a = b} :=
        ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
      exact iso_pieces (I := {a : I // a = b}) (fun a => f a b a.2)
        (fun a => hf a b a.2) ⟨b,rfl⟩
    compare := k
  }⟩


variable {R S : Type} [CommRing R] [CommRing S]

private lemma align [Fintype G] (X : Var R) (T : TorsorCover G X.obj.left)
    (U : FRep E G) (Y Y' : Var F)
    (A : TorsorCover G Y.obj.left) (B : TorsorCover G Y'.obj.left)
    {i j : R →+* F} (a : X.BaseOver i Y) (b : X.BaseOver j Y') (e : i = j)
    (ha : TMap A T a.top) (hb : TMap B T b.top) :
    Aligned ⟨Y,G,A,U⟩ ⟨Y',G,B,U⟩ := by
  subst j
  let f := IsPullback.isoIsPullback _ _ a.sq b.sq
  have m := (pullMap A (𝟙 _)).trans ha
  have n := (pullMap B f.hom).trans hb
  rw [Category.id_comp] at m
  rw [show f.hom ≫ b.top = a.top from IsPullback.isoIsPullback_hom_fst ..] at n
  exact ⟨Over.homMk f.hom (IsPullback.isoIsPullback_hom_snd ..),
    inferInstanceAs (IsIso f.hom), identify T m n U⟩


lemma exists_aligned {K : Type} [Field K] {i : R →+* K}
    (P : Datum K E) (X : Var R) (T : TorsorCover P.G X.obj.left)
    (b : X.BaseOver i P.X) (h : TMap P.T T b.top)
    (j : R →+* S) (g : S →+* F) (f : K →+* F) (e : f.comp i = g.comp j) :
    ∃ Q : Datum S E, Aligned (P.change f) (Q.change g) := by
  let x := P.X.changeOver f
  let y := X.changeOver j
  let z := (X.change j).changeOver g
  exact ⟨⟨X.change j,P.G,T.pull y.top,P.U⟩,
    align X T P.U _ _ _ _ (b.trans x) (y.trans z) e
      ((pullMap _ _).trans h) ((pullMap _ z.top).trans (pullMap _ y.top))⟩


open Filter

variable [NumberField F] [AffineSpreadLaw] [SpreadProper]

lemma one_aligned (P : Datum F E) :
    ∀ᶠ v : FinPlace F in cofinite,
      ∃ Q : Datum (integers v.Comp) E,
        Aligned (P.change (algebraMap F v.Comp)) (Q.change (algebraMap _ _)) := by
  obtain ⟨R,X,b,T,h⟩ := Spread.stage P.X P.T
  filter_upwards [Var.eventually_landing R] with v hv
  obtain ⟨d⟩ := hv
  exact exists_aligned P X T b h d.lift _ _ (RingHom.ext (fun x => (d.lift_coe x).symm))

lemma cofinite_good (L : CoeffSystem F E) (σ : E →+* ℂ) :
    ∀ᶠ v : FinPlace F in cofinite, Nonempty (L.GoodModel σ v) := by
  filter_upwards [eventually_all.mpr (fun i => one_aligned ((L.map σ).obj i))] with v hv
  choose Q e using hv
  exact ⟨⟨⟨_,Q⟩,(aligned_family _ _ e).some⟩⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
