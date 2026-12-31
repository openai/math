module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.AdicChange
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Review
public import OAI.NumberTheory.Langlands.AG.Finite

/-!
# Evaluation base-change for finite maps
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Move
open AlgebraicGeometry.Langlands.EtaleTheory _root_.CategoryTheory AG Space Site

variable {X Y Z W : Spc} {ℓ : ℕ} {π : Y ⟶ X} {u : Z ⟶ X}
  {v : W ⟶ Y} {p : W ⟶ Z}

section
variable {S : Site} {A : Adic ℓ S X} {B : Adic ℓ S Y}

/-- Map of stalks with point transport. -/
def stalk (a : Move A B) (n) (t : S.Pt Y) {q} (e : t.map a.f = q) :
    (A.obj n).pt q →+ (B.obj n).pt t :=
  ((a.map.app n).pt t).comp ((A.obj n).transport e.symm)

lemma stalk_congr {a b : Move A B} (h : a = b) (n) (t : S.Pt Y) {q ea eb}
    (x : (A.obj n).pt q) : a.stalk n t ea x = b.stalk n t eb x := by
  cases h; rfl

end


def lifts {S : Site} (sq : IsPullback v p π u) (q : S.Pt Z) :
    q.Lifts p → (q.map u).Lifts π :=
  fun s => ⟨s.val.map v, by
    change Pt.map _ (v ≫ π) = _
    rw [sq.w]
    exact congrArg (fun x => Pt.map x u) s.property⟩

lemma lifts_bijective {S : Site} (sq : IsPullback v p π u) (q : S.Pt Z) :
    Function.Bijective (lifts sq q) := by
  let f (s : {t // t ≫ p = q.x}) : {t // t ≫ π = q.x ≫ u} :=
    ⟨s.val ≫ v, by rw [Category.assoc, sq.w, ← Category.assoc, s.property]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro a b e
      exact Subtype.ext (sq.hom_ext (congrArg Subtype.val e) (a.property.trans b.property.symm))
    · rintro ⟨t,ht⟩
      exact ⟨⟨sq.lift t q.x ht, sq.lift_snd ..⟩, Subtype.ext (sq.lift_fst ..)⟩
  have h : Function.Bijective (lifts sq q ∘ q.fromLift p) :=
    ((q.map u).bijective_fromLift π).comp hf
  exact (q.bijective_fromLift p).of_comp_iff _ |>.mp h


variable (ℓ) (sq : IsPullback v p π u)
local notation "U₀" => Adic.unit ℓ etale
local notation "P" => (Adic.image (U₀ Y) π 0)
local notation "D" => (Adic.image (U₀ W) p 0)

def changeMap (sq : IsPullback v p π u) :
    ((P).pull u).Hom D :=
  ((P).pull u).adjoint p (eval ℓ etale π u v p sq.w.symm).map

lemma change_ev :
    ((cart P u).comp (over (changeMap ℓ sq))).comp (ev (U₀ W) p)
      = (ev (U₀ Y) π).comp (unit ℓ etale v) := by
  rw [assoc, ← cart_eval ℓ etale π u v p sq.w.symm]
  exact congrArg _ (congrArg (Move.mk p) (((P).pull u).review_adjoint p _))

lemma change_review (n) (q) (x : ((P).obj n).pt (Pt.map q u)) (s : q.Lifts p) :
    ((U₀ W).obj n).reviews p q (((changeMap ℓ sq).app n).pt q x) s =
      ((U₀ Y).obj n).reviews π (q.map u) x (lifts sq q s) := by
  rcases s with ⟨s, rfl⟩
  exact stalk_congr (change_ev ℓ sq) n s (ea := rfl)
    (eb := (lifts sq _ ⟨s,rfl⟩).property) x


private lemma square_bijective {A B I J R : Type*} {α : A → I → R} {β : B → J → R} {f : J → I}
    (ha : Function.Bijective α) (hb : Function.Bijective β) (hf : Function.Bijective f)
    {g : A → B} (h : ∀ x j, β (g x) j = α x (f j)) : Function.Bijective g := by
  let e := Equiv.ofBijective f hf
  constructor
  · intro x y he
    apply ha.1
    funext i
    obtain ⟨j,rfl⟩ := hf.2 i
    rw [← h, ← h, he]
  · intro y
    obtain ⟨x,hx⟩ := ha.2 (β y ∘ e.symm)
    refine ⟨x,hb.1 ?_⟩
    funext j
    rw [h,hx]
    exact congrArg _ (e.symm_apply_apply j)

variable [IntegralBC] [IsScheme X] [IsScheme Z]

lemma change_bijective (h : FiniteMap π) : (changeMap ℓ sq).Bijective := by
  intro n q
  exact square_bijective (R := (Tower.scalar ℓ).obj n)
    (IntegralBC.reviews_finite h ((U₀ Y).obj n) (q.map u))
    (IntegralBC.reviews_finite (h.base sq) ((U₀ W).obj n) q)
    (lifts_bijective sq q) (change_review ℓ sq n q)

lemma eval_bijective (h : FiniteMap π) (m) :
    ((eval ℓ etale π u v p sq.w.symm).H m).Bijective :=
  Adic.AcyclicAdjoint.H (fun n =>
    ⟨change_bijective ℓ sq h n, IntegralBC.higher (h.base sq).integralMap _⟩) m


end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Move

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Presentation
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space

private lemma tower_Q {ℓ : ℕ} [Fact ℓ.Prime] {A B : Tower ℓ} {f : A.Hom B}
    (hf : f.Bijective) : Function.Bijective f.Q := by
  let e n := AddEquiv.ofBijective (f.app n) (hf n)
  let g : B.Hom A := {
    app n := (e n).symm.toAddMonoidHom
    comm n x := by
      apply (hf n).1
      rw [← f.comm]
      exact (congrArg _ ((e _).apply_symm_apply x)).trans ((e _).apply_symm_apply _).symm
  }
  have l : g.comp f = A.id := Tower.Hom.ext (funext fun n =>
    AddMonoidHom.ext fun x => (e n).symm_apply_apply x)
  have r : f.comp g = B.id := Tower.Hom.ext (funext fun n =>
    AddMonoidHom.ext fun x => (e n).apply_symm_apply x)
  have hl : g.Q.comp f.Q = LinearMap.id := by rw [← Tower.Hom.comp_Q, l, Tower.id_Q]
  have hr : f.Q.comp g.Q = LinearMap.id := by rw [← Tower.Hom.comp_Q, r, Tower.id_Q]
  exact ⟨Function.LeftInverse.injective (g := g.Q) (fun _ => DFunLike.congr_fun hl _),
    fun x => ⟨g.Q x, DFunLike.congr_fun hr x⟩⟩


variable {F E : Type} [Field F] [NumberField F] [Field E]
variable {G : Type} [Group G] [Fintype G] {ℓ : ℕ} [Fact ℓ.Prime]
variable {X : Var F} {Y : Spc} {π : Y ⟶ X.obj.left}

attribute [local instance] etaleCohomology

theorem baseFormula [FiniteDimensionality] [IntegralBC]
    (T : Presentation (G := G) X π) (U : FRep E G) (j : E →+* QpBar ℓ) (m : ℕ) :
    T.BaseFormula U j m := by
  let a := sp (algebraMap F (AlgClosure F))
  have sq : IsPullback (barPr T.total) T.barMap π (barPr X) :=
    IsPullback.of_bot (by exact pb.isPullback (π ≫ X.obj.hom) a) rfl
      (pb.isPullback X.obj.hom a)
  have : IsScheme X.obj.left := X.proper.finiteType.representable.scheme
  have : IsScheme (X.fiber (AlgClosure F)) :=
    (X.proper.base (pb.isPullback X.obj.hom a)).finiteType.representable.scheme
  exact T.formula_of U j (tower_Q (Move.eval_bijective ℓ sq T.finite m))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Presentation
