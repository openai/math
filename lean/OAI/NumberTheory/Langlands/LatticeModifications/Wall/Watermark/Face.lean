module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AxlePlumb
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Glint

/-!
# Axis height of the well

Its coordinates on the slice are indexed by the rungs, but it is
convenient to list the valuation inequalities by slot and slice instead.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


open _root_.CategoryTheory
namespace Watermark
open Shape

lemma proj_injective (G : Ground) (A : G.Alg) [IsDomain A] :
    Function.Injective (core.proj G.p A) := by
  let f := (core.proj G.p A).hom
  let B := CommAlgCat.of G.k f.range
  let i : B ⟶ A := CommAlgCat.ofHom f.range.val
  have : PerfectRing B G.p := by
    have : ZeroCast B G.p := ZeroCast.algebra G.k B G.p
    have : IsDomain B := inferInstanceAs (IsDomain f.range)
    refine ⟨show Function.Bijective (pfrob B G.p) from ⟨?_,?_⟩⟩
    · intro x y e
      have h : pfrob B G.p (x-y) = 0 := by rw [map_sub,e,sub_self]
      exact sub_eq_zero.mp (by_contra fun n => pow_ne_zero G.p n h)
    · rintro ⟨_,x,rfl⟩
      obtain ⟨y,rfl⟩ := (pfrobEquiv _ G.p).surjective x
      exact ⟨f.rangeRestrict y,Subtype.ext (map_pow f y G.p).symm⟩
  let r : core G.p A ⟶ B := CommAlgCat.ofHom f.rangeRestrict
  have h : r ≫ core.lift G.p i = 𝟙 _ := core.ext _ (by
    rw [Category.assoc,core.lift_proj,Category.id_comp]
    rfl)
  intro x y e
  have k (z) : core.lift G.p i (r z) = z := ConcreteCategory.congr_hom h z
  exact (k x).symm.trans ((congrArg (core.lift G.p i)
    (show r x = r y from Subtype.ext e)).trans (k y))

abbrev Teeth (S : Shape R) := (i : R.I) × (S.profile i).SliceIdx

def zfun (S : Shape R) (j : S.Rung) :
    (QC.unit (R.line ×ₛ R.meadow S.Rung)).Sec :=
  ⟨fun x => core.proj R.p _ (x.2 j), by
    rintro _ _ x _ φ rfl
    exact (ConcreteCategory.congr_hom (core.map_proj R.p φ) (x.2 j)).symm⟩

structure Face (S : Shape R) where
  w : S.Depths
  native : w.Native
  rat (i j) : ∃ q : ℚ, w i j = q
  cap : ℝ
  pos : 0 < cap
  ratio : ∃ q : ℚ, cap = q

namespace Face
variable (f : Face S)

def speed (i : Teeth S) : ℝ :=
  f.w i.1 ((S.profile i.1).outIdx i.2.1)

lemma speed_pos (i) : 0 < f.speed i := (f.native _).pos _

def glint : Glint (Axle.clock S) (Option (Teeth S)) where
  s
    | none => (Axle.clock S).sec
    | some i => zfun S (toRung i)
  w
    | none => f.cap
    | some i => (f.speed i)⁻¹
  pos
    | none => f.pos
    | some i => inv_pos.mpr (f.speed_pos i)
  rat
    | none => f.ratio
    | some i => by
      obtain ⟨q,e⟩ : ∃ q : ℚ, f.speed i = q := f.rat ..
      exact ⟨q⁻¹,by simp only [e,Rat.cast_inv]⟩
  param := ⟨none,fun _ _ => rfl⟩

lemma le_iff {V : ValEnv R.k} {u : R.line V.R} {z} {hu} {r : ℝ} :
    r ≤ f.glint.height V ⟨(u,z),hu⟩ ↔
      r ≤ f.cap * V.val (V.ι (core.proj R.p _ u)) ∧
      ∀ i : Teeth S, core.proj R.p _ (z (toRung i)) ≠ 0 →
        r * f.speed i ≤ V.val (V.ι (core.proj R.p _ (z (toRung i)))) := by
  erw [f.glint.le_iff]
  constructor
  · exact fun h => ⟨h none hu, fun i hn =>
      (le_inv_mul_iff₀' (f.speed_pos i)).mp (h (some i) hn)⟩
  rintro ⟨b,w⟩ (_|i) hn
  exacts [b, (le_inv_mul_iff₀' (f.speed_pos i)).mpr (w i hn)]

lemma punctual {V : ValEnv R.k} {u : R.line V.R} {z} {hu}
    (hne : f.glint.height V ⟨(u,z),hu⟩ ≠ 0) :
    V.center z = Axle.spot (Axle.zero S) := by
  have pos := (f.glint.nonneg _ _).lt_of_ne hne.symm
  let I := IsLocalRing.maximalIdeal V.R
  have h (j) : (core.proj R.p _ (z j) : V.R) ∈ I := by
    obtain ⟨i,rfl⟩ := bijective_toRung.2 j
    intro k
    have b := (f.le_iff.mp (le_refl (f.glint.height V ⟨(u,z),hu⟩))).2 i k.ne_zero
    rw [V.val_isUnit k] at b
    exact (mul_pos pos (f.speed_pos i)).not_ge b
  let B := CommAlgCat.of R.k (V.R ⧸ I)
  let q : V.R ⟶ B := CommAlgCat.ofHom (Ideal.Quotient.mkₐ R.k I)
  have : IsDomain B := inferInstanceAs (IsDomain (V.R ⧸ I))
  have e : (R.meadow S.Rung).map q z =
      (R.meadow S.Rung).map (fromBase B) (Axle.zero S) := by
    funext j
    change (core.map R.p q).hom _ = (core.map R.p (fromBase B)).hom 0
    rw [map_zero]
    refine (proj_injective R.toGround B) ?_
    exact (ConcreteCategory.congr_hom (core.map_proj R.p q) _).trans
      ((show q _ = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr (h j)).trans
        (map_zero (core.proj R.p _).hom).symm)
  have qi : primeMap q ⊥ = ⟨I,inferInstance⟩ := by
    ext z
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [ValEnv.center,← qi,← point_map,e,point_map,
    Axle.spot,bpt,ptMap_comp,ptMap_ofPoint]
  exact congrArg _ (Subsingleton.elim ..)

end Face
end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
