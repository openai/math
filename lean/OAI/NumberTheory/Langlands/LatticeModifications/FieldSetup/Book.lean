module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Display
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.BandData.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.RepDefs

/-!
# Adèlic book of a ledger

The underlying period has an arch normalization and a finite shear
incorporated on the right. They don't interfere with *left* motion by
a combination of cocharacters and scalar norm. This motion has exactly
the required character.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open ArithmeticShtukas.Pulse Tori Matrix

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def lines : Lines S.Main S.E where
  coeff := S.B
  perm := S.colorPerm
  law := S.B_colorPerm

def Part.side {A : Type} : Part → A → A → A
  | .std => fun x _ => x
  | .dual => fun _ y => y
  | .triv => fun x _ => x
  | .extra => fun x _ => x

@[simp] lemma Part.side_self {A : Type} (w : Part) (x : A) : w.side x x = x := by
  cases w <;> rfl

/-- Values on W of diagonal frames on the standard representations. -/
def wd {G : Type} [Group G] (x y : S.Emb → Fin S.n → G) (a : S.Main) : G :=
  (a.1.side x y) (S.idxEmb a.2.2) a.2.1 ^ a.1.sign

variable {R : Type} [CommRing R]

lemma select_diag (x y : S.Emb → Fin S.n → Rˣ) (w : Part) (σ) :
    S.select w (dg x, dg y) σ =
      gdiag (fun k => (w.side x y) σ k ^ w.sign) := by
  cases w <;> simp only [Part.side, Part.sign, zpow_one, zpow_neg, zpow_zero]
  · rfl
  · change MGL.contragredient (gdiag (y σ)) = gdiag (y σ)⁻¹
    rw [MGL.contragredient_apply, ←map_inv]
    exact Units.ext (by change (gdiag _).valᵀ = _; simp only [val_gdiag]; simp)
  · exact (map_one gdiag).symm
  · exact (map_one gdiag).symm

lemma splitW_diag (x y : S.Emb → Fin S.n → Rˣ) :
    S.splitW (dg x, dg y) = gdiag (S.wd x y) := by
  apply Units.ext
  ext i j
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨d,e,f⟩
  simp [splitW_apply, select_diag, val_gdiag, diagonal_apply, wd]
  split_ifs <;> grind

namespace Ledger

open Algebra.Langlands

variable {S} {J : Type} (L : S.Ledger J) (d : S.Dial)

def normMap (C : ℕ) : Idele S.E →ₜ* Idele ℚ where
  toFun u := reflex (n := 1) (fun _ _ => C) u 0
  map_one' := by simp
  map_mul' := by intros; simp
  continuous_toFun := (continuous_apply _).comp (reflex _).continuous

def send : (J → Idele S.E) →ₜ* (S.Leg → Idele S.E) where
  toFun := L.assign 1
  map_one' := funext fun i => by unfold assign; cases L.packet i <;> rfl
  map_mul' x y := funext fun i => by
    rw [Pi.mul_apply]
    unfold assign
    cases L.packet i <;> simp
  continuous_toFun := continuous_pi fun i => by
    unfold assign
    cases L.packet i
    · exact continuous_const
    · exact continuous_apply _

def scale : (J → Idele S.E) →ₜ* Idele ℚ where
  toFun x := ∏ i, normMap (d.total i) (L.send x i)
  map_one' := by simp
  map_mul' x y := by simp [Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    (normMap _).continuous.comp ((continuous_apply i).comp L.send.continuous)

local notation "sc" => GeneralLinearGroup.scalar
local notation "mg" => GeneralLinearGroup.map

def twist : (J → Idele S.E) →ₜ* GL S.Main (Adele ℚ) where
  toFun x := sc _ (L.scale d x) * S.W (left L.η (L.send x))
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul]
    rw [mul_assoc, ←mul_assoc (sc _ (L.scale d y)), GeneralLinearGroup.scalar_commute
      (L.scale d y), mul_assoc (S.W _), ←mul_assoc]
  continuous_toFun := (MGL.continuous_scalar.comp (L.scale d).continuous).mul
    (S.W.continuous.comp ((left _).continuous.comp L.send.continuous))

def adjust : ℝ := -(MGL.logDet L.h).toAdd + d.bias L.step

def book (j : ℝ) : BandData S.Main (L.Strip d) J S.E where
  bands := L.bands d j
  lines := S.lines
  h := S.absAdele L.h (L.adjust d) d.mainScale
  twist := L.twist d

variable (x : J → Idele S.E)

def cols (σ : S.Emb) (i : Fin S.n) : Idele S.E :=
  Idele.map σ.toRingHom (translate L.η (L.send x) i)

lemma split_left :
    S.splitAdele (left L.η (L.send x)) = dg (L.cols x) := by
  funext σ
  refine (map_gdiag (Adele.map σ.toRingHom) (translate L.η (L.send x))).trans
    (congrArg gdiag (funext fun i => Units.ext ?_))
  exact (Idele.map_val ..).symm

variable [ReflexLaws]

lemma cols_eq (σ : S.Emb) (r) :
    L.cols x σ r = ∏ i, ∏ θ : Gal(S.E/ℚ),
      Idele.map θ.toRingHom (L.send x i) ^ (-(L.η i (algPerm F θ⁻¹ σ) r)) := by
  simp only [cols, translate_apply, Finset.prod_apply, map_prod, ReflexLaws.map_reflex]
  rfl

lemma scale_eq :
    Idele.map (algebraMap ℚ S.E) (L.scale d x) = ∏ i, ∏ θ : Gal(S.E/ℚ),
      Idele.map θ.toRingHom (L.send x i) ^ (d.total i : ℤ) := by
  change Idele.map _ (∏ i, normMap _ _) = _
  rw [map_prod]
  exact Finset.prod_congr rfl fun i _ =>
    ReflexLaws.map_reflex (n := 1) (fun _ _ => d.total i) _ (Algebra.ofId ℚ S.E) 0


variable [Fintype J]

lemma chars_eq {B} (h : L.OK B) (j) (a) :
    (L.book d j).chars x a = Idele.map (algebraMap ℚ S.E) (L.scale d x) *
      S.wd (L.cols x) (L.cols x) a := by
  rw [BandData.chars, Finset.prod_comm, scale_eq, wd, Part.side_self, cols_eq]
  simp only [←Finset.prod_zpow, ←Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := (Finset.univ : Finset S.Leg))]
  apply Finset.prod_congr rfl
  intro θ _
  let b := (S.colorPerm θ)⁻¹ a
  refine (L.prod_mult d h j b (fun k => Idele.map θ.toRingHom (x k))).trans ?_
  apply Finset.prod_congr rfl
  intro i _
  have send : L.assign 1 (fun k => Idele.map θ.toRingHom (x k)) i =
      Idele.map θ.toRingHom (L.send x i) := by
    change _ = Idele.map _ (L.assign 1 _ _)
    unfold assign
    cases L.packet i <;> simp
  rw [send, ←zpow_mul, ←zpow_add]
  congr 1
  unfold b
  rw [weight_shift, weight, Tori.shift_apply, map_inv]
  rw [neg_mul, ←sub_eq_add_neg, mul_comm a.1.sign]
  rfl


lemma book_valid {B} (hw : S.IsW S.W) (h : L.OK B) (hs : L.Static d) (j : ℝ) :
    (L.book d j).Valid where
  good := bands_good _ h hs _
  diag x := by
    let C := mg (algebraMap S.E (Adele S.E)) S.B
    let f := algebraMap ℚ S.E
    change C * mg (Adele.map f) (sc _ (L.scale d x) * S.W (left L.η (L.send x))) =
      gdiag _ * C
    have eq : (L.book d j).chars x =
        (fun _ => Idele.map f (L.scale d x)) * S.wd (L.cols x) (L.cols x) :=
      funext (chars_eq L d x h j)
    have scale : mg (Adele.map f) (sc S.Main (L.scale d x)) =
        sc _ (Idele.map f (L.scale d x)) := by
      rw [GeneralLinearGroup.map_scalar]
      exact congrArg _ (Units.ext (Idele.map_val ..).symm)
    rw [eq, map_mul, map_mul, scale, hw, split_left, splitW_diag, ←mul_assoc,
      ←GeneralLinearGroup.scalar_commute _ C]
    change _ * C * (C⁻¹ * _ * C) = _
    rw [←mul_assoc, ←mul_assoc, mul_inv_cancel_right]
    rfl

end Ledger

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
