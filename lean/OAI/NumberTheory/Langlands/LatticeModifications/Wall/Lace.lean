module

public import OAI.NumberTheory.Langlands.AG.VDivReal
public import OAI.NumberTheory.Langlands.AG.WeakCone
public import OAI.NumberTheory.Langlands.AG.ValEnv
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.AG.QC.Line.Frame
public import OAI.NumberTheory.Langlands.AG.SpaceRed

/-!
# The geometric tile input to the tropical construction

A finite stratification in chain order, with invariant determinant sections.
There can be a palette of sections for different line classes; the
nonvanishing tests must be identical across the palette.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k]
variable {X : Space k}

/-- Line with section, multiplied by a calibration factor. -/
structure Notch (G : GD X) where
  line : ELine G
  sec : line.sheaf.val.Sec
  rate : ℝ

namespace Notch
variable {G : GD X} (n : Notch G)

structure Valid : Prop where
  pos : 0 < n.rate
  rat : ∃ q : ℚ, n.rate = q
  invariant : n.line.sheaf.InvariantSec n.sec

def cls : EPicR G := n.rate • EPicR.cls n.line

/-- Calibrated valuation (not intended for use when the section is zero). -/
def price (A : ValEnv k) (x : X A.R) : ℝ :=
  let e : n.line.val.Frame x := Classical.choice (QC.Line.Frame.nonempty _ _)
  n.rate * A.val (A.ι (e.coeff (n.sec.eval x)))

lemma price_eq (A : ValEnv k) (x : X A.R) (e : n.line.val.Frame x) :
    n.price A x = n.rate * A.val (A.ι (e.coeff (n.sec.eval x))) := by
  unfold price
  refine (fun (f : n.line.val.Frame x) ↦ congrArg (n.rate * ·)
    (show A.val (A.ι (f.coeff (n.sec.eval x))) = A.val (A.ι (e.coeff (n.sec.eval x))) from ?_)) _
  have eq := congrArg f.coeff (e.coeff_smul_vec (n.sec.eval x))
  rw [QC.Line.Frame.coeff_smul] at eq
  rw [← eq]
  rcases eq_or_ne (e.coeff (n.sec.eval x)) 0 with h|h
  · rw [h, zero_mul]
  · have u : IsUnit (f.coeff e.vec) := (f.ratio e).isUnit
    rw [A.ι_mul, A.val_mul (mt A.ι_eq_zero.mp h) (mt A.ι_eq_zero.mp u.ne_zero), A.val_isUnit u,
      add_zero]

end Notch

/-- One stratum per index (the bands are cumulative), one test for
each vertex (indexing a palette of horizontal costs). -/
structure Lace (G : GD X) (V I : Type*) where
  band : I → Set X.Pt
  horiz : V → EPicR G
  stamp : V → (i : I) → Notch (G.restrict (X.red (band i)).ι)

namespace Lace
variable {G : GD X} {V I : Type*} [LinearOrder I] (l : Lace G V I)

def stratum (i : I) : Set X.Pt :=
  {x | x ∈ l.band i ∧ ∀ j > i, x ∉ l.band j}

structure Valid : Prop where
  closed (i) : IsClosed (l.band i)
  stable (i) : G.Stable (l.band i)
  cover (x : X.Pt) : ∃ i, x ∈ l.band i
  mono : Antitone l.band
  valid (v i) : (l.stamp v i).Valid
  cls (v i) : (l.stamp v i).cls = EPicR.pull (G.restrictMap _) (l.horiz v)
  nonvanishing (v i) : ((l.stamp v i).sec.nonvanishing : Set _) =
    ptMap (X.red (l.band i)).ι ⁻¹' l.stratum i

end Lace
variable {Y : Space k} {G : GD X} {H : GD Y} {f : X ⟶ Y}

namespace Notch
variable (n : Notch H)

def pull (F : GD.Map G H f) : Notch G where
  line := n.line.pull F
  sec := n.sec.pull f
  rate := n.rate

lemma Valid.pull {n : Notch H} (h : n.Valid) (F : GD.Map G H f) :
    (n.pull F).Valid := ⟨h.pos, h.rat, h.invariant.pull F⟩

lemma price_pull (F : GD.Map G H f) (A : ValEnv k) (x : X A.R) :
    (n.pull F).price A x = n.price A (f.app x) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty n.line.val (f.app x)
  rw [n.price_eq A _ e, price_eq _ A _ (e.pull f)]
  rfl

lemma cls_pull (F : GD.Map G H f) :
    (n.pull F).cls = EPicR.pull F n.cls := by
  rw [cls, cls, map_smul, EPicR.pull_cls]; rfl

lemma nonvanishing_pull (F : GD.Map G H f) :
    (n.pull F).sec.nonvanishing = ptMap f ⁻¹' n.sec.nonvanishing :=
  n.sec.nonvanishing_pull n.line.isLine.isBundle f

lemma coeff_ne_zero (A : ValEnv k) (x : Y A.R)
    (hx : point x ⊥ ∈ n.sec.nonvanishing) (e : n.line.val.Frame x) :
    e.coeff (n.sec.eval x) ≠ 0 := by
  obtain ⟨t,ht⟩ := (n.sec.point_mem_nonvanishing n.line.isLine.isBundle ..).mp hx
  intro hz
  apply ht
  rw [← e.coeff_smul_vec (n.sec.eval x), hz, zero_smul, map_zero]
  exact Ideal.zero_mem _

lemma Valid.price_nonneg {n : Notch H} (h : n.Valid) (A : ValEnv k) (x : Y A.R)
    (hx : point x ⊥ ∈ n.sec.nonvanishing) : 0 ≤ n.price A x := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty n.line.val x
  rw [n.price_eq A x e]
  exact mul_nonneg h.pos.le (A.val_nonneg (mt A.ι_eq_zero.mp (n.coeff_ne_zero A x hx e)))

end Notch

namespace Tine

/-! Helpers on reduced restrictions -/

variable {s : Set X.Pt} {t : Set Y.Pt}

def restrict (f : X ⟶ Y) (h : Set.MapsTo (ptMap f) s t) :
    (X.red s).space ⟶ (Y.red t).space :=
  (Y.red t).lift ((X.red s).ι ≫ f) fun x ↦ map_mem_red f h x.property

def restrictMap (F : GD.Map G H f) (h : Set.MapsTo (ptMap f) s t) :
    GD.Map (G.restrict (X.red s).ι) (H.restrict (Y.red t).ι) (restrict f h) :=
  ((G.restrictMap _).trans F).lift _ rfl

lemma restrict_pt (h : Set.MapsTo (ptMap f) s t) (p) :
    ptMap (Y.red t).ι (ptMap (restrict f h) p) =
      ptMap f (ptMap (X.red s).ι p) := by
  rw [← ptMap_comp, ← ptMap_comp]; rfl

lemma restrict_pull (F : GD.Map G H f) (h : Set.MapsTo (ptMap f) s t) (L : EPicR H) :
    EPicR.pull (restrictMap F h) (EPicR.pull (H.restrictMap _) L) =
      EPicR.pull (G.restrictMap _) (EPicR.pull F L) := by
  rw [← EPicR.pull_comp, ← EPicR.pull_comp]; rfl

lemma mem_red (hs : IsClosed s) (A : ValEnv k) (x : X A.R) (hx : point x ⊥ ∈ s) :
    (X.red s).mem x := by
  apply (mem_red_iff x).mpr
  intro p
  exact ((PrimeSpectrum.le_iff_specializes _ _).mp bot_le).mem_closed
    (hs.preimage (continuous_point x)) hx

end Tine

namespace Lace
variable {V I : Type*}

def pull (l : Lace H V I) (F : GD.Map G H f) : Lace G V I where
  band i := ptMap f ⁻¹' l.band i
  horiz v := EPicR.pull F (l.horiz v)
  stamp v i := (l.stamp v i).pull
    (Tine.restrictMap (t := l.band i) (s := ptMap f ⁻¹' l.band i) F fun _ hx ↦ hx)

set_option backward.isDefEq.respectTransparency.types false in
lemma Valid.pull [LinearOrder I] {l : Lace H V I} (h : l.Valid)
    (F : GD.Map G H f) : (l.pull F).Valid where
  closed i := (h.closed i).preimage (continuous_ptMap f)
  stable i := (h.stable i).preimage F
  cover x := h.cover (ptMap f x)
  mono _ _ e := Set.preimage_mono (h.mono e)
  valid v i := (h.valid v i).pull _
  cls v i := by
    unfold Lace.pull
    dsimp only
    rw [Notch.cls_pull, h.cls, Tine.restrict_pull]
  nonvanishing v i := by
    unfold Lace.pull
    dsimp only
    rw [Notch.nonvanishing_pull, h.nonvanishing]
    ext
    simp only [Set.mem_preimage, Tine.restrict_pt]
    rfl

end Lace
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
