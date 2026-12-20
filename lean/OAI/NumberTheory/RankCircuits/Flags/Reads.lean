/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.View

/-!
# Reading geometry from raw flags
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Arena.Obj
open NSA Growth HX
set_option synthInstance.maxSize 4096
variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ}

variable (V : (C.views g).Obj)

/-- Representation of a point by a raw flag. -/
structure Projects (X : V.carrier.Flag) (p : V.Pt) : Prop where
  fits : X.Fits g
  eq : V.project X fits = p

theorem projects_project (X : V.carrier.Flag) (hx : X.Fits g) :
    V.Projects X (V.project X hx) := ⟨hx,rfl⟩

theorem _root_.OAI.NumberTheory.RankCircuits.Arena.Pt.lift_raw {V : (C.views g).Obj} (p : V.Pt) :
    ∃ X, V.Projects X p :=
  let ⟨X,h,e⟩ := V.exists_project p; ⟨X,h,e⟩

/-- Reading a cost (with normalization by unit). -/
@[trop_unfold] def Reads (x : G.R) (a : g.R) : Prop :=
  V.Small x ∧ V.read x = a

theorem reads_dim : V.Reads V.carrier.dim V.mass := ⟨V.small_dim,V.mass_eq.symm⟩

theorem reads_zero : V.Reads 0 0 := by rtrop

theorem reads_unit : V.Reads V.unit 1 := by
  rw [Reads,Chart.Small,Chart.read,Chart.rel,div_self V.pos.ne']; rtrop

theorem reads_zero_iff {x} : V.Reads x 0 ↔ V.Tiny x := by rtrop

theorem reads_iff {x a} : V.Reads x a ↔ g.Tiny ((V.rel x).val - a.val) := by rtrop

variable {V} {x y : G.R} {a b : g.R}
namespace Reads

theorem eq (h : V.Reads x a) (k : V.Reads y b) (e : x = y) : a = b := by rw [← h.2,← k.2,e]
theorem le (h : V.Reads x a) (k : V.Reads y b) (e : x ≤ y) : a ≤ b :=
  h.2 ▸ k.2 ▸ V.read_mono h.1 k.1 e

theorem nonneg (h : V.Reads x a) (e : 0 ≤ x) : 0 ≤ a := V.reads_zero.le h e

theorem add (h : V.Reads x a) (k : V.Reads y b) : V.Reads (x+y) (a+b) := by
  rw [V.reads_iff,Chart.rel,add_div,Scale.R.val_add]; rtrop
theorem sub (h : V.Reads x a) (k : V.Reads y b) : V.Reads (x-y) (a-b) := by
  rw [V.reads_iff,Chart.rel,sub_div,Scale.R.val_sub]; rtrop
theorem neg (h : V.Reads x a) : V.Reads (-x) (-a) := by simpa using V.reads_zero.sub h

theorem mul (h : V.Reads x a) (k : g.Tiny (y.val - b.val)) : V.Reads (y*x) (b*a) := by
  rw [Reads,Chart.Small,Chart.read,Chart.rel,mul_div_assoc,Scale.R.val_mul,
    Scale.res_mul (by rtrop) (by rtrop)]
  exact ⟨by rtrop, congrArg₂ _ (by rtrop) h.2⟩

variable {κ₁ : HX.Sig G} {D : HX G κ₁} (W : (D.views g).Obj)

theorem move (h : V.Reads x a) (e : W.unit = V.unit) : W.Reads x a := by
  simpa only [Reads,Chart.Small,Chart.read,Chart.rel,e] using h

theorem shrink (h : V.Reads x a) (n : 0 ≤ x) (l : V.unit ≤ W.unit) :
    ∃ c, W.Reads x c ∧ c ≤ a := by
  have k : 0 ≤ W.rel x := div_nonneg n W.pos.le
  have e : W.rel x ≤ V.rel x := div_le_div_of_nonneg_left n V.pos l
  refine ⟨W.read x,?_⟩
  rtrop

end Reads

open HX.Obj

namespace Projects

variable {X Y : V.carrier.Flag} {p q : V.Pt}

theorem le_iff (h : V.Projects X p) (k : V.Projects Y q) :
    p ≤ q ↔ V.Tiny (X.over Y) := by rw [← h.eq, ← k.eq,V.project_le]

theorem le (h : V.Projects X p) (k : V.Projects Y q) (l : X ≤ Y) :
    p ≤ q := by rw [← h.eq, ← k.eq]; exact V.project_mono l

theorem eq_iff (h : V.Projects X p) (k : V.Projects Y q) :
    p = q ↔ V.Tiny (X.d₁ Y) := by rw [← h.eq, ← k.eq,V.project_eq]

theorem uniq (h : V.Projects X p) (k : V.Projects X q) : p = q :=
  h.eq.symm.trans k.eq

theorem pair (h : V.Projects X p) (k : V.Projects Y q) :
    V.Reads (X.pair Y) (p.pair q) :=
  ⟨V.small_pair h.fits k.fits, by rw [← h.eq, ← k.eq,V.pair_project]⟩

theorem d₁ (h : V.Projects X p) (k : V.Projects Y q) :
    V.Reads (X.d₁ Y) (p.d₁ q) :=
  ⟨V.small_d₁ h.fits k.fits, by rw [← h.eq, ← k.eq,V.d₁_project]⟩

theorem over (h : V.Projects X p) (k : V.Projects Y q) :
    V.Reads (X.over Y) (p.owe q 0) :=
  ⟨V.small_over h.fits k.fits, by rw [← h.eq, ← k.eq,V.owe_zero_project]⟩


theorem tr (h : V.Projects X p) : V.Reads X.tr p.tr :=
  ⟨V.small_tr h.fits, by rw [← h.eq,V.tr_project]⟩

theorem add (h : V.Projects X p) (k : V.Projects Y q) :
    V.Projects (X + Y) (p + q) :=
  ⟨h.fits.add k.fits, by rw [V.project_add h.fits k.fits,h.eq,k.eq]⟩

theorem inf (h : V.Projects X p) (k : V.Projects Y q) :
    V.Projects (X ⊓ Y) (p ⊓ q) :=
  ⟨h.fits.inf k.fits, by rw [V.project_inf h.fits k.fits,h.eq,k.eq]⟩

theorem sup (h : V.Projects X p) (k : V.Projects Y q) :
    V.Projects (X ⊔ Y) (p ⊔ q) :=
  ⟨h.fits.sup k.fits, by rw [V.project_sup h.fits k.fits,h.eq,k.eq]⟩


theorem zero (V : (C.views g).Obj) : V.Projects 0 0 := ⟨Flag.fits_zero,V.project_zero⟩

variable {t : ℝˢ}

theorem const (V : (C.views g).Obj) (e : g.Tiny (t - a.val))
    (mt : G.Mod t := by score_mod) : V.Projects (V.carrier.const t mt) (V.const a) := by
  have m : g.Mod t := by rtrop
  exact ⟨Flag.fits_const m, by
    rw [V.project_const m,show g.res t = a by rtrop]⟩

theorem scale (h : V.Projects X p) (e : g.Tiny (t - a.val))
    (mt : G.Mod t := by score_mod) : V.Projects (X.scale t mt) (a • p) := by
  have m : g.Mod t := by rtrop
  exact ⟨h.fits.scale m, by
    rw [V.project_scale h.fits m,h.eq,show g.res t = a by rtrop]⟩

theorem shift (h : V.Projects X p) (e : g.Tiny (t - a.val))
    (mt : G.Mod t := by score_mod) : V.Projects (X.shift t mt) (p.shift a) := by
  have m : g.Mod t := by rtrop
  exact ⟨h.fits.shift m, by
    rw [V.project_shift h.fits m,h.eq,show g.res t = a by rtrop]⟩

theorem seg (h : V.Projects X p) (k : V.Projects Y q) (e : g.Tiny (t - a.val))
    : V.Projects (X.seg Y t) (p.seg q a) := by
  have m : g.Mod t := by rtrop
  exact ⟨h.fits.seg k.fits t, by
    rw [V.project_seg h.fits k.fits m,h.eq,k.eq,show g.res t = a by rtrop]⟩


theorem clip (h : V.Projects X p) (e : g.Tiny (t - a.val))
    (mt : G.Mod t := by score_mod) : V.Projects (X.clip t mt) (p.clip a) :=
  (h.sup (const V (a := -a) (by rtrop) mt.neg)).inf (const V e mt)

theorem box (h : V.Projects X p) (e : g.Tiny (t - a.val)) (b : X.box t) :
    p.box a := by
  rw [← h.eq, ← show g.res t = a by rtrop]; exact V.box_project (by rtrop) b

end Projects

theorem up_val (V : (C.views g).Obj) (a : g.R) : G.Mod a.val := V.up (by rtrop)

theorem projects_choose {I : NSA.Obj} [Testable I] {v : I → C.View g} {p : ∀ i, (v i).Pt}
    (h : Legal p) :
    ∃ X : ∀ i, (v i).carrier.Flag, Legal X ∧ ∀ i, (v i).Projects (X i) (p i) :=
  let ⟨X,l,b,e⟩ := projects h
  ⟨X,l,fun i => ⟨b i,congrFun e.symm _⟩⟩

theorem _root_.OAI.NumberTheory.RankCircuits.Arena.Pt.box.lift_raw {p : V.Pt} (h : p.box a) {t}
    (n : 0 ≤ t) (e : g.Tiny (t - a.val)) :
    ∃ X, V.Projects X p ∧ X.box t :=
  let ⟨X,hx,b,k⟩ := V.exists_project_box (by rtrop) n
    (p := p) (by rwa [show g.res t = a by rtrop])
  ⟨X,⟨hx,k⟩,b⟩

end OAI.NumberTheory.RankCircuits.Arena.Obj
