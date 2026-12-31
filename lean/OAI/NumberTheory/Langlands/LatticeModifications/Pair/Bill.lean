module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.HubAPI
import Mathlib.LinearAlgebra.Basis.VectorSpace
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
public import Mathlib.Analysis.Complex.Basic
import OAI.NumberTheory.Langlands.AFExact

/-!
# A single bill

As a consequence of the plot theorem, when both halls cover,
all pairing values at all good booths simultaneously extend
to one bilinear map on readings. This will be useful on complex
charges as well. Values on pairs of quoted charges are therefore
intrinsic and satisfy all bilinear identities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

section bilinear
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {I J : Type*}

private theorem pseudo_inverse (g : X →ₗ[ℝ] Y) :
    ∃ f : Y →ₗ[ℝ] X, ∀ x, g (f (g x)) = g x := by
  obtain ⟨s, hs⟩ := g.rangeRestrict.exists_rightInverse_of_surjective g.range_rangeRestrict
  obtain ⟨f,hf⟩ := s.exists_extend
  refine ⟨f, fun x => ?_⟩
  have hx : f (g x) = s (g.rangeRestrict x) := LinearMap.congr_fun hf (g.rangeRestrict x)
  rw [hx]
  exact congrArg Subtype.val (LinearMap.congr_fun hs (g.rangeRestrict x))

theorem bilinear_table {x : I → X} {y : J → Y} {c : I → J → ℝ}
    (left : ∀ j, ∃ f : X →ₗ[ℝ] ℝ, ∀ i, f (x i) = c i j)
    (right : ∀ i, ∃ f : Y →ₗ[ℝ] ℝ, ∀ j, f (y j) = c i j) :
    ∃ b : X →ₗ[ℝ] Y →ₗ[ℝ] ℝ, ∀ i j, b (x i) (y j) = c i j := by
  choose f hf using left
  let F := LinearMap.pi f
  let g : (Y →ₗ[ℝ] ℝ) →ₗ[ℝ] (J → ℝ) := {
    toFun := fun l j => l (y j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  obtain ⟨s, hs⟩ := pseudo_inverse g
  refine ⟨s.comp F, fun i j => ?_⟩
  obtain ⟨h, hh⟩ := right i
  have he : F (x i) = g h := funext fun k => (hf k i).trans (hh k).symm
  change g (s (F (x i))) j = _
  rw [he,hs]
  exact hh j

end bilinear

universe u v w

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]

theorem Quotes.range {b : Base S} {s : Format}
    {bank : Bank S} {x : Station b s} {χ : b.cat → ℝ} {K}
    (h : Quotes bank x χ K) :
    IsCharge χ ∧ ∀ X, |χ X| ≤ 8 * K * x.price.mass X := by
  obtain ⟨kp,a,d,pa,pd,t⟩ := h
  obtain ⟨ra,ha,-⟩ := pa ∅ Set.countable_empty
  obtain ⟨rd,hd,-⟩ := pd ∅ Set.countable_empty
  constructor
  · intro A X B e
    rw [t,t A,t B,ha.charge e,hd.charge e]
    ring
  · intro X
    rw [t, abs_mul, abs_of_nonneg kp]
    calc
      _ ≤ K * (|a X| + |d X|) := by gcongr; exact abs_sub _ _
      _ ≤ K * (4 * x.price.mass X + 4 * x.price.mass X) := by
        gcongr
        exact ha.charge_bound _
        exact hd.charge_bound _
      _ = _ := by ring

variable {M : Type} [GeneralizedBooleanAlgebra M]
  {x : Hall.{u} S} {y : Hall.{v} S}

abbrev Booth.here (g : Booth x) : Landing S where
  cat := x.cat
  price := g.price
  w := x.w
  shape := g.shape
  coeff := x.coeff
  screen := g.screen

abbrev Booth.localPort (g : Booth x) : Port x g.here where
  send := AF.id _
  seed := AI.refl _
  idx := g.idx
  ext _ := AF.id _
  compare _ := AI.refl _

theorem Booth.localPort_good (g : Booth x) : g.localPort.Good where
  scale _ := AF.scales_id _
  shift _ _ := ⟨IsoA.refl _⟩

namespace Deal

variable {d : Deal x y M} {bank : Bank S} {Ω : M} {h : Booth y} {ψ : y.cat → ℝ}

theorem Plot.local_pair {f} (hf : d.Plot.{u,v,u} bank h ψ Ω f)
    (hd : d.Good bank) {g : Booth x} {χ} (hg : g.Good) (q : Quoted bank g χ) :
    f χ = d.pair g h χ ψ Ω := by
  obtain ⟨L,hq⟩ := q
  have o : Overlap d d g g.localPort g.localPort :=
    ⟨hg.projects,g.localPort_good,g.localPort_good,fun i => ⟨i,rfl⟩,by intros; rfl⟩
  have b : g.here.Bounded χ := ⟨hq.range.1,_,hq.range.2⟩
  exact hf.pair hd hg o b hq

/-- All acceptable inputs at any booth. -/
structure Input (bank : Bank S) (x : Hall S) where
  g : Booth x
  value : x.cat → ℝ
  good : g.Good
  quoted : Quoted bank g value

private theorem first [TensorMeasured S] [PlotAPI.{u,v,u}]
    (hd : d.Good bank) (hx : x.Covers) (Ω : M) (j : Input bank y) :
    ∃ f : (x.cat → ℝ) →ₗ[ℝ] ℝ,
      ∀ i : Input bank x, f i.value = d.pair i.g j.g i.value j.value Ω := by
  obtain ⟨K,hq⟩ := j.quoted
  obtain ⟨f,hf⟩ := PlotAPI.exists_plot.{u,v,u} Ω hd hx j.good hq
  exact ⟨f, fun i => hf.local_pair hd i.good i.quoted⟩

def Represents (d : Deal x y M) (bank : Bank S) (Ω : M)
    (b : (x.cat → ℝ) →ₗ[ℝ] (y.cat → ℝ) →ₗ[ℝ] ℝ) : Prop :=
  ∀ (i : Input bank x) (j : Input bank y),
    b i.value j.value = d.pair i.g j.g i.value j.value Ω

/-- Real bill. -/
def bill (d : Deal x y M) (bank : Bank S) (Ω : M) :
    (x.cat → ℝ) →ₗ[ℝ] (y.cat → ℝ) →ₗ[ℝ] ℝ := by
  classical
  exact if h : ∃ b, d.Represents bank Ω b then h.choose else 0

theorem bill_represents [TensorMeasured S] [ValueAPI.{u,v}]
    [PlotAPI.{u,v,u}] [PlotAPI.{v,u,v}]
    (hd : d.Good bank) (hx : x.Covers) (hy : y.Covers) (Ω : M) :
    d.Represents bank Ω (d.bill bank Ω) := by
  suffices he : ∃ b, d.Represents bank Ω b by
    rw [bill, dite_eq_left he]
    exact he.choose_spec
  apply bilinear_table (first hd hx Ω)
  intro i
  obtain ⟨f,hf⟩ := first hd.swap hy Ω i
  exact ⟨f, fun j => (hf j).trans
    ((ValueAPI.law hd i.good j.good).swap Ω i.quoted j.quoted)⟩

theorem Represents.eq {b} (hb : d.Represents bank Ω b)
    {g : Booth x} {χ} (hg : g.Good) (hh : h.Good) (qx : Quoted bank g χ)
    (qy : Quoted bank h ψ) :
    b χ ψ = d.pair g h χ ψ Ω :=
  hb ⟨g,χ,hg,qx⟩ ⟨h,ψ,hh,qy⟩

end Deal

section
variable {I J : Type}

/-- Complex readings: real part. -/
def cr (χ : I → ℂ) := fun i => (χ i).re
def ci (χ : I → ℂ) := fun i => (χ i).im

@[simp] theorem cr_add (χ ψ : I → ℂ) : cr (χ + ψ) = cr χ + cr ψ := rfl
@[simp] theorem ci_add (χ ψ : I → ℂ) : ci (χ + ψ) = ci χ + ci ψ := rfl

@[simp] theorem cr_smul (z : ℂ) (χ : I → ℂ) :
    cr (z • χ) = z.re • cr χ - z.im • ci χ := by ext i; exact Complex.mul_re _ _

@[simp] theorem ci_smul (z : ℂ) (χ : I → ℂ) :
    ci (z • χ) = z.re • ci χ + z.im • cr χ := by ext i; exact Complex.mul_im _ _

variable (b : (I → ℝ) →ₗ[ℝ] (J → ℝ) →ₗ[ℝ] ℝ)

def complexRight (χ : I → ℂ) : (J → ℂ) →ₗ[ℂ] ℂ where
  toFun ψ := ⟨b (cr χ) (cr ψ) - b (ci χ) (ci ψ), b (cr χ) (ci ψ) + b (ci χ) (cr ψ)⟩
  map_add' ψ ρ := by apply Complex.ext <;> simp <;> ring
  map_smul' z ψ := by apply Complex.ext <;> simp <;> ring

@[simp] theorem complexRight_apply χ ψ : complexRight b χ ψ =
    ⟨b (cr χ) (cr ψ) - b (ci χ) (ci ψ), b (cr χ) (ci ψ) + b (ci χ) (cr ψ)⟩ := rfl

def complex : (I → ℂ) →ₗ[ℂ] (J → ℂ) →ₗ[ℂ] ℂ where
  toFun := complexRight b
  map_add' χ χ' := by
    apply LinearMap.ext
    intro ψ
    apply Complex.ext <;> simp <;> ring
  map_smul' z χ := by
    apply LinearMap.ext
    intro ψ
    apply Complex.ext <;> simp <;> ring

theorem complex_re χ ψ :
    (complex b χ ψ).re = b (cr χ) (cr ψ) - b (ci χ) (ci ψ) := rfl

theorem complex_im χ ψ :
    (complex b χ ψ).im = b (cr χ) (ci ψ) + b (ci χ) (cr ψ) := rfl

theorem complex_norm_le χ ψ :
    ‖complex b χ ψ‖ ≤ |b (cr χ) (cr ψ)| + |b (ci χ) (ci ψ)| +
      (|b (cr χ) (ci ψ)| + |b (ci χ) (cr ψ)|) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [complex_re, complex_im]
  exact add_le_add (abs_sub _ _) (abs_add_le _ _)

end

namespace Deal

variable {d : Deal x y M} {bank : Bank S}

/-- Complex bill. -/
def ink (d : Deal x y M) (bank : Bank S) (Ω : M) :=
  complex (d.bill bank Ω)

def CQuotes (bank : Bank S) (g : Booth x) (χ : x.cat → ℂ) (K : ℝ) :=
  Quotes bank g.station (cr χ) K ∧ Quotes bank g.station (ci χ) K

variable {g : Booth x} {h : Booth y} {χ : x.cat → ℂ} {ψ : y.cat → ℂ} {K L : ℝ}

structure Accounts (d : Deal x y M) (bank : Bank S) : Prop where
  account (Ω) : d.Represents bank Ω (d.bill bank Ω)
  law (g : Booth x) (h : Booth y) : g.Good → h.Good → d.Law bank g h

theorem accounts [TensorMeasured S] [ValueAPI.{u,v}] [PlotAPI.{u,v,u}] [PlotAPI.{v,u,v}]
    (hd : d.Good bank) (hx : x.Covers) (hy : y.Covers) :
    d.Accounts bank :=
  ⟨bill_represents hd hx hy, fun _ _ => ValueAPI.law hd⟩

theorem Accounts.bill_swap (a : d.Accounts bank) (b : d.swap.Accounts bank)
    (i : Input bank x) (j : Input bank y) (Ω) :
    d.swap.bill bank Ω j.value i.value = d.bill bank Ω i.value j.value := by
  rw [a.account _ i j, b.account _ j i]
  exact (a.law _ _ i.good j.good).swap Ω i.quoted j.quoted

theorem Accounts.bound (a : d.Accounts bank) (hg : g.Good) (hh : h.Good)
    (qx : CQuotes bank g χ K) (qy : CQuotes bank h ψ L) (Ω) :
    ‖d.ink bank Ω χ ψ‖ ≤ 16 * K * L * d.mass g.box h.box Ω := by
  have bnd {u v} (q₁ : Quotes bank g.station u K) (q₂ : Quotes bank h.station v L) :
      |d.bill bank Ω u v| ≤ 4 * K * L * d.mass g.box h.box Ω := by
    rw [(a.account Ω).eq hg hh ⟨_,q₁⟩ ⟨_,q₂⟩]
    exact (a.law _ _ hg hh).bound Ω q₁ q₂
  refine (complex_norm_le ..).trans ?_
  exact (add_le_add (add_le_add (bnd qx.1 qy.1) (bnd qx.2 qy.2))
    (add_le_add (bnd qx.1 qy.2) (bnd qx.2 qy.1))).trans (le_of_eq (by ring))

end Deal
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
