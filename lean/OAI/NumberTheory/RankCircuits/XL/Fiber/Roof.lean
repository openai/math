module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Sky
public import OAI.NumberTheory.RankCircuits.XL.Silk.Adj

/-!
# Affine charts

* Work directly with rings of functions specified by cuts. In particular
  there is an affine ring for each choice of base parameter t. The two
  most important charts are for axis and inverse-axis.
* Deck invariants are the obvious polynomials. Thus we have finiteness
  and Noetherianity, and the valuation specialization criterion applies.
* After inverting an element that is a unit at every vertical we can get
  any desired function integral at verticals. Clear poles horizontally
  using normalized shifts of t, normed down using the coefficient action.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

variable {t : X}

/-- Cuts for the chart containing t. -/
def roof (q) (t : X) := {w ∈ sky q | w t ≤ 1}

lemma roof_le : roof q t ⊆ sky q := fun _ h => h.1

lemma Seat.roof (r : Seat q) (h : r.w t ≤ 1) : r.w ∈ roof q t := ⟨r.cut,h⟩

variable [FiberAPI]

lemma BaseParam.roof (h : BaseParam q t) (s : Sail q) : s.w ∈ roof q t :=
  ⟨s.cut,(h.one s).le⟩

lemma roof_inv_slide {w} (hw : w ∈ roof q t)
    {a} (g : a ∈ harbor q) (h : a • t = t) :
    slide a⁻¹ w ∈ roof q t :=
  ⟨sky_slide hw.1 (inv_mem g),by rw [slide_inv,h]; exact hw.2⟩

/-- A unit at verticals. -/
def Shine (q) (x : X) := ∀ s : Sail q, s.w x = 1

namespace Shine
omit [FiberAPI]

variable {x y : X}

lemma one : Shine q 1 := fun s => map_one s.w

lemma mul (h : Shine q x) (k : Shine q y) : Shine q (x*y) :=
  fun s => by rw [map_mul,h s,k s,mul_one]

lemma ne (h : Shine q x) : x ≠ 0 := by mist only [h (mast q)]

lemma smul (h : Shine q x) {a} (g : a ∈ harbor q) : Shine q (a • x) :=
  fun s => by rw [← s.push_inv g]; exact h _

end Shine

namespace Page

variable (A : Page q) {x : X}

/-- The chart ring. -/
def B (A : Page q) (t) := A.rim (roof q t)

lemma mem_B : x ∈ A.B t ↔ x ∈ A.F ∧ ∀ w ∈ roof q t, w x ≤ 1 :=
  A.mem_rim roof_le

lemma boxB (t) : Box (A.B t) := A.box_rim roof_le

lemma B_le (t) : A.B t ≤ A.F := A.rim_le roof_le

lemma O_B (t) : A.O ≤ A.B t := A.constants_rim roof_le

lemma rollsB (m t) : Rolls (deck m) (A.B t) :=
  (A.rollsF m).mono le_rfl (A.B_le t)

lemma smul_B {A A' : Page q} {a} (g : a ∈ harbor q) (h : a • t = t)
    (hx : x ∈ A.B t) (xf : a • x ∈ A'.F) :
    a • x ∈ A'.B t :=
  A'.mem_B.mpr ⟨xf,fun w hw => by
    rw [← slide_inv]
    exact (A.mem_B.mp hx).2 _ (roof_inv_slide hw g h)⟩

lemma mono_B {A A' : Page q} (h : A ≤ A') (t) : A.B t ≤ A'.B t := by
  intro x hx
  obtain ⟨f,u⟩ := A.mem_B.mp hx
  exact A'.mem_B.mpr ⟨mono h f,u⟩

variable (p : BaseParam q t)
include p

lemma t_B : t ∈ A.B t := A.mem_B.mpr ⟨p.field A, fun _ h => h.2⟩

lemma adj_le : adj A.O t ≤ A.B t :=
  (A.boxO.adj_le (A.boxB t)).mpr ⟨A.O_B _,A.t_B p⟩

lemma staysB : Stays (deck (plinth q)) (A.B t) :=
  fun _ g _ hx => smul_B (Deck.in_harbor g) (p.quiet g) hx
    (A.staysF _ g (A.B_le _ hx))

lemma invariant : hush (deck (plinth q)) (A.B t) ≤ adj A.O t := by
  intro x hx
  obtain ⟨b,h⟩ := mem_hush.mp hx
  obtain ⟨f,s⟩ := A.mem_B.mp b
  obtain ⟨P,coeff,rfl⟩ := Passive.polynomial (pedestal q) p A.roots_plinth
    ⟨Deck.quiet.mp h,A.coeff f⟩
    (fun w place hw => s w (Seat.roof (q := q) ⟨w,place⟩ hw))
  refine in_adj fun i => A.integral (coeff i) ?_
  rw [← (mast q).const]
  exact ((p.crisp (mast q)).coeff (IsAlgClosed.splits P) i).trans (s _ (p.roof _))

lemma smallB : Noeth (adj A.O t) (A.B t) :=
  (A.rollsB _ _).noeth (A.staysB p) (A.boxB _) (A.invariant p) (A.adj_le p)
    (A.boxO.box_adj t) (A.boxO.noeth_adj A.integers.noeth t)

lemma noethB : Noeth (A.B t) (A.B t) :=
  (A.smallB p).enlarge (A.boxO.box_adj _) (A.boxB _) (A.adj_le p) (A.boxB _).over

lemma seatB {r : Seat q} (h : t ∈ r.D) : A.B t ≤ r.D :=
  r.finite (A.boxO.box_adj t)
    ((A.boxO.adj_le r.ring.box).mpr ⟨r.O _,h⟩)
    (A.boxB t) (A.smallB p).fg

/-- A cut made small, first allowing arbitrary constants. -/
private lemma nick (r : Seat q) (h : r.w t ≤ 1) :
    ∃ x ∈ full A.M, Shine q x ∧ r.w x < 1 ∧ ∀ w ∈ roof q t, w x ≤ 1 := by
  obtain ⟨c,e⟩ := Passive.residue r.place h
  obtain ⟨d,vd⟩ : ∃ d, v q d = max 1 (v q c) := by
    rcases le_total 1 (v q c) with a | a
    · exact ⟨c,(max_eq_right a).symm⟩
    exact ⟨1,by rw [map_one,max_eq_left a]⟩
  have n : d ≠ 0 := by mist +canonProp only [vd]
  let x := (t - constX c) / constX d
  have shine : Shine q x := by
    intro s
    unfold x
    mist only [p.one s,(p.crisp s).lower c,s.const c,s.const d,vd]
  refine ⟨x,div_mem (sub_mem (A.level (p.field A)) (constX_mem_full ..))
    (constX_mem_full ..),shine,by mist only [r.place.trivial _ n,e],?_⟩
  rintro w ⟨(⟨u,rfl⟩|⟨s,rfl⟩),b⟩
  · mist only [b,u.place.trivial _ n,u.const_le c]
  exact (shine s).le

/-- Norm it down. -/
lemma pinch (r : Seat q) (h : r.w t ≤ 1) :
    ∃ x ∈ A.B t, Shine q x ∧ r.w x < 1 := by
  obtain ⟨x,xf,xs,xr,xb⟩ := A.nick p r h
  obtain ⟨u,m,k⟩ := quiet_product (A.orbit x)
  let y := ∏ i ∈ u, i
  have yf : y ∈ full A.M :=
    prod_mem fun i hi => by
      obtain ⟨_,g,rfl⟩ := (m hi).2
      exact smul_full (A.guard_integral g) xf
  have ys : Shine q y :=
    fun s => prod_abs_one fun i hi => by
      obtain ⟨_,g,rfl⟩ := (m hi).2
      exact xs.smul (A.guard_le g) s
  have yb w (b : w ∈ roof q t) : w y ≤ 1 :=
    prod_abs_le_one fun i hi => by
      obtain ⟨_,g,rfl⟩ := (m hi).2
      rw [← slide_inv]
      exact xb _ (roof_inv_slide b (A.guard_le g) (p.guard _ g))
  refine ⟨x*y,A.mem_B.mpr ⟨A.mem_F.mpr ⟨mul_mem xf yf,A.quiet.mp k⟩,
    fun _ b => by mist only [xb _ b,yb _ b]⟩,xs.mul ys,?_⟩
  mist only [xr,yb _ (r.roof h)]

lemma cutsB : Cuts (roof q t) A.F (A.B t) := by
  apply A.cuts_rim roof_le
  rintro w ⟨(⟨r,rfl⟩|⟨s,rfl⟩),h⟩
  · obtain ⟨x,b,u,e⟩ := A.pinch p r h
    exact ⟨x,b,u.ne,e⟩
  exact ⟨_,A.O_B _ A.integers.rz,A.nz,s.small _⟩

lemma clearB (hx : x ∈ A.F) (j : ∀ s : Sail q, s.w x ≤ 1) :
    ∃ d ∈ A.B t, Shine q d ∧ d*x ∈ A.B t := by
  apply A.clear roof_le hx _ Shine.one (fun _ _ => Shine.mul)
  rintro w ⟨(⟨r,rfl⟩|⟨s,rfl⟩),h⟩ pole
  · exact A.pinch p r h
  exact (pole.not_ge (j s)).elim

omit p in
lemma live_seat (r : Seat q) : Live A.F r.w := by
  by_cases h : r.w (axis q) ≤ 1
  · obtain ⟨x,b,u,e⟩ := A.pinch (axis_param q) r h
    exact ⟨x,A.B_le _ b,u.ne,e⟩
  exact ⟨_,(inverse_axis q).field A,(inverse_axis q).ne,by mist only [h]⟩

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
