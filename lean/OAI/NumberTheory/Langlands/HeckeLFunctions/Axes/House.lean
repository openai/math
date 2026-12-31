module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Prism
import OAI.NumberTheory.Langlands.FundamentalCurve.FormsCross
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.Local

/-!
# Adjoining two independent gauges

The actor in the mixed criterion is built by adjoining two rational
actions on disjoint supports and localizing. It has a conservativity
property that persists on all finite supports. Thus the meter calculus
can be applied uniformly with finite supports.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Axes

open CategoryTheory FundamentalCurve Pairing Shadow

variable {k : Type} [Field k] {K : Kit k} {n : ℕ} {X : Axes K n}

namespace Actor

variable (b : X.Actor)

/-- Units reflected. -/
def Rich : Prop := ∀ x, IsUnit (b.act x) → IsUnit x

/-- Part supported on a given word (specified by its rows). -/
def slotSub (s : Finset X.P.I) : Subalgebra k b.R :=
  (X.d.onWord s).comap b.act

abbrev slot (s : Finset X.P.I) : CommAlgCat.{0} k := .of k (b.slotSub s)

abbrev inc (s) : b.slot s ⟶ b.R := CommAlgCat.ofHom (b.slotSub s).val

/-- Restrict to a slot. -/
def restrict {R : CommAlgCat.{0} k} {s} (f : R ⟶ b.R)
    (h : ∀ x, b.act (f x) ∈ X.d.onWord s) : R ⟶ b.slot s :=
  CommAlgCat.ofHom (f.hom.codRestrict _ h)

variable {b}

theorem slot_mono : Monotone b.slotSub :=
  fun _ _ h _ hx => X.d.mono h hx

theorem slot_unit (h : X.Law) {s} (x : b.slot s) (u : IsUnit (b.inc s x)) :
    IsUnit x := by
  let := h.play
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp u
  obtain ⟨z,hz,_,e⟩ := X.s.inv_word (x := b.act x.val) x.prop (X.s.rank_eq_one.mpr (u.map _))
  have ym : b.act y ∈ X.d.onWord s := by
    rw [← left_inv_eq_right_inv e
      ((map_mul b.act x.val y).symm.trans ((congrArg b.act hy).trans (map_one _)))]
    exact hz
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,ym⟩,Subtype.ext hy⟩

theorem Rich.slot (hb : b.Rich) (h : X.Law) {s} (x : b.slot s)
    (u : IsUnit (b.act (b.inc s x))) : IsUnit x :=
  slot_unit h x (hb _ u)

theorem Rich.good (hb : b.Rich) (h : X.Law) (s) :
    Trop.ManyUnits k (b.slot s) := by
  let := h.regular
  have r : (Reading.fixed (b.act.comp (b.inc s).hom)).OK X.meter :=
    Reading.ok_fixed (fun x => b.rat _)
  exact r.manyUnits_of_saturated r (fun x hx _ => hb.slot h x (hx 0))

theorem exists_slot (x : b.R) (s) :
    ∃ t, s ⊆ t ∧ x ∈ b.slotSub t := by
  classical
  obtain ⟨t,ht⟩ := X.d.cover (b.act x)
  exact ⟨s ∪ t,Finset.subset_union_left,X.d.mono Finset.subset_union_right ht⟩

end Actor

namespace Law

variable (h : X.Law) {R S : CommAlgCat.{0} k}

/-- Closedness for joint actions. -/
private lemma joint {ρ : R →ₐ[k] X.d.R} {σ : S →ₐ[k] X.d.R}
    (g) {P : X.d.R → Prop}
    (add : ∀ {x y}, P x → P y → P (x+y)) (mul : ∀ {x y}, P x → P y → P (x*y))
    (hr : ∀ x, P (ρ x)) (hs : ∀ y, P (σ y)) (z) :
    P (Meter.joint ρ σ g z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add]; exact add hx hy
  | tmul x y =>
    rw [Meter.joint, Algebra.TensorProduct.lift_tmul]
    exact mul (hr x) (hs y)

open Cardinal in
theorem avoid (X : Axes K n) (s : Finset X.P.I) :
    ∃ p : X.P.Move, ∀ i, p i ∉ s :=
  Place.exists_avoiding X.P.wire X.P.wire X.P.aleph0_le X.P.size
    (fun _ => (X.P.fiber _).ge) s ((mk_lt_aleph0_iff.mpr inferInstance).trans_le X.P.aleph0_le)

include h

theorem extend (a : X.Actor) {ρ : R →ₐ[k] X.d.R} (hr : ∀ x, X.s.rat (ρ x))
    (f : a.R ⟶ R) (p : X.P.Move) (hf : ∀ x, ρ (f x) = X.d.move p (a.act x)) :
    ∃ (b : X.Actor) (g : R ⟶ b.R),
      Nonempty (a.Over b) ∧ b.Rich ∧ ∀ x, b.act (g x) = ρ x := by
  let := h.regular
  let r := Reading.fixed ρ
  have ok : r.OK X.meter := Reading.ok_fixed hr
  let g : R ⟶ CommAlgCat.of k r.Local := CommAlgCat.ofHom r.inc
  have e x : r.localize.eval 0 (g x) = ρ x :=
    Reading.localize_inc _ _
  have hf' x : r.localize.eval 0 ((f ≫ g) x) = X.d.move p (a.act x) :=
    (e _).trans (hf x)
  let b : X.Actor := {
    R := CommAlgCat.of k r.Local
    act := r.localize.eval 0
    rat x := ok.localize.rat 0 x
    good := ok.manyUnits
    tracks i := by
      obtain ⟨_,t⟩ := a.tracks i
      exact ⟨_,a.track t _ _ hf'⟩ }
  refine ⟨b,g,⟨⟨f ≫ g,p,hf'⟩⟩,fun x hx => ?_,e⟩
  exact (Reading.localize_denom (r := r)).mp (fun _ => hx)

/-- House a rational action on a given support. -/
theorem house (a : X.Actor) {ρ : R →ₐ[k] X.d.R} (hr : ∀ x, X.s.rat (ρ x))
    {s} (hs : ∀ x, ρ x ∈ X.d.onWord s) :
    ∃ (b : X.Actor) (g : R ⟶ b.R),
      Nonempty (a.Over b) ∧ b.Rich ∧ ∀ x, b.act (g x) = ρ x := by
  let := h.play
  obtain ⟨p,hp⟩ := avoid X s
  let l := (X.d.move p).comp a.act
  have hl x : X.s.rat (l x) := (X.s.pres_move p).rat_iff.mpr (a.rat x)
  have g x y : Commute (l x) (ρ y) := by
    obtain ⟨t,ht⟩ := X.d.cover (a.act x)
    apply X.d.commute (X.d.move_mem p ht) (hs y)
    refine Finset.disjoint_left.mpr fun i hi => ?_
    obtain ⟨j,-,rfl⟩ := Finset.mem_map.mp hi
    exact hp j
  obtain ⟨b,f,o,hb,hf⟩ := h.extend a
    (joint g X.s.rat_add X.s.mul.rat hl hr)
    (Meter.left _ _) p (Meter.joint_left l ρ g)
  exact ⟨b,Meter.right _ _ ≫ f,o,hb,
    fun x => (hf _).trans (Meter.joint_right l ρ g x)⟩

/-- House two independent actions, retaining both prescribed placements. -/
theorem house_pair (a : X.Actor)
    {ρ : R →ₐ[k] X.d.R} (hr : ∀ x, X.s.rat (ρ x))
    {σ : S →ₐ[k] X.d.R} (hs : ∀ y, X.s.rat (σ y))
    {u v} (hu : ∀ x, ρ x ∈ X.d.onWord u) (hv : ∀ x, σ x ∈ X.d.onWord v)
    (d : Disjoint u v) :
    ∃ (b : X.Actor) (f : R ⟶ b.R) (g : S ⟶ b.R),
      Nonempty (a.Over b) ∧ b.Rich ∧
      (∀ x, b.act (f x) = ρ x) ∧ (∀ y, b.act (g y) = σ y) := by
  classical
  let := h.play
  have g x y : Commute (ρ x) (σ y) := X.d.commute (hu _) (hv _) d
  let W := X.d.onWord (u ∪ v)
  have supp z : Meter.joint ρ σ g z ∈ W :=
    joint g W.add_mem W.mul_mem
      (fun x => X.d.mono Finset.subset_union_left (hu x))
      (fun y => X.d.mono Finset.subset_union_right (hv y)) z
  obtain ⟨b,f,o,hb,hf⟩ := h.house a (joint g X.s.rat_add X.s.mul.rat hr hs) supp
  exact ⟨b,Meter.left _ _ ≫ f,Meter.right _ _ ≫ f,o,hb,
    fun x => (hf _).trans (Meter.joint_left ρ σ g x),
    fun y => (hf _).trans (Meter.joint_right ρ σ g y)⟩

end Law

end OAI.NumberTheory.Langlands.HeckeLFunctions.Axes
