module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scan

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneLight
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.Probe.Angles
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-! # Seed concentration from a covering light -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory Filter Topology DG Probe

variable {ι σ : Type} [Fintype σ] {d : σ → ℕ}
variable {L : Lab ι} {s : Lab.Stencil σ ι}

section angles

open Lab

private theorem im_stencil (s : Stencil σ ι) (z) :
    im (s.route z) = s.route.vec (im z) := by
  rw [Route.im_run]
  have : s.route 0 = -rc (qr s.origin) := by
    simp [Stencil.route]
  rw [this, map_neg, im_rc, neg_zero, zero_add]

private lemma positions (c : s.Covers L) (d : σ → ℕ)
    {e : ℝ} (e0 : 0 < e) (a : σ → ℚ) :
    ∃ z ∈ Probe.upper, s.route z ∈ L.tube ∧
      left d z (real (a+1)) < e ∧ right d z (real (a+1+1+1)) < e := by
  obtain ⟨x,hx⟩ := L.exists_pos
  have mx : ic x ∈ L.tube := show L.Pos (im (ic x)) by simpa
  obtain ⟨w,hw,eq⟩ := c mx
  let b := -real (a+1+1)
  let Z (t : ℝ) := rc b + t • w
  let l := 𝓝[>] (0 : ℝ)
  have lim : ∀ i, Tendsto (fun t => Z t i) l (𝓝 (b i : ℂ)) := by
    intro i
    simpa [Z] using (tendsto_const_nhds (x := (b i : ℂ))).add
      ((show Tendsto id l (𝓝 0) from nhdsWithin_le_nhds).smul
        (tendsto_const_nhds (x := w i)))
  have imZ t : im (Z t) = t • im w := by simp [Z]
  have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  have upper : ∀ᶠ t in l, Z t ∈ Probe.upper := by
    filter_upwards [pos] with t ht
    change (orthant σ).Pos (im (Z t))
    rw [imZ]
    exact (orthant σ).smul ht hw
  have low : ∀ i, real (a+1) i + b i < 0 := by
    intro i; simp [b, real]
  have high : ∀ i, 0 < real (a+1+1+1) i + b i := by
    intro i; simp [b, real]
  obtain ⟨t,ht,hz,lt,rt⟩ := (pos.and (upper.and
    (((left_tendsto d lim upper low).eventually (gt_mem_nhds e0)).and
      ((right_tendsto d lim high).eventually (gt_mem_nhds e0))))).exists
  refine ⟨Z t,hz,?_,lt,rt⟩
  change L.Pos _
  rw [im_stencil, imZ, map_smul, ← im_stencil, eq, im_ic]
  exact L.smul ht hx

end angles

variable {C : DGCat.{0}} [Stable C] {p : (ι → ℂ) → Price C.triCat}
variable {M : Metal} {j : Light C M d} {r : ℝ}

namespace Metal

theorem ok_zero (m : M.Good) {x} (h : M.ok x) :
    M.price.Ge 0 x ∧ M.price.Low 0 x := by
  have a : M.price.High (-1 : ℤ) x := M.price.high_mono h.1 (by norm_num)
  have b := (m.integral.low_iff (k := 0) (p := -(1:ℝ)/2 + 1)
    (by norm_num) (by norm_num)).mp h.2
  rw [m.integral.high_iff_ge] at a
  constructor
  · simpa using a
  · simpa using b

end Metal

namespace Light

abbrev eval (j : Light C M d) (t : σ → ℚ) :=
  j.h ⋙ Probe.tests ℚ d M.C t

def Lit (j : Light C M d) (X : C.Obj) : Prop :=
  ∀ᶠ t in atTop, M.ok ((j.eval t).obj X)

variable [PricingAPI]

-- Faster unification of model/view/eval functors
set_option backward.isDefEq.lazyProjDelta false

theorem Shines.narrow (h : Shines j L s p r) (m : M.Good)
    (c : s.Covers L) (a : σ → ℚ) {e : ℝ} (e0 : 0 < e) :
    ∃ z ∈ upper, s.route z ∈ L.tube ∧
      ∀ X, (∀ t, a ≤ t → M.ok ((j.eval t).obj X)) →
        (p (s.route z)).Ioc (-e) e X := by
  obtain ⟨z,hz,u,left,right⟩ := positions c d e0 a
  refine ⟨z,hz,u,?_⟩
  intro X hx
  have cost := (h hz u).shows m
  have good (w : σ → ℚ) (h : ∀ i, a i < w i) :
      ∀ᶠ x in 𝓝 w, M.price.Ge 0 ((j.eval x).obj X) ∧ M.price.Low 0 ((j.eval x).obj X) := by
    have cmp : ∀ᶠ x in 𝓝 w, ∀ i, a i ≤ x i := eventually_all.mpr
      fun i => (continuous_apply i).continuousAt.eventually (le_mem_nhds (h i))
    exact cmp.mono fun x b => M.ok_zero m (hx x b)
  have model := Probe.model d ⟨_,m.complete⟩
  constructor
  · exact cost.high_iff.mp
      (model.recover_ge (p := 0) hz _ ((good (a+1) (by intro; simp)).mono fun _ w => w.1)
        (by linarith only [left]))
  · exact cost.low_iff.mp ((M.tariff m d z).low_mono
      (model.recover_low (p := 0) hz _
        ((good (a+1+1+1) (by intro; simp; linarith)).mono fun _ w => w.2))
      (by linarith only [right]))

theorem Shines.tiny (h : Shines j L s p r) (m : M.Good)
    (c : s.Covers L) {J : Type*} [Finite J] (X : J → C.Obj)
    (x : ∀ k, j.Lit (X k)) {e : ℝ} (e0 : 0 < e) :
    ∃ v ∈ L.tube, ∀ k, (p v).Ioc (-e) e (X k) := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (eventually_all.mpr x)
  obtain ⟨z,_,u,t⟩ := h.narrow m c a e0
  exact ⟨_,u,fun k => t _ (fun w b => ha w b k)⟩

variable [PrismLaw]

theorem Shines.detect (h : Shines j L s p r) (m : M.Good)
    (c : s.Covers L) {X Y : C.Obj} (x : j.Lit X) (y : j.Lit Y)
    {f g : X ⟶ Y} (eq : ∀ᶠ t in atTop, (j.eval t).map f = (j.eval t).map g) :
    f = g := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (x.and y)
  obtain ⟨z,hz,u,t⟩ := h.narrow m c a (show (0 : ℝ) < 1/2 by norm_num)
  rw [← sub_eq_zero]
  apply ((h hz u).shows m).display'.short_zero
    (t X (fun w b => (ha w b).1)).1
    (by convert (t Y (fun w b => (ha w b).2)).2 using 2; norm_num)
  rw [Functor.map_sub, sub_eq_zero]
  exact (PrismLaw.clean d m).faithful x y _ _ eq

end Light

theorem Portrait.Clean.iso
    {T B A : Type*} [Category* T] [Category* B] [Category* A]
    {P : Portrait T B A} (p : P.Clean) {X Y : B} (x : P.Lit X) (y : P.Lit Y)
    (f : X ⟶ Y) (h : ∀ᶠ t in P.high, IsIso ((P.view.map f).app t)) : IsIso f := by
  have a := x.and (y.and h)
  obtain ⟨g,hg⟩ := p.full _ a (fun _ ht => ht.2.1) (fun _ ht => ht.1)
    (fun t ht => @inv _ _ _ _ ((P.view.map f).app t) ht.2.2) (by
      intro t u k ht hu
      have := ht.2.2
      have := hu.2.2
      rw [← cancel_epi ((P.view.map f).app t),
          IsIso.hom_inv_id_assoc, ← (P.view.map f).naturality_assoc, IsIso.hom_inv_id,
          Category.comp_id])
  refine ⟨g,p.faithful x x _ _ (a.mono ?_),p.faithful y y _ _ (a.mono ?_)⟩
  all_goals
    intro t ht
    have := ht.2.2
    simp [hg t ht]

namespace Light

variable [PricingAPI] [PrismLaw]

set_option backward.isDefEq.lazyProjDelta false

theorem Shines.iso (h : Shines j L s p r) (m : M.Good)
    (c : s.Covers L) {X Y : C.Obj} (x : j.Lit X) (y : j.Lit Y)
    (f : X ⟶ Y) (u : ∀ᶠ t in atTop, IsIso ((j.eval t).map f)) :
    IsIso f := by
  obtain ⟨z,hz,v,_⟩ := h.narrow m c 0 one_pos
  have := ((h hz v).shows m).reflectsIsomorphisms
  have := (PrismLaw.clean d m).iso x y (j.h.map f) u
  exact isIso_of_reflects_iso _ j.h


/-- Composite of a light with probe panel tests. -/
abbrev view (j : Light C M d) :=
  j.h ⋙ (M.portrait d).view

variable {G : Graph} {x : G.Rep C.Obj}
  {H : Heart} {Y : Mint H}
  {R : Roll G (Line ℚ d) H.C}
  {k : Light C Y.metal d}

omit [PricingAPI] [Stable C] in
theorem lit
    (a : (R.post Y.up).Frame (x.post k.view))
    (m : Y.metal.Good)
    (high : ∀ i, ∀ᶠ t in probeHigh d, R.live i t)
    (i) : k.Lit (x.obj i) :=
  (PrismLaw.clean d m).lit (R := R.post Y.up)
    ⟨high,fun {i t} _ => (Y.lift (R.obj i t)).2⟩ (a.vertex i)

/-- Seed detection. The same frame used for checking seed equations
can also be used for comparing lifts of the positive evaluations. -/
theorem Shines.scan (h : Shines k L s p r)
    (a : (R.post Y.up).Frame (x.post k.view))
    (m : Y.metal.Good) (c : s.Covers L)
    (high : ∀ i, ∀ᶠ t in probeHigh d, R.live i t) :
    a.scan.Detects (probeHigh d) := by
  have w := lit a m high
  refine a.scan_detects ?_ high
    (fun _ _ z => h.detect m c (w _) (w _) z)
    (fun _ z => h.iso m c (w _) (w _) _ z)
  intro t
  change (k.eval t.level).Additive
  infer_instance

end Light
end OAI.NumberTheory.Langlands.LatticeModifications
