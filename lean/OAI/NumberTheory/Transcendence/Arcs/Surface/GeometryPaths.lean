module

public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Geometry
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Cocycle
public import OAI.NumberTheory.Transcendence.Curves.PathTopology

/-!
# Paths for surface geometry

Auxiliary tools. Glue with specified speeds. Relativity of path classes of nearby paths.
Interval Lipschitz bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface
namespace GeometryProof

open Topology Set
open Filter hiding mk
open Curves (πpath)
open Path.Homotopic.Quotient
open scoped unitInterval

section cut

variable {X : Type*} [TopologicalSpace X] {x y z : X}

/-- Initial and final pieces (cast the endpoint). -/
def front (p : Path x y) (t : I) : Path x (p t) := (p.subpath 0 t).cast p.source.symm rfl

def back (p : Path x y) (t : I) : Path (p t) y := (p.subpath t 1).cast rfl p.target.symm

/-- p and q are the two subpaths obtained by cutting r at time t. -/
structure Split (r : Path x z) (t : I) (p : Path x y) (q : Path y z) : Prop where
  intro ::
  left (u : I) : r (Icc.convexComb 0 t u) = p u
  right (u : I) : r (Icc.convexComb t 1 u) = q u

lemma split (r : Path x y) (t : I) : Split r t (front r t) (back r t) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Eliminate endpoint casts when comparing data. -/
lemma of_pointwise {x' y' : X} {p : Path x y} {q : Path x' y'} (h : ∀ t, p t = q t)
    (P : ∀ {x' y'}, Path x' y' → Prop) (hp : P p) : P q := by
  have hx : x = x' := by simpa using h 0
  have hy : y = y' := by simpa using h 1
  subst x' y'
  rwa [← show p = q by ext t; apply h]

lemma mk_sub_trans_sub (p : Path x y) (a b c : I) :
    (mk (p.subpath a b)).trans (mk (p.subpath b c)) = mk (p.subpath a c) := by
  rw [← mk_trans]
  exact eq.mpr ⟨.subpathTransSubpath ..⟩

lemma front_back (r : Path x y) (t : I) :
    (mk (front r t)).trans (mk (back r t)) = mk r := by
  rw [front, back, mk_cast, mk_cast, ← Curves.πpath.cast_trans, mk_sub_trans_sub]
  simp

lemma front_subpath (p : Path x y) (a b : I) :
    (mk (front p a)).trans (mk (p.subpath a b)) = mk (front p b) := by
  simpa [front, mk_sub_trans_sub] using Curves.πpath.cast_trans (mk (p.subpath 0 a)) (mk (p.subpath a b))
    p.source.symm rfl rfl |>.symm

lemma Split.trans {p : Path x y} {q : Path y z} {r : Path x z} {t : I}
    (h : Split r t p q) : (mk p).trans (mk q) = mk r := by
  have e : r t = y := by simpa using h.left 1
  subst y
  rw [← show front r t = p by ext; exact h.left _, ← show back r t = q by ext; exact h.right _]
  exact front_back ..

lemma exists_split (p : Path x y) (q : Path y z) {t : I} (h₀ : 0 < t) (h₁ : t < 1) :
    ∃ r, Split r t p q := by
  have ht : (t : ℝ) ≠ 0 := ne_of_gt h₀
  have ht' : 1 - (t : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr h₁)
  let f (s : I) := p.extend (s / (t : ℝ))
  let g (s : I) := q.extend (((s : ℝ) - t) / (1 - (t : ℝ)))
  have e : f t = g t := by simp [f, g, ht]
  let r (s : I) := if s ≤ t then f s else g s
  have hl (u : I) : r (Icc.convexComb 0 t u) = p u := by
    unfold r
    rw [ite_eq_left (Icc.convexComb_le h₀.le u)]
    simp [f, ht]
  have hr (u : I) : r (Icc.convexComb t 1 u) = q u := by
    have hz (s : I) (hs : t ≤ s) : r s = g s := by
      rcases hs.eq_or_lt with h|h
      · simpa [← h, r]
      · exact ite_eq_right h.not_ge
    rw [hz _ (Icc.le_convexComb h₁.le _)]
    unfold g
    rw [show _ / (1 - (t : ℝ)) = (u : ℝ) from (div_eq_iff ht').mpr (by simp; ring)]
    simp
  exact ⟨⟨⟨r, .if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (by simpa)⟩,
    by simpa using hl 0, by simpa using hr 1⟩, hl, hr⟩

end cut

section interval

lemma dist_eq {a b : I} (h : a ≤ b) : dist a b = (b : ℝ) - a := by
  rw [dist_comm, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ b from h))]

lemma dist_add {a b c : I} (h : a ≤ b) (k : b ≤ c) : dist a b + dist b c = dist a c := by
  rw [dist_eq h, dist_eq k, dist_eq (h.trans k)]
  ring

lemma dist_comb (a b t u : I) :
    dist (Icc.convexComb a b t) (Icc.convexComb a b u) = dist a b * dist t u := by
  simp only [Subtype.dist_eq, Real.dist_eq, Icc.coe_convexComb]
  rw [abs_sub_comm (a : ℝ), ← abs_mul]
  congr 1
  ring

/-- Lip patching: center-local bound. -/
lemma patch {Y : Type*} [PseudoMetricSpace Y] (f : I → Y) (C : ℝ)
    (h : ∀ t, ∀ᶠ u in 𝓝 t, dist (f t) (f u) ≤ C * dist t u) (t u : I) :
    dist (f t) (f u) ≤ C * dist t u := by
  wlog le : t ≤ u generalizing t u
  · rw [dist_comm, dist_comm t]
    exact this _ _ (le_of_not_ge le)
  let P (t u : I) := dist (f t) (f u) ≤ C * dist t u
  let s := {x | x ∈ Icc t u ∧ P t x}
  have hs : s.Nonempty := ⟨t, left_mem_Icc.mpr le, by simp [P]⟩
  let v := sSup s
  have hv : IsLUB s v := isLUB_csSup hs
  have vu : v ≤ u := hv.2 fun _ hx => hx.1.2
  have prop {x y} (hx : x ∈ s) (hxy : x ≤ y) (hy : y ≤ u) (p : P x y) : y ∈ s := by
    refine ⟨⟨hx.1.1.trans hxy, hy⟩, le_trans (dist_triangle _ (f x) _) ?_⟩
    rw [← dist_add hx.1.1 hxy, mul_add]
    exact add_le_add hx.2 p
  obtain ⟨x,hx,p⟩ := ((hv.frequently_mem hs).and_eventually
    ((h v).filter_mono nhdsWithin_le_nhds)).exists
  rw [dist_comm, dist_comm v] at p
  have m := prop hx (hv.1 hx) vu p
  rcases vu.eq_or_lt with e|l
  · exact show P t u from e ▸ m.2
  have : (𝓝[>] v).NeBot := nhdsGT_neBot_of_exists_gt ⟨u,l⟩
  obtain ⟨y,⟨p,yu⟩,hy⟩ := ((((h v).and (eventually_lt_nhds l)).filter_mono
    nhdsWithin_le_nhds).and (show ∀ᶠ y in 𝓝[>] v, v < y from self_mem_nhdsWithin)).exists
  exact False.elim (hy.not_ge (hv.1 (prop m hy.le yu.le p)))

end interval

section nearby

variable {X : Type*} [TopologicalSpace X]

/-- Hypothesis: each point has a simply connected neighborhood. -/
def Disks (X : Type*) [TopologicalSpace X] := ∀ x : X, ∃ s ∈ 𝓝 x, IsSimplyConnected s

private def Small (δ : ∀ x y : X, πpath x y) :=
  ∀ ⦃x : X⦄ ⦃s⦄, s ∈ 𝓝 x → ∀ᶠ y in 𝓝 x, ∃ p : Path x y, mk p = δ x y ∧ range p ⊆ s

private lemma Disks.small [PathConnectedSpace X] [LocallyPathConnectedSpace X] (h : Disks X) :
    ∃ δ, Small (X := X) δ ∧ ∀ x, δ x x = .refl x := by
  choose s hs sc using h
  have a (x y : X) : ∃ c : πpath x y, ∀ p : Path x y, range p ⊆ s x → mk p = c := by
    by_cases e : ∃ p : Path x y, range p ⊆ s x
    · obtain ⟨p,hp⟩ := e
      exact ⟨_, fun _ hq => Curves.path_class_eq (sc x) hq hp⟩
    · exact ⟨mk (PathConnectedSpace.somePath x y), fun p hp => (e ⟨p,hp⟩).elim⟩
  choose δ m using a
  refine ⟨δ, ?_, fun x => ?_⟩
  · intro x t ht
    filter_upwards [pathComponentIn_mem_nhds (inter_mem (hs x) ht)] with y hy
    obtain ⟨p,hp⟩ := hy
    exact ⟨p, m _ _ p (range_subset_iff.mpr fun u => (hp u).1),
      range_subset_iff.mpr fun u => (hp u).2⟩
  · simpa using (m x x (.refl x)
      (range_subset_iff.mpr fun _ => mem_of_mem_nhds (hs x))).symm

/-- Small subpaths, stable in nearby paths. -/
lemma small_sub {x y : X} (p : Path x y) (t : I) {s : Set X} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ z : C(I, X) × I × I in 𝓝 (p.toContinuousMap,t,t),
      ∀ u : I, z.1 (Icc.convexComb z.2.1 z.2.2 u) ∈ s := by
  suffices ∀ᶠ z : C(I, X) × I × I in 𝓝 (p.toContinuousMap,t,t),
      ∀ u ∈ (univ : Set I), z.1 (Icc.convexComb z.2.1 z.2.2 u) ∈ s by simpa
  refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
  exact ((continuous_fst.fst.eval (Icc.continuous_convexComb_prod.comp
    (continuous_fst.snd.fst.prodMk (continuous_fst.snd.snd.prodMk continuous_snd)))).tendsto
      ((p.toContinuousMap,t,t),u)) (by simpa using hs)

lemma small_sub' {x y : X} (p : Path x y) (t : I) {s : Set X} (hs : s ∈ 𝓝 (p t)) :
    ∀ᶠ u in 𝓝 t, range (p.subpath t u) ⊆ s := by
  filter_upwards [(tendsto_const_nhds.prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually (small_sub p t hs)] with _ h
  exact range_subset_iff.mpr h

variable {x y : X} {p : Path x y}
  {A : Type*} {l : Filter A} {x' y' : A → X} {q : ∀ i, Path (x' i) (y' i)}

private lemma nearby (h : Disks X)
    (hq : Tendsto (fun i => (q i).toContinuousMap) l (𝓝 p.toContinuousMap))
    {δ} (hd : Small (X := X) δ) :
    ∀ᶠ i in l, (δ x (x' i)).trans (mk (q i)) = (mk p).trans (δ y (y' i)) := by
  have ev (t) : Tendsto (fun i => q i t) l (𝓝 (p t)) := hq.eval tendsto_const_nhds
  let R (t : I) := ∀ᶠ i in l,
    (δ (p 0) _).trans (mk ((q i).subpath 0 t)) = (mk (p.subpath 0 t)).trans (δ (p t) (q i t))
  have lc : IsLocallyConstant R := by
    refine (IsLocallyConstant.iff_eventually_eq R).mpr fun t => ?_
    obtain ⟨s,hs,sc⟩ := h (p t)
    have qsmall : ∀ᶠ u in 𝓝 t, ∀ᶠ i in l, range ((q i).subpath t u) ⊆ s := by
      refine Eventually.curry (p := fun a => range ((q a.2).subpath t a.1) ⊆ s) ?_
      have step := ((hq.comp tendsto_snd).prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        tendsto_fst)).eventually (small_sub p t hs)
      exact step.mono fun _ => range_subset_iff.mpr
    filter_upwards [small_sub' p t hs, qsmall, (p.continuous.tendsto t).eventually
      (eventually_eventually_nhds.mpr hs)] with u pu qu hu
    refine propext (eventually_congr ?_)
    filter_upwards [qu, (ev t).eventually (hd hs), (ev u).eventually (hd hu)] with i qp a b
    have e : (δ (p t) _).trans (mk ((q i).subpath t u)) =
        (mk (p.subpath t u)).trans (δ _ _) := by
      obtain ⟨c,hc,m⟩ := a
      obtain ⟨d,hd,n⟩ := b
      rw [← hc, ← hd, ← mk_trans, ← mk_trans]
      exact Curves.path_class_eq sc (by rw [Path.trans_range]; exact union_subset m qp)
        (by rw [Path.trans_range]; exact union_subset pu n)
    rw [← mk_sub_trans_sub (q i) 0 t u, ← mk_sub_trans_sub p 0 t u,
        ← trans_assoc, trans_assoc (mk (p.subpath ..)), ← e, ← trans_assoc]
    exact ⟨Curves.πpath.trans_right_cancel _, fun h => by rw [h]⟩
  have hz : R 0 := Eventually.of_forall fun i => by simp
  filter_upwards [show R 1 from (lc.apply_eq_of_preconnectedSpace 0 1).mp hz] with i hi
  rw [Path.subpath_zero_one, Path.subpath_zero_one] at hi
  have aux : ∀ {a b c d} (e : a = x) (f : b = y) (g : c = x' i) (k : d = y' i),
      (δ _ _).trans (mk ((q i).cast g k)) = (mk (p.cast e f)).trans (δ _ _) →
      (δ _ _).trans (mk (q i)) = (mk p).trans (δ _ _) := by
    rintro _ _ _ _ rfl rfl rfl rfl
    exact id
  exact aux _ _ _ _ hi

variable [PathConnectedSpace X] [LocallyPathConnectedSpace X]

lemma Disks.localPath (h : Disks X) :
    IsLocallyConstant (mk : Path x y → πpath x y) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun p => ?_
  obtain ⟨δ,hd,m⟩ := h.small
  have c : Continuous (fun r : Path x y => r.toContinuousMap) :=
    continuous_induced_dom
  simpa [m] using nearby h (c.tendsto p) hd

/-- Cocycle evaluations near a path: endpoint difference formula. -/
lemma Disks.nearby_ev (h : Disks X)
    (hq : Tendsto (fun i => (q i).toContinuousMap) l (𝓝 p.toContinuousMap))
    {c : Cocycle X ℂ} {U V : Set X} (u : U ∈ 𝓝 x) (v : V ∈ 𝓝 y)
    {f g} (hf : Primitive c U f) (hg : Primitive c V g) :
    ∀ᶠ i in l, c.ev (mk (q i)) - c.ev (mk p) = g (y' i) - g y - (f (x' i) - f x) := by
  obtain ⟨δ,hd,-⟩ := h.small
  have hx : Tendsto x' l (𝓝 x) := by simpa using hq.eval (tendsto_const_nhds (x := 0))
  have hy : Tendsto y' l (𝓝 y) := by simpa using hq.eval (tendsto_const_nhds (x := 1))
  filter_upwards [nearby h hq hd, hx.eventually (hd u), hy.eventually (hd v)] with i hi xi yi
  obtain ⟨r,hr,m⟩ := xi
  obtain ⟨s,hs,n⟩ := yi
  have e := congrArg c.ev hi
  rw [c.trans, c.trans, ← hr, ← hs, hf _ m, hg _ n] at e
  rw [sub_eq_sub_iff_add_eq_add, add_comm]
  exact e.trans (add_comm ..)

end nearby

variable {B : Profile} (α : Raw B) {x y z x' y' : B.X}

section dev
variable (p : Path x y)

lemma ev_subpath (t u : I) :
    α.c.ev (mk (p.subpath t u)) = α.dev p u - α.dev p t := α.c.subpath p t u

lemma ev_front (t) : α.c.ev (mk (front p t)) = α.dev p t := by simp [front, Raw.dev]
lemma dev_zero : α.dev p 0 = 0 := by simp [Raw.dev]
lemma dev_one : α.dev p 1 = α.c.ev (mk p) := by simp [Raw.dev]
lemma dev_refl (t) : α.dev (.refl x) t = 0 := by
  change α.c.ev (mk (.refl x)) = _
  simp

lemma dev_cast (hx : x' = x) (hy : y' = y) :
    α.dev (p.cast hx hy) = α.dev p := by subst x' y'; rfl

lemma ev_congr (q : Path x' y') (e : ∀ t, p t = q t) :
    α.c.ev (mk p) = α.c.ev (mk q) :=
  of_pointwise e (fun q => α.c.ev (mk p) = α.c.ev (mk q)) rfl

lemma dev_congr (q : Path x' y') (e : ∀ t, p t = q t) :
    α.dev p = α.dev q := of_pointwise e (fun q => α.dev p = α.dev q) rfl

lemma dev_subpath (t u v) :
    α.dev (p.subpath t u) v = α.dev p (Icc.convexComb t u v) - α.dev p t := by
  rw [← ev_subpath]
  unfold Raw.dev
  refine ev_congr _ _ _ fun s => ?_
  change p (Icc.convexComb t u (Icc.convexComb 0 v s)) = p (Icc.convexComb _ _ _)
  congr 1; ext; simp; ring

lemma dev_symm (t : I) :
    α.dev p.symm t = α.dev p (σ t) - α.c.ev (mk p) := by
  rw [← dev_one, ← ev_subpath]
  unfold Raw.dev
  refine ev_congr _ _ _ fun s => ?_
  change p (σ (Icc.convexComb 0 t s)) = p (Icc.convexComb 1 (σ t) s)
  congr 1; ext; simp; ring

lemma dev_of_primitive {U f} (hf : Primitive α.c U f) (h : range p ⊆ U) (t : I) :
    α.dev p t = f (p t) - f x := by
  unfold Raw.dev
  rw [hf, p.source]
  rw [Path.range_subpath]
  exact (image_subset_range ..).trans h

lemma Split.dev_left {r : Path x z} {t} {p : Path x y} {q : Path y z}
    (h : Split r t p q) (u : I) :
    α.dev r (Icc.convexComb 0 t u) = α.dev p u := by
  rw [← dev_congr α (r.subpath 0 t) p h.left, dev_subpath, dev_zero, sub_zero]

lemma Split.dev_right {r : Path x z} {t} {p : Path x y} {q : Path y z}
    (h : Split r t p q) (u : I) :
    α.dev r (Icc.convexComb t 1 u) = α.dev q u + α.dev r t := by
  rw [← dev_congr α (r.subpath t 1) q h.right, dev_subpath, sub_add_cancel]

end dev

section cost
variable {α} {a b : ℝ} {p : Path x y}

lemma cost_ev (h : α.Cost p a) : ‖α.c.ev (mk p)‖ ≤ a := by
  simpa [dev_zero, dev_one, Subtype.dist_eq] using h 1 0

lemma cost_nonneg (h : α.Cost p a) : 0 ≤ a := (norm_nonneg _).trans (cost_ev h)

lemma cost_mono (h : α.Cost p a) (hab : a ≤ b) : α.Cost p b :=
  fun t u => (h t u).trans (mul_le_mul_of_nonneg_right hab dist_nonneg)

lemma cost_refl (α : Raw B) (x) : α.Cost (.refl x) 0 := by intro t u; simp [dev_refl]

lemma cost_cast (h : α.Cost p a) (hx : x' = x) (hy : y' = y) :
    α.Cost (p.cast hx hy) a := by subst x' y'; exact h

lemma cost_subpath (h : α.Cost p a) (t u : I) :
    α.Cost (p.subpath t u) (a * dist t u) := by
  intro s v
  rw [dev_subpath, dev_subpath, dist_sub_right, mul_assoc, ← dist_comb]
  exact h _ _

lemma cost_symm (h : α.Cost p a) : α.Cost p.symm a := by
  intro t u
  rw [dev_symm, dev_symm, dist_sub_right]
  have e : dist (σ t) (σ u) = dist t u := by
    change dist (1-(t:ℝ)) (1-(u:ℝ)) = _
    rw [dist_sub_left]; rfl
  rw [← e]
  exact h _ _

lemma decompose {a b c : I} (h : a ≤ b) (k : b ≤ c) :
    ∃ u : I, b = Icc.convexComb a c u := ⟨_, Icc.eq_convexComb h k⟩

lemma Split.cost {r : Path x z} {t} {q : Path y z}
    (h : Split r t p q)
    (hp : α.Cost p (a * dist 0 t)) (hq : α.Cost q (a * dist t 1)) :
    α.Cost r a := by
  let P (s u : I) := dist (α.dev r s) (α.dev r u) ≤ a * dist s u
  have left {s u} (hs : s ≤ t) (hu : u ≤ t) : P s u := by
    obtain ⟨s,rfl⟩ := decompose unitInterval.nonneg' hs
    obtain ⟨u,rfl⟩ := decompose unitInterval.nonneg' hu
    unfold P
    rw [h.dev_left, h.dev_left, dist_comb, ← mul_assoc]
    exact hp s u
  have right {s u} (hs : t ≤ s) (hu : t ≤ u) : P s u := by
    obtain ⟨s,rfl⟩ := decompose hs unitInterval.le_one'
    obtain ⟨u,rfl⟩ := decompose hu unitInterval.le_one'
    unfold P
    rw [h.dev_right, h.dev_right, dist_add_right, dist_comb, ← mul_assoc]
    exact hq s u
  apply patch
  intro s
  rcases lt_trichotomy s t with hs|rfl|hs
  · exact (eventually_lt_nhds hs).mono (fun _ hu => left hs.le hu.le)
  · exact Eventually.of_forall fun u =>
      (le_total u s).elim (left le_rfl) (right le_rfl)
  · exact (eventually_gt_nhds hs).mono (fun _ hu => right hs.le hu.le)

lemma cost_glue {q : Path y z} (ha : 0 < a) (hb : 0 < b)
    (hp : α.Cost p a) (hq : α.Cost q b) :
    ∃ r, mk r = (mk p).trans (mk q) ∧ α.Cost r (a + b) := by
  have hab := add_pos ha hb
  have h₀ := div_pos ha hab
  have h₁ : a / (a+b) < 1 := (div_lt_one hab).mpr (by linarith)
  let t : I := ⟨_, h₀.le, h₁.le⟩
  obtain ⟨r,h⟩ := exists_split p q (t := t) h₀ h₁
  have e : (a+b) * (t : ℝ) = a := mul_div_cancel₀ _ hab.ne'
  refine ⟨_, h.trans.symm, h.cost ?_ ?_⟩
  · simpa [dist_eq unitInterval.nonneg', e]
  · rw [dist_eq unitInterval.le_one', mul_sub, e]
    simpa

end cost

section straight
variable {α} {p : Path x y}

lemma straight_of_dev {w : ℂ} (h : ∀ t, α.dev p t = (t : ℝ) • w) :
    α.Straight p ∧ α.c.ev (mk p) = w := by
  have e : α.c.ev (mk p) = w := by simpa [dev_one] using h 1
  exact ⟨fun t => by rw [h,e], e⟩

lemma cost_straight (h : α.Straight p) : α.Cost p ‖α.c.ev (mk p)‖ := by
  intro t u
  rw [h,h, dist_eq_norm, ← sub_smul, norm_smul, Subtype.dist_eq, dist_eq_norm, mul_comm]

lemma sub_straight (h : α.Straight p) (t u : I) : α.Straight (p.subpath t u) := by
  intro v
  rw [dev_subpath, ev_subpath, h, h, h, ← sub_smul, ← sub_smul, smul_smul, Icc.coe_convexComb]
  congr 1
  ring

lemma straight_symm (h : α.Straight p) : α.Straight p.symm := by
  intro t
  rw [dev_symm, h, mk_symm, Cocycle.symm, unitInterval.coe_symm_eq, sub_smul, one_smul, smul_neg]
  abel

end straight

end GeometryProof
end OAI.NumberTheory.Transcendence.Arcs.Surface
