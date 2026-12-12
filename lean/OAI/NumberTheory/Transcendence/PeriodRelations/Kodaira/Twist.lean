module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Metric
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

/-!
# Twisted forms

Forms with values in a holomorphic line bundle: specify pointwise in every
chart, locally represented in a frame via ordinary forms. This allows us
to transport operators without developing global vector bundles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X]

structure Spot (X : Type) [TopologicalSpace X] [Plots X] where
  n : ℕ
  e : Chart X (Cn n)
  y : Cn n
  hy : y ∈ e.target

abbrev Raw (X : Type) [TopologicalSpace X] [Plots X] :=
  (s : Spot X) → Ext (Cn s.n)

namespace Spot

def pt (s : Spot X) : X := s.e.symm s.y

def read (s : Spot X) {U : Opens X} : Form X U →ₗ[ℂ] Ext (Cn s.n) where
  toFun a := a.eval s.e.symm s.y
  map_add' _ _ := eval_add ..
  map_smul' _ _ := eval_smul ..

omit [CManifold X] [T2Space X] in
lemma read_mul (s : Spot X) {U : Opens X} (a b : Form X U) :
    s.read (a*b) = s.read a * s.read b := eval_mul ..

omit [CManifold X] [T2Space X] in
lemma read_mul_zero (s : Spot X) {u : Form X} (hu : u.HasDeg 0) (a) :
    s.read (u*a) = u.value s.pt • s.read a := by
  change (u*a).eval _ _ = _

  rw [eval_mul, hu.eval_deg_zero (s.e.symm.smoothAt s.hy), ← Algebra.smul_def]
  rfl

omit [CManifold X] [T2Space X] in
lemma reads_eq {U V : Opens X} {a : Form X U} {b : Form X V} (s : Spot X) :
    s.read a = s.read b ↔ a.EqAt b s.pt := by
  unfold pt
  rw [eqAt_chart s.e (s.e.map_target s.hy), s.e.right_inv s.hy]
  rfl

omit [T2Space X] in
lemma exists_pt (x : X) : ∃ s : Spot X, s.pt = x := by
  obtain ⟨_,e,h⟩ := CManifold.exists_dim x
  exact ⟨⟨_,e,_,e.map_source h⟩, e.left_inv h⟩

end Spot

def around (x : X) := comap Spot.pt (𝓝 x)

omit [CManifold X] [T2Space X] in
lemma tendsto_pt {x : X} : Tendsto Spot.pt (around x) (𝓝 x) := tendsto_comap

variable {x : X} {P : Spot X → Prop}

omit [CManifold X] [T2Space X] in
lemma around_iff : (∀ᶠ s in around x, P s) ↔ ∀ᶠ y in 𝓝 x, ∀ s, s.pt = y → P s := by
  constructor
  · rintro ⟨t,ht,h⟩
    filter_upwards [ht]
    rintro _ hy _ rfl
    exact h hy
  · intro h
    exact (tendsto_pt.eventually h).mono fun _ h => h _ rfl

omit [CManifold X] [T2Space X] in
lemma around_self {s : Spot X} (h : ∀ᶠ t in around s.pt, P t) : P s :=
  (around_iff.mp h).self_of_nhds _ rfl

omit [CManifold X] [T2Space X] in
lemma eventually_around (h : ∀ᶠ t in around x, P t) : ∀ᶠ y in 𝓝 x, ∀ᶠ t in around y, P t := by
  simp_rw [around_iff]
  exact (around_iff.mp h).eventually_nhds

omit [T2Space X] in
lemma around_read {U V : Opens X} {a : Form X U} {b : Form X V} :
    (∀ᶠ s in around x, s.read a = s.read b) ↔ ∀ᶠ y in 𝓝 x, a.EqAt b y := by
  simp only [Spot.reads_eq]
  refine ⟨fun h => ?_, fun h => tendsto_pt.eventually h⟩
  filter_upwards [around_iff.mp h] with y hy
  obtain ⟨s,rfl⟩ := Spot.exists_pt y
  exact hy s rfl

/-- Scalar germ realization. -/
lemma extend_scalar {f : X → ℂ} (hf : SmoothAt f x) :
    ∃ a : Form X, a.HasDeg 0 ∧ a.value =ᶠ[𝓝 x] f := by
  obtain ⟨b,hb,ts,_,_,eq⟩ := exists_bump_compact (s := {x}) (t := {y | SmoothAt f y})
    isCompact_singleton (by rw [nhdsSet_singleton]; exact hf.eventually)
  rw [nhdsSet_singleton] at eq
  have sm : SmoothOn (fun y => b y * f y) (⊤ : Opens X) := by
    intro y _
    by_cases h : y ∈ tsupport b
    · exact (hb y).ofReal.mul (ts h)
    · refine (regAt_const (c := 0)).congr ?_
      exact (notMem_tsupport_iff_eventuallyEq.mp h).mono fun _ e => by simp [e]
  refine ⟨ofFun _ sm, hasDeg_ofFun _, ?_⟩
  filter_upwards [eq] with y hy
  rw [value_ofFun (show y ∈ (⊤ : Opens X) from trivial)]
  simp [hy]

/-- Represents germ in frame f. -/
def Models (x : X) (A : Raw X) (f : X → ℂ) (a : Form X) : Prop :=
  ∀ᶠ s in around x, A s = f s.pt • s.read a

variable {f g : X → ℂ} {A B : Raw X} {a b : Form X} {L : Frames X}

namespace Models

omit [CManifold X] [T2Space X] in
lemma read {s : Spot X} (h : Models s.pt A f a) : A s = f s.pt • s.read a :=
  around_self h

omit [CManifold X] [T2Space X] in
lemma persist (h : Models x A f a) : ∀ᶠ y in 𝓝 x, Models y A f a :=
  eventually_around h

omit [CManifold X] [T2Space X] in
lemma add (ha : Models x A f a) (hb : Models x B f b) : Models x (A+B) f (a+b) := by
  filter_upwards [ha,hb] with s e d
  rw [Pi.add_apply, e, d, map_add, smul_add]

omit [CManifold X] [T2Space X] in
lemma sub (ha : Models x A f a) (hb : Models x B f b) : Models x (A-B) f (a-b) := by
  filter_upwards [ha,hb] with s e d
  rw [Pi.sub_apply, e, d, map_sub, smul_sub]

omit [CManifold X] [T2Space X] in
lemma smul (ha : Models x A f a) (c : ℂ) : Models x (c • A) f (c • a) := by
  filter_upwards [ha] with s e
  rw [Pi.smul_apply, e, map_smul, smul_comm]

omit [CManifold X] [T2Space X] in
lemma zero : Models x 0 f 0 :=
  Eventually.of_forall fun s => by rw [Pi.zero_apply, map_zero, smul_zero]

omit [T2Space X] in
lemma congr (ha : Models x A f a) (e : ∀ᶠ y in 𝓝 x, a.EqAt b y) : Models x A f b := by
  filter_upwards [ha, around_read.mpr e] with s h eq
  rw [h, eq]

omit [T2Space X] in
lemma unique (ha : Models x A f a) (hb : Models x A f b) (hf : ∀ᶠ y in 𝓝 x, f y ≠ 0) :
    ∀ᶠ y in 𝓝 x, a.EqAt b y := by
  rw [← around_read]
  filter_upwards [ha,hb,tendsto_pt.eventually hf] with s h k ne
  exact smul_right_injective _ ne (h.symm.trans k)

omit [CManifold X] [T2Space X] in
lemma switch (ha : Models x A f a) {u : Form X} (du : u.HasDeg 0)
    (eq : ∀ᶠ y in 𝓝 x, g y * u.value y = f y) : Models x A g (u*a) := by
  filter_upwards [ha,tendsto_pt.eventually eq] with s h k
  rw [s.read_mul_zero du, smul_smul, k, h]

lemma switch_exists (ha : Models x A f a)
    (hg : ∀ᶠ y in 𝓝 x, g y ≠ 0) (sm : SmoothAt (f/g) x) :
    ∃ b, Models x A g b := by
  obtain ⟨u,d,e⟩ := extend_scalar sm
  refine ⟨_, ha.switch d ?_⟩
  filter_upwards [e, hg] with y eq ne
  rw [eq, Pi.div_apply, mul_div_cancel₀ _ ne]

omit [CManifold X] [T2Space X] in
lemma ext (h : ∀ x, ∃ f a, Models x A f a ∧ Models x B f a) : A = B := by
  funext s
  obtain ⟨_,_,ha,hb⟩ := h s.pt
  rw [ha.read, hb.read]

end Models

omit [CManifold X] [T2Space X] in
lemma Frames.ne (L : Frames X) (hf : L.frame f x) : ∀ᶠ y in 𝓝 x, f y ≠ 0 :=
  (L.persist hf).mono fun _ => L.ne_zero

def Frames.forms (L : Frames X) : Submodule ℂ (Raw X) where
  carrier := {A | ∀ x f, L.frame f x → ∃ a, Models x A f a}
  zero_mem' := fun _ _ _ => ⟨_, Models.zero⟩
  add_mem' := by
    rintro _ _ h k x f hf
    obtain ⟨_,ha⟩ := h x f hf
    obtain ⟨_,hb⟩ := k x f hf
    exact ⟨_, ha.add hb⟩
  smul_mem' := by
    rintro c _ h x f hf
    obtain ⟨_,ha⟩ := h x f hf
    exact ⟨_, ha.smul c⟩

omit [CManifold X] [T2Space X] in
lemma model (A : L.forms) (hf : L.frame f x) : ∃ a, Models x A.1 f a := A.2 x f hf

lemma mem_forms (h : ∀ x, ∃ f, L.frame f x ∧ ∃ a, Models x A f a) : A ∈ L.forms := by
  intro x g hg
  obtain ⟨_,hf,_,ha⟩ := h x
  exact ha.switch_exists (L.ne hg) (L.ratio hf hg).smoothAt

/-! ## Both pieces of the Chern connection -/

omit [T2Space X] in
private lemma transport (L : Frames X) (F : (X → ℂ) → X → ℂ)
    (test : ∀ A, A ∈ L.forms ↔ ∀ x f, L.frame f x → ∃ a, Models x A (F f) a)
    (D : Module.End ℂ (Form X)) (locality : ∀ x (a b : Form X),
      (∀ᶠ y in 𝓝 x, a.EqAt b y) → ∀ᶠ y in 𝓝 x, (D a).EqAt (D b) y)

    (nz : ∀ x f, L.frame f x → ∀ᶠ y in 𝓝 x, F f y ≠ 0)
    (ratio : ∀ x f g, L.frame f x → L.frame g x →
      ∃ u : Form X, u.HasDeg 0 ∧
      (∀ᶠ y in 𝓝 x, F g y * u.value y = F f y) ∧
      ∀ a, (D (u*a)).EqAt (u * D a) x) :
    ∃ d : Module.End ℂ L.forms,
      ∀ A x f a, L.frame f x → Models x A.1 (F f) a → Models x (d A).1 (F f) (D a) := by
  have m (A : L.forms) := (test _).mp A.2
  have ex (A : L.forms) : ∃ B : L.forms,
      ∀ x f a, L.frame f x → Models x A.1 (F f) a → Models x B.1 (F f) (D a) := by
    choose g hg using L.cover
    choose b hb using fun x => m A x _ (hg x)
    let B : Raw X := fun s => F (g s.pt) s.pt • s.read (D (b s.pt))
    have h x f a (hf : L.frame f x) (ha : Models x A.1 (F f) a) :
        Models x B (F f) (D a) := by
      filter_upwards [tendsto_pt.eventually (L.persist hf), tendsto_pt.eventually ha.persist]
        with s fs hs
      obtain ⟨u,du,eq,r⟩ := ratio _ _ _ fs (hg _)
      have e := locality _ _ _ ((hb _).unique (hs.switch du eq) (nz _ _ (hg _)))
      dsimp only [B]
      rw [s.reads_eq.mpr (e.self_of_nhds.trans (r _)), s.read_mul_zero du,
        smul_smul, eq.self_of_nhds]
    refine ⟨⟨B,(test _).mpr ?_⟩, h⟩
    intro x f hf
    obtain ⟨_,ha⟩ := m A x f hf
    exact ⟨_, h _ _ _ hf ha⟩
  choose d hd using ex
  refine ⟨{ toFun := d, map_add' := ?_, map_smul' := ?_ }, hd⟩
  · intro A B
    refine Subtype.ext (Models.ext fun x => ?_)
    obtain ⟨_,hf⟩ := L.cover x
    obtain ⟨_,ha⟩ := m A x _ hf
    obtain ⟨_,hb⟩ := m B x _ hf
    exact ⟨_, _, hd (A+B) _ _ _ hf (ha.add hb), by
      rw [map_add]; exact (hd A _ _ _ hf ha).add (hd B _ _ _ hf hb)⟩
  · intro c A
    refine Subtype.ext (Models.ext fun x => ?_)
    obtain ⟨_,hf⟩ := L.cover x
    obtain ⟨_,ha⟩ := m A x _ hf
    exact ⟨_, _, hd _ _ _ _ hf (ha.smul c), by
      rw [map_smul]; exact (hd A _ _ _ hf ha).smul c⟩

omit [Plots X] [CManifold X] [T2Space X] in
lemma around_open {p : X → Prop} (h : ∀ᶠ y in 𝓝 x, p y) :
    ∃ U : Opens X, (∀ ⦃y⦄, y ∈ U → p y) ∧ x ∈ U := by
  obtain ⟨_,h,o,hx⟩ := mem_nhds_iff.mp h
  exact ⟨⟨_,o⟩,h,hx⟩

lemma extend_hol {f : X → ℂ} (hf : HolAt f x) :
    ∃ u : Form X, u.HasDeg 0 ∧ u.value =ᶠ[𝓝 x] f ∧
      ∀ᶠ y in 𝓝 x, (dbar u).ZeroAt y := by
  obtain ⟨u,d,e⟩ := extend_scalar hf.smoothAt
  refine ⟨u,d,e,?_⟩
  have h := (hf.congr e.symm).eventually
  obtain ⟨U,hU,hx⟩ := around_open h
  filter_upwards [U.isOpen.eventually_mem hx] with y hy
  refine (restr_eq_restr le_top le_top).mp ?_ y hy
  rw [map_zero, ← dbar_restr, ← d.ofFun_value, restr_ofFun]
  exact dbar_ofFun (fun _ hy => hU hy)

omit [T2Space X] in
lemma dbar_mul_at {u : Form X} (d : u.HasDeg 0) (h : (dbar u).ZeroAt x) (a : Form X) :
    (dbar (u*a)).EqAt (u*dbar a) x := by
  rw [dbar_mul, d.sign_eq, zpow_zero, one_smul]
  simpa only [zero_mul, zero_add] using
    ((show (dbar u).EqAt 0 x from h).mul (EqAt.refl a _)).add (EqAt.refl (u*dbar a) _)

lemma exists_db (L : Frames X) :
    ∃ d : Module.End ℂ L.forms,
      ∀ A x f a, L.frame f x → Models x A.1 f a → Models x (d A).1 f (dbar a) := by
  refine transport L id (fun _ => Iff.rfl) dbar
    (fun _ _ _ h => h.eventually_nhds.mono fun _ g => eqAt_dbar g trivial trivial)
    (fun _ _ => L.ne) ?_
  intro x f g hf hg
  obtain ⟨u,d,e,h⟩ := extend_hol (L.ratio hf hg)
  refine ⟨u, d, ?_, dbar_mul_at d h.self_of_nhds⟩
  filter_upwards [e, L.ne hg] with y eq ne
  simpa [eq] using mul_div_cancel₀ (f y) ne

def db (L : Frames X) := (exists_db L).choose

lemma Models.db {A : L.forms} (ha : Models x A.1 f a) (hf : L.frame f x) :
    Models x (db L A).1 f (dbar a) :=
  (exists_db L).choose_spec _ _ _ _ hf ha

lemma db_sq (A : L.forms) : db L (db L A) = 0 := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨_,hf⟩ := L.cover x
  obtain ⟨_,ha⟩ := model A hf
  exact ⟨_, _, (ha.db hf).db hf, by rw [dbar_dbar]; exact Models.zero⟩

/-- The positivity setting. -/
structure Setting (L : Frames X) where
  ω : KForm X
  φ : X → ℝ
  metric : L.Represents φ ω.form

namespace Setting

variable (t : Setting L)

def weight (x : X) : ℂ := Complex.exp (- (t.φ x : ℂ))

def anti (f : X → ℂ) (x : X) := (t.weight x * conj (f x))⁻¹

omit [T2Space X] in
lemma anti_ne (hf : L.frame f x) : t.anti f x ≠ 0 :=
  inv_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).mpr (L.ne_zero hf)))

lemma potential (hf : L.frame f x) :
    ∃ u : Form X, u.HasDeg 0 ∧
      (∀ᶠ y in 𝓝 x, t.anti f y * (expForm (-u)).value y = f y) ∧
      (∀ᶠ y in 𝓝 x, (ddbar u).EqAt t.ω.form y) := by
  obtain ⟨U,v,hx,d,e,c⟩ := t.metric _ _ hf
  obtain ⟨u,du,eq⟩ := extend_scalar (v.smoothOn_value hx)
  refine ⟨u,du,?_,?_⟩
  · filter_upwards [eq, U.isOpen.eventually_mem hx, L.ne hf] with y ev hy ne
    rw [value_expForm _ (show y ∈ (⊤ : Opens X) from trivial), value_neg, ev, e y hy,
      Complex.ofReal_sub, neg_sub, sub_eq_add_neg, Complex.exp_add,
      ← Complex.ofReal_exp, Real.exp_log (by positivity), ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    change _ * (_ * t.weight y) = _
    rw [mul_assoc, mul_comm (conj _), mul_comm (f y), anti, weight,
      inv_mul_cancel_left₀ (mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).mpr ne))]
  · obtain ⟨V,hV,hx'⟩ := around_open ((U.isOpen.eventually_mem hx).and eq)
    have l : V ≤ U := fun _ h => (hV h).1
    have r : restr le_top u = restr l v :=
      (du.restr _).ext (d.restr _) fun y hy => by
        rw [value_restr _ _ hy, value_restr _ _ hy, (hV hy).2]
    filter_upwards [V.isOpen.eventually_mem hx'] with y hy
    refine (restr_eq_restr le_top le_top).mp ?_ y hy
    rw [← ddbar_restr, r, ddbar_restr, c, restr_restr]

lemma model_anti (A : L.forms) (hf : L.frame f x) : ∃ a, Models x A.1 (t.anti f) a := by
  obtain ⟨_,h⟩ := model A hf
  obtain ⟨_,_,e,_⟩ := t.potential hf
  exact ⟨_, h.switch (deg_expForm _) e⟩

lemma exists_del :
    ∃ d : Module.End ℂ L.forms,
      ∀ A x f a, L.frame f x → Models x A.1 (t.anti f) a →
        Models x (d A).1 (t.anti f) (del a) := by
  apply transport
  · intro A
    constructor
    · intro h _ _ hf
      exact t.model_anti ⟨_,h⟩ hf
    · intro h x f hf
      obtain ⟨_,ha⟩ := h x f hf
      obtain ⟨u,_,e,_⟩ := t.potential hf
      refine ⟨_, ha.switch (deg_expForm u) ?_⟩
      filter_upwards [e] with y eq
      have hy : y ∈ (⊤ : Opens X) := trivial
      rw [← eq, mul_assoc, value_expForm _ hy, value_expForm _ hy, ← Complex.exp_add,
        value_neg, neg_add_cancel, Complex.exp_zero, mul_one]
  · exact fun _ _ _ h => h.eventually_nhds.mono fun _ g => eqAt_del g trivial trivial
  · exact fun _ _ hf => (L.persist hf).mono fun _ => t.anti_ne
  intro x f g hf hg
  obtain ⟨u,d,e,h⟩ := extend_hol (L.ratio hg hf)
  refine ⟨bar u,d.bar,?_,?_⟩
  · filter_upwards [e, L.ne hg] with y eq ne
    rw [anti, anti, value_bar, eq, Pi.div_apply, map_div₀, mul_inv, mul_inv,
      mul_assoc, div_eq_mul_inv, inv_mul_cancel_left₀ ((map_ne_zero _).mpr ne)]
  · intro a
    have k := (dbar_mul_at d h.self_of_nhds (bar a)).bar
    rwa [← del_bar, map_mul, bar_bar, map_mul bar, ← del_bar, bar_bar] at k

def dn := t.exists_del.choose

end Setting

lemma Models.dn {t : Setting L} {A : L.forms} (ha : Models x A.1 (t.anti f) a)
    (hf : L.frame f x) :
    Models x (t.dn A).1 (t.anti f) (del a) :=
  t.exists_del.choose_spec _ _ _ _ hf ha

lemma Models.dn_connection {t : Setting L} {A : L.forms} (ha : Models x A.1 f a)
    (hf : L.frame f x) {u : Form X} (d : u.HasDeg 0)
    (e : ∀ᶠ y in 𝓝 x, t.anti f y * (expForm (-u)).value y = f y) :
    Models x (t.dn A).1 f (del a - del u * a) := by
  have h := (ha.switch (deg_expForm _) e).dn hf
  have eq : del (expForm (-u) * a) = expForm (-u) * (del a - del u * a) := by
    rw [del_mul, (deg_expForm _).sign_eq, zpow_zero, one_smul, del_expForm d.neg,
      map_neg, mul_assoc, ← mul_add, neg_mul, neg_add_eq_sub]
  rw [eq] at h
  filter_upwards [h,tendsto_pt.eventually e] with s hv ev
  rw [hv, s.read_mul_zero (deg_expForm _), smul_smul, ev]

/-! ## The Lefschetz operators -/

def pointwise
    (op : (s : Spot X) → Module.End ℂ (Ext (Cn s.n)))
    (D : Form X → Form X) (hd : ∀ s a, s.read (D a) = op s (s.read a)) :
    Module.End ℂ L.forms where
  toFun A := by
    refine ⟨fun s => op s (A.1 s), ?_⟩
    intro x f hf
    obtain ⟨a,ha⟩ := model A hf
    refine ⟨D a,?_⟩
    filter_upwards [ha] with s e
    rw [e, map_smul, hd]
  map_add' _ _ := Subtype.ext (funext fun s => map_add (op s) _ _)
  map_smul' _ _ := Subtype.ext (funext fun s => map_smul (op s) _ _)

namespace Setting

variable (t : Setting L)

def raise : Module.End ℂ L.forms :=
  pointwise (fun s => LinearMap.mulLeft ℂ (s.read t.ω.form)) t.ω.L
    (fun s a => by rw [KForm.L_apply, s.read_mul]; rfl)

def Λ : Module.End ℂ L.forms :=
  pointwise (fun s => lower (s.read t.ω.form)) t.ω.Λ
    (fun s => t.ω.eval_Λ s.e s.hy)

def H : Module.End ℂ L.forms :=
  pointwise (fun _ => extWeight) t.ω.H (fun s => t.ω.eval_H s.e s.hy)

end Setting

variable (t : Setting L)

namespace Models

variable {A : L.forms}

omit [CManifold X] [T2Space X] in
lemma pointwise
    {op : (s : Spot X) → Module.End ℂ (Ext (Cn s.n))}
    {D : Form X → Form X} {hd : ∀ s a, s.read (D a) = op s (s.read a)}
    (ha : Models x A.1 f a) :
    Models x (Kodaira.pointwise op D hd A).1 f (D a) := by
  filter_upwards [ha] with s h
  change op s (A.1 s) = _
  rw [h, map_smul, hd]

omit [T2Space X] in
lemma H (ha : Models x A.1 f a) : Models x (t.H A).1 f (t.ω.H a) := ha.pointwise

omit [T2Space X] in
lemma Λ (ha : Models x A.1 f a) : Models x (t.Λ A).1 f (t.ω.Λ a) := ha.pointwise

omit [T2Space X] in
lemma raise (ha : Models x A.1 f a) : Models x (t.raise A).1 f (t.ω.form * a) := by
  rw [← t.ω.L_apply]
  exact ha.pointwise

end Models

namespace Setting

omit [T2Space X] in
lemma raise_Λ (A : L.forms) : t.raise (t.Λ A) - t.Λ (t.raise A) = t.H A :=
  Subtype.ext (funext fun s => (t.ω.positive s.e s.hy).comm (A.1 s))

omit [T2Space X] in
lemma H_Λ (A : L.forms) : t.H (t.Λ A) - t.Λ (t.H A) = (-2 : ℂ) • t.Λ A :=
  Subtype.ext (funext fun s =>
    LinearMap.congr_fun (t.ω.positive s.e s.hy).triple.hf (A.1 s))

open Complex (I)

lemma curvature (A : L.forms) :
    I • (db L (t.dn A) + t.dn (db L A)) = (2 * Real.pi : ℂ) • t.raise A := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨f,hf⟩ := L.cover x
  obtain ⟨a,ha⟩ := model A hf
  obtain ⟨u,d,e,c⟩ := t.potential hf
  have h := (((ha.dn_connection hf d e).db hf).add ((ha.db hf).dn_connection hf d e)).smul I
  refine ⟨_, _, h.congr ?_, (ha.raise t).smul _⟩
  have eq :
      I • (dbar (del a - del u * a) + (del (dbar a) - del u * dbar a)) =
      (2 * Real.pi : ℂ) • (ddbar u * a) := by
    rw [map_sub, dbar_mul, d.del.sign_eq, zero_add, zpow_one, neg_one_smul, neg_mul,
      dbar_del, dbar_del, neg_mul, ddbar, smul_mul_assoc, smul_smul,
      mul_div_cancel₀ _ (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    congr 1
    abel
  rw [eq]
  exact c.mono fun _ g => (g.mul (EqAt.refl ..)).smul _

end Setting
end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
