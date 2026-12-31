module

public import OAI.NumberTheory.Langlands.Digit.API
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.PhysicalModel
public import OAI.NumberTheory.Langlands.EN.GeoBasic
public import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Physical installation and the split-tail observation

For a lattice on a product label, taking associated grades gives states on the
two components (left and right). These states depend only on the state of the
input lattice and are natural under separate relabeling of these two components.
This follows from heating up one component (Digit.Direct).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.NumberTheory.Langlands ArithmeticIntersections.Meters EN Digit Lab _root_.Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play

set_option backward.isDefEq.respectTransparency.types false in
structure Player (p : ℕ) [Fact p.Prime] (G : Geo finiteKit) where
  model : PhysicalModel ⟨p, Fact.out⟩ G
  w : ℝ
  valid : model.Valid w

abbrev St (G : Geo finiteKit) (D : Type) [Finite D] [Nonempty D] :=
  State G (ofFinite D)

/-- Gate of finite labels. -/
def gate {D E : Type} [Finite D] [Finite E] [Nonempty D] [Nonempty E] (e : D ≃ E) :
    Gate (ofFinite D) (ofFinite E) := ⟨e, True.intro⟩

namespace Player

variable {p : ℕ} [Fact p.Prime] {G : Geo finiteKit} (m : Player p G)
variable {D E : Type} [AddCommGroup D] [Finite D] [AddCommGroup E] [Finite E]

/-- State of a lattice. -/
def play (U : DShell p D) : St G D := m.model.read (ALab.ofFinite D) U

variable [PPower p D] [PPower p E] {U V : DShell p D}

lemma std :
    m.play (fun _ => Digit.std p (DA p D)) = 0 :=
  (m.valid.laws (ALab.ofFinite D)).std

lemma shift (h : IsShell U) (t : ℝ) :
    m.play (delta t U) = warm (m.play U) t :=
  (m.valid.laws (ALab.ofFinite D)).delta t h

lemma dSq (hu : IsShell U) (hv : IsShell V) :
    dist (m.play U) (m.play V) ^ 2 = m.w * (physical p D).dSq U V :=
  (m.valid.laws (ALab.ofFinite D)).dSq hu hv

lemma prod {W : DShell p E} (hu : IsShell U) (hw : IsShell W) :
    m.play (direct U W) = m.play U ⊗ₑ m.play W :=
  m.valid.direct (.ofFinite D) (.ofFinite E) hu hw

omit [PPower p E] in
lemma relabel (e : D ≃+ E) (hu : IsShell U) :
    m.play (project e.toAddMonoidHom U) = push (gate e.toEquiv) (m.play U) :=
  m.valid.project (.ofFinite D) (.ofFinite E) e hu

variable [API]

lemma eq_of_rank_zero (hu : IsShell U) (hv : IsShell V)
    (h : (physical p D).rank U V = 0) : m.play U = m.play V := by
  have a := m.dSq hu hv
  rw [((physical p D).dSq_eq_zero_iff hu hv).mpr h, mul_zero] at a
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp a)

lemma congr (hu : IsShell U) (e : Set.EqOn U V (Set.Ioc (-logP p) 0)) :
    m.play U = m.play V := by
  have hv := hu.congr e
  apply m.eq_of_rank_zero hu hv
  exact (congrArg₂ (·+·) (gapOn_of_le hu hv fun _ h => (e h).le)
    (gapOn_of_le hv hu fun _ h => (e h).ge)).trans (add_zero _)

end Player

/-! ## Split-tail -/

variable {G : Geo finiteKit}
variable {A B : Lab finiteKit}

/-- Heat the second label; after large time, the split tensor is reached. -/
def Releases (x : State G (A.prod B)) (a : State G A) (b : State G B) : Prop :=
  ∀ᶠ t : ℝ in atTop,
    dist x (a ⊗ₑ warm b t) ^ 2 = t ^ 2 * rate G B

namespace Releases

variable {x : State G (A.prod B)} {a a' : State G A} {b b' : State G B}

lemma push_prod {A' B' : Lab finiteKit} (h : Releases x a b)
    (e : Gate A A') (f : Gate B B') :
    Releases (push (e.prod f) x) (push e a) (push f b) := by
  filter_upwards [h] with t ht
  rwa [← push_warm, ← EN.push_prod, dist_push, ←rate_gate G f]

lemma mid (h : Releases x a b) : ∀ᶠ t : ℝ in atTop,
    interp x (a ⊗ₑ warm b (2 * t)) (1 / 2) = a ⊗ₑ warm b t := by
  have k : Tendsto (fun t : ℝ => 2 * t) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [h, k.eventually h] with t ht ht'
  have H := dist_interp_sq_le x (a ⊗ₑ warm b (2 * t)) (a ⊗ₑ warm b t)
    (t := 1 / 2) (by norm_num) (by norm_num)
  rw [ht, ht', dist_tens_tens_left, dist_warm_warm, dist_warm_self_sq] at H
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linear_combination H) (sq_nonneg _)))

theorem unique (h : Releases x a b) (h' : Releases x a' b') :
    a = a' ∧ b = b' := by
  obtain ⟨t, ht, ht'⟩ := (h.mid.and h'.mid).exists
  have H := dist_interp_interp_le x (a ⊗ₑ warm b (2 * t)) x (a' ⊗ₑ warm b' (2 * t))
    (t := 1 / 2) (by norm_num) (by norm_num)
  have D (s : ℝ) : dist (a ⊗ₑ warm b s) (a' ⊗ₑ warm b' s) =
      dist (a ⊗ₑ b) (a' ⊗ₑ b') :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (by rw [dist_tens_sq, dist_tens_sq, dist_warm])
  rw [ht, ht', D, D, dist_self] at H
  exact tens_inj.mp (dist_eq_zero.mp (le_antisymm (by linarith) dist_nonneg))

end Releases

namespace Player

variable {p : ℕ} [Fact p.Prime] [API] (m : Player p G)
variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {E : Type} [AddCommGroup E] [Finite E] [PPower p E]

theorem releases {U : DShell p (D × E)} (h : IsShell U) :
    Releases (A := ofFinite D) (B := ofFinite E)
      (m.play U) (m.play (left U)) (m.play (right U)) := by
  obtain ⟨a, b, hb⟩ := h.bounded
  have e : rate G (ofFinite E) = m.w * (physical p E).mass :=
    (m.valid.laws (.ofFinite E)).rate
  filter_upwards [eventually_ge_atTop (b - a)] with t ht
  rw [←m.shift h.right, ←m.prod h.left (h.right.delta t)]
  change dist _ (m.play (heated t U)) ^ 2 = _
  rw [m.dSq h (h.heated t), e, mul_left_comm (t ^ 2)]
  exact congrArg _ (dSq_heated h hb ht)

end Player

/-! ## Shear -/

section
variable {p : ℕ} [Fact p.Prime] {D E : Type} [AddCommGroup D] [AddCommGroup E]

/-- Shear, adding to the second register a function of the first. -/
def shear (f : D →+ E) : D × E ≃+ D × E where
  toFun x := (x.1, x.2 + f x.1)
  invFun x := (x.1, x.2 - f x.1)
  left_inv x := Prod.ext rfl (add_sub_cancel_right ..)
  right_inv x := Prod.ext rfl (sub_add_cancel ..)
  map_add' x y := Prod.ext rfl (by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel)

variable (f : D →+ E) (U : DShell p D) (V : DShell p E)
open AddMonoidHom (inl inr fst snd)

lemma right_shear :
    right (project (shear f).toAddMonoidHom (direct U V)) = project f U ⊔ V := by
  funext t
  change Submodule.map _ ((dprod _ _).map _) = (U t).map _ ⊔ V t
  rw [←Submodule.map_comp, dprod, Submodule.map_sup, ←Submodule.map_comp, ←Submodule.map_comp,
    ←DA.loc_comp, ←DA.loc_comp, ←DA.loc_comp]
  have e : ((snd D E).comp (shear f).toAddMonoidHom).comp (inl D E) = f :=
    AddMonoidHom.ext fun x => zero_add (f x)
  have e' : ((snd D E).comp (shear f).toAddMonoidHom).comp (inr D E) = AddMonoidHom.id E :=
    AddMonoidHom.ext fun y => by change y + f 0 = y; rw [map_zero, add_zero]
  rw [e, e', DA.loc_id, Submodule.map_id]

lemma left_shear :
    left (project (shear f).toAddMonoidHom (direct U V)) = U ⊓ restrict f V := by
  let s := (shear f).toAddMonoidHom
  funext t
  ext x
  change DA.loc p (inl D E) x ∈ (dprod (U t) (V t)).map (DA.loc p s) ↔
    x ∈ U t ∧ DA.loc p f x ∈ V t
  have e₁ : s.comp (inl D E) = inl D E + (inr D E).comp f :=
    AddMonoidHom.ext fun y => Prod.ext (add_zero _).symm rfl
  have e₂ : s.comp (inr D E) = inr D E :=
    AddMonoidHom.ext fun y => Prod.ext rfl (by change y + f 0 = y; rw [map_zero, add_zero])
  have i : Function.Injective s := (shear f).injective
  have e : DA.loc p s (DA.loc p (inl D E) x - DA.loc p (inr D E) (DA.loc p f x)) =
      DA.loc p (inl D E) x := by
    rw [map_sub, ←LinearMap.comp_apply, ←DA.loc_comp,
      ←LinearMap.comp_apply (DA.loc p s), ←DA.loc_comp, e₁, e₂, DA.loc_add,
      LinearMap.add_apply, DA.loc_comp, LinearMap.comp_apply, add_sub_cancel_right]
  rw [←e, ←Submodule.mem_comap, Submodule.comap_map_eq_of_injective (DA.loc_injective p i), mem_dprod]
  simp only [map_sub, DA.loc_fst_inl, DA.loc_fst_inr, DA.loc_snd_inl, DA.loc_snd_inr, sub_zero,
    zero_sub, neg_mem_iff]

end

namespace Player

variable {p : ℕ} [Fact p.Prime] [API] (m : Player p G)
variable {D : Type} [AddCommGroup D] [Finite D] [PPower p D]
variable {E : Type} [AddCommGroup E] [Finite E] [PPower p E]

variable (f : D →+ E) {U : DShell p D} {V : DShell p E}

lemma shear_shell (hu : IsShell U) (hv : IsShell V) :
    IsShell (project (shear f).toAddMonoidHom (direct U V)) :=
  (hu.direct hv).project (shear f).surjective

lemma inf_shell (hu : IsShell U) (hv : IsShell V) :
    IsShell (U ⊓ restrict f V) :=
  left_shear f U V ▸ (shear_shell f hu hv).left

lemma sup_shell (hu : IsShell U) (hv : IsShell V) :
    IsShell (project f U ⊔ V) :=
  right_shear f U V ▸ (shear_shell f hu hv).right

/-- Gate on the product label (definitional relabel). -/
def shearGate : Gate ((ofFinite D).prod (ofFinite E)) ((ofFinite D).prod (ofFinite E)) :=
  gate (shear f).toEquiv

theorem shear_releases (hu : IsShell U) (hv : IsShell V) :
    Releases (A := ofFinite D) (B := ofFinite E)
      (push (shearGate f) (m.play U ⊗ₑ m.play V))
      (m.play (U ⊓ restrict f V))
      (m.play (project f U ⊔ V)) := by
  have e := m.releases (shear_shell f hu hv)
  rw [left_shear, right_shear] at e
  erw [m.relabel (shear f) (hu.direct hv), m.prod hu hv] at e
  exact e

variable {D' : Type} [AddCommGroup D'] [Finite D'] [PPower p D']
variable {E' : Type} [AddCommGroup E'] [Finite E'] [PPower p E']

theorem shear_natural (hu : IsShell U) (hv : IsShell V)
    (g : D' →+ E') {U' : DShell p D'} {V' : DShell p E'}
    (hu' : IsShell U') (hv' : IsShell V')
    (e : Gate (ofFinite D) (ofFinite D'))
    (e' : Gate (ofFinite E) (ofFinite E'))
    (hc : ∀ (x : D) (y : E), e' (y + f x) = ((e' y : E') + g (e x)))
    (h : push e (m.play U) = m.play U')
    (k : push e' (m.play V) = m.play V') :
    push e (m.play (U ⊓ restrict f V)) = m.play (U' ⊓ restrict g V') ∧
    push e' (m.play (project f U ⊔ V)) = m.play (project g U' ⊔ V') := by
  have c : (shearGate f).trans (e.prod e') = (e.prod e').trans (shearGate g) :=
    Gate.ext fun x => Prod.ext rfl (hc x.1 x.2)
  have z := (m.shear_releases f hu hv).push_prod e e'
  rw [←push_trans, c, push_trans, push_prod, h, k] at z
  exact z.unique (m.shear_releases g hu' hv')

end Player

/-! ## A set-theoretic splitting of a separated extension -/

open AddMonoidHom (inl snd)

variable {p : ℕ} [Fact p.Prime]
variable {D K Q : Type} [AddCommGroup D] [AddCommGroup K] [AddCommGroup Q]

/-- Scalar temperature. -/
def scalar (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] (t : ℝ) :
    DShell p D :=
  delta t (fun _ => Digit.std p (DA p D))

/-- Separated extension across a scalar buffer. -/
def splice (i : K →+ D) (s : D →+ Q)
    (t : ℝ) (X : DShell p K) (Y : DShell p Q) : DShell p D :=
  project i X ⊔ (scalar p D t ⊓ restrict s Y)

lemma scalar_prod (t : ℝ) :
    scalar p (K × Q) t = direct (scalar p K t) (scalar p Q t) := by
  unfold scalar
  rw [direct_delta, direct_std]

lemma splice_prod (t : ℝ) (X : DShell p K) (Y : DShell p Q) {u : ℝ}
    (h : scalar p K t u ≤ X u) (k : Y u ≤ scalar p Q t u) :
    splice (inl K Q) (snd K Q) t X Y u = direct X Y u := by
  rw [splice, scalar_prod]
  change (X u).map _ ⊔ ((dprod _ _) ⊓ (Y u).comap _) = dprod _ _
  apply le_antisymm
  · refine sup_le le_sup_left ?_
    rintro x ⟨hx, hx'⟩
    exact mem_dprod.mpr ⟨h (mem_dprod.mp hx).1, hx'⟩
  · refine sup_le le_sup_left (le_sup_of_le_right ?_)
    refine le_inf (le_sup_of_le_right (Submodule.map_mono k)) ?_
    rintro _ ⟨x, hx, rfl⟩
    rwa [Submodule.mem_comap, DA.loc_snd_inr]

/-- Splitting, not necessarily additive. -/
structure Section (i : K →+ D) (s : D →+ Q) where
  e : D ≃ (K × Q)
  commute (x) : (e x).2 = s x
  translate (x y) : e (y + i x) = e y + (x, 0)

namespace Section

open Function

lemma exists_section {i : K →+ D} {s : D →+ Q} (hi : Injective i) (he : Exact i s)
    (hs : Surjective s) : Nonempty (Section i s) := by
  choose f hf using hs
  let g (x : K × Q) := f x.2 + i x.1
  have sg x : s (g x) = x.2 := by
    unfold g
    rw [map_add, hf, (he _).mpr ⟨_, rfl⟩, add_zero]
  have bi : Bijective g := by
    constructor
    · rintro ⟨x, y⟩ ⟨z, w⟩ h
      have e : y = w := by simpa only [sg] using congrArg s h
      subst w
      exact Prod.ext (hi (add_left_cancel h)) rfl
    · intro x
      have u : s (x - f (s x)) = 0 := by rw [map_sub, hf, sub_self]
      obtain ⟨y, hy⟩ := (he _).mp u
      exact ⟨(y, s x), by change f _ + i y = _; rw [hy, add_sub_cancel]⟩
  let a := Equiv.ofBijective g bi
  refine ⟨⟨a.symm, fun x => (sg _).symm.trans (congrArg s (a.apply_symm_apply x)), ?_⟩⟩
  intro x y
  apply a.injective
  obtain ⟨z, rfl⟩ := a.surjective y
  rw [a.apply_symm_apply, a.symm_apply_apply]
  change f z.2 + i z.1 + _ = f (z.2 + 0) + i (z.1 + x)
  rw [add_zero, map_add, add_assoc]

/-- Change coordinates in the extension. -/
def change {i : K →+ D} {s : D →+ Q} (e : Section i s)
    (a : D ≃+ D) (l : K ≃+ K) (r : Q ≃+ Q)
    (hl : ∀ x, a (i x) = i (l x)) (hr : ∀ x, s (a x) = r (s x)) :
    Section i s where
  e := a.toEquiv.trans (e.e.trans (l.symm.toEquiv.prodCongr r.symm.toEquiv))
  commute x := by
    change r.symm (e.e (a x)).2 = _
    rw [e.commute, hr, r.symm_apply_apply]
  translate x y := by
    change (_, _) = (_, _) + (_, _)
    simp [map_add, hl, e.translate]

end Section

variable [Finite D] [Finite K] [Finite Q] [PPower p D] [PPower p K] [PPower p Q]

def Section.split {i : K →+ D} {s : D →+ Q} (e : Section i s) :
    Gate (ofFinite D) ((ofFinite K).prod (ofFinite Q)) := gate e.e

variable [API]

lemma base_shell :
    IsShell (fun _ => Digit.std p (DA p D)) :=
  (physical p D).valid_std

lemma scalar_shell (t : ℝ) : IsShell (scalar p D t) :=
  base_shell.delta t

namespace Player

variable (m : Player p G)

lemma play_scalar (t : ℝ) :
    m.play (scalar p D t) = anchor G (ofFinite D) t := by
  rw [scalar, m.shift base_shell, m.std]
  rfl

/-- State of a separated extension, in any section coordinates. No additivity
of the splitting is required. -/
theorem split {i : K →+ D} {s : D →+ Q} (e : Section i s) (t : ℝ)
    {X : DShell p K} {Y : DShell p Q}
    (hx : IsShell X) (hy : IsShell Y)
    (h : ∀ u ∈ Set.Ioc (-logP p) 0, scalar p K t u ≤ X u ∧ Y u ≤ scalar p Q t u)
    {U : DShell p D} (hu : Set.EqOn U (splice i s t X Y) (Set.Ioc (-logP p) 0)) :
    push e.split (m.play U) = m.play X ⊗ₑ m.play Y := by
  let b := gate e.e
  have a := (m.shear_natural s (scalar_shell t) hy (snd K Q) (scalar_shell t) hy
    b (.refl _) (fun x y => congrArg (fun z : Q => y + z) (e.commute x).symm)
    (by rw [play_scalar, play_scalar, push_anchor]) (push_refl _)).1
  have c := (m.shear_natural i hx (inf_shell _ (scalar_shell t) hy)
    (inl K Q) hx (inf_shell _ (scalar_shell t) hy)
    (.refl _) b e.translate (push_refl _) a).2
  rw [←m.congr (sup_shell i hx (inf_shell _ (scalar_shell t) hy)) hu.symm]
  refine c.trans ((m.congr (hx.direct hy) ?_).symm.trans (m.prod hx hy))
  intro u hu
  exact (splice_prod t X Y (h u hu).1 (h u hu).2).symm

end Player

omit [API] in
theorem Section.push_change {i : K →+ D} {s : D →+ Q} (e : Section i s)
    (a : D ≃+ D) (l : K ≃+ K) (r : Q ≃+ Q)
    (hl : ∀ x, a (i x) = i (l x)) (hr : ∀ x, s (a x) = r (s x))
    {x : St G D} {y : St G K} {z : St G Q}
    (h : push (e.change a l r hl hr).split x = y ⊗ₑ z) :
    push e.split (push (gate a.toEquiv) x) =
      push (gate l.toEquiv) y ⊗ₑ push (gate r.toEquiv) z := by
  have c : (e.change a l r hl hr).split.trans
      ((gate l.toEquiv).prod (gate r.toEquiv)) =
      (gate a.toEquiv).trans e.split :=
    Gate.ext fun w => Prod.ext (l.apply_symm_apply _) (r.apply_symm_apply _)
  rw [←push_trans, ←c, push_trans, h, push_prod]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Play
