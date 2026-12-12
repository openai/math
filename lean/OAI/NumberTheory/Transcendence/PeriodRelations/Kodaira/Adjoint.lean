module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Twist
public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalHodge

/-!
# Adjoints and the Kodaira–Nakano identity

Ordinary Kähler identities in a pointwise (Green identity) form,
hence also twisted versions, using mutually metric-dual frames.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X] [T2Space X]

open Complex (I)

variable [CompactSpace X]

section Plain

variable (ω : KForm X) (a : Form X)

omit [T2Space X] in
private lemma plain_H_del :
    ω.H (del a) = del (ω.H a) + del a := by
  have D b : ω.H (d b) = d (ω.H b) + d b :=
    sub_eq_iff_eq_add'.mp (LinearMap.congr_fun ω.weight_d b)
  rw [del_def, map_smul, map_sub, D, ← ω.twist_H, D, map_add,
    ← ω.twist_H, del_def]
  module

omit [T2Space X] in
private lemma plain_H_db :
    ω.H (dbar a) = dbar (ω.H a) + dbar a := by
  have D b : ω.H (d b) = d (ω.H b) + d b :=
    sub_eq_iff_eq_add'.mp (LinearMap.congr_fun ω.weight_d b)
  rw [dbar_def, map_smul, map_add, D, ← ω.twist_H, D, map_add,
    ← ω.twist_H, dbar_def]
  module

def adj (ω : KForm X) (a : Form X) := (-I) • (ω.Λ (del a) - del (ω.Λ a))

def adj' (ω : KForm X) (a : Form X) := I • (ω.Λ (dbar a) - dbar (ω.Λ a))

omit [T2Space X] in
lemma del_S : del (ω.S a) = -ω.S (adj ω a) := by
  have h := ω.triple.weyl_operator_of_weight_one (d := del)
    (LinearMap.ext fun b => sub_eq_iff_eq_add'.mpr (plain_H_del ω b))
    (LinearMap.ext fun b => show ω.L (del b) - del (ω.L b) = 0 by
      rw [ω.L_apply, ω.L_apply, del_mul, (ω.type.hdeg.d_eq_zero.mp ω.closed).1,
        ω.sign_eq, zero_mul, zero_add, sub_self]) a
  have c (b : Form X) : weilForm (del b) = I • del (weilForm b) := by
    rw [weilForm_eq, weilForm_eq]; exact twist_del ..
  apply weilForm.injective
  rw [c, map_neg, ω.weil_S, ω.weil_S, h, adj, map_smul, neg_smul, neg_neg]
  rfl

omit [T2Space X] in
lemma dbar_S : dbar (ω.S a) = -ω.S (adj' ω a) := by
  have h := congrArg bar (del_S ω (bar a))
  rwa [← dbar_bar, ← ω.S_bar, bar_bar, map_neg, ← ω.S_bar, adj, bar_smul,
    map_neg, Complex.conj_I, neg_neg, map_sub, ← ω.Λ_bar, ← dbar_bar, ← dbar_bar,
    ← ω.Λ_bar, bar_bar] at h

omit [T2Space X] in
private lemma rev_del : reverseForm (del a) = del (sign (reverseForm a)) := by
  induction a using degree_induction with
  | add => simp_all only [map_add]
  | hom _ _ h =>
    rw [reverseForm_eq h.del, reverseForm_eq h, map_smul, h.sign_eq, map_smul, map_smul,
      smul_smul, revCoeff_step]

omit [T2Space X] in
private lemma rev_db : reverseForm (dbar a) = dbar (sign (reverseForm a)) := by
  induction a using degree_induction with
  | add => simp_all only [map_add]
  | hom _ _ h =>
    rw [reverseForm_eq h.dbar, reverseForm_eq h, map_smul, h.sign_eq, map_smul, map_smul,
      smul_smul, revCoeff_step]

def wedgeNorm (ω : KForm X) (a b : Form X) := reverseForm (bar a) * ω.S b

def flux (ω : KForm X) (a b : Form X) := sign (reverseForm (bar a)) * ω.S b

omit [T2Space X] in
lemma green (b : Form X) :
    del (flux ω a b) = wedgeNorm ω (dbar a) b - wedgeNorm ω a (adj ω b) := by
  rw [flux, del_mul, del_S, sign_sign, ← rev_del, del_bar, mul_neg, sub_eq_add_neg]; rfl

omit [T2Space X] in
lemma green' (b : Form X) :
    dbar (flux ω a b) = wedgeNorm ω (del a) b - wedgeNorm ω a (adj' ω b) := by
  rw [flux, dbar_mul, dbar_S, sign_sign, ← rev_db, dbar_bar, mul_neg, sub_eq_add_neg]; rfl

lemma int_weil : manifoldIntegral (weilForm a) = manifoldIntegral a := by
  apply manifoldIntegral_congr
  intro n e m b _ y hy
  rw [weilForm_eq, eval_weil _ (e.symm_regAt hy)]
  have h (c : Ext (Cn n)) :
      Ext.eval b c = Ext.eval b (Ext.proj (Module.finrank ℝ (Cn n)) c) := by
    rw [Ext.eval_proj, Module.finrank_eq_card_basis b, Fintype.card_fin, ite_eq_left rfl]
  rw [h (Ext.weil _), h (a.eval _ _), Ext.weil, Ext.proj_twist,
    ← Ext.weil, (Ext.hasDeg_proj ..).type_top.weil_eq, sub_self, zpow_zero, one_smul]

lemma stokes_parts : manifoldIntegral (del a) = 0 ∧ manifoldIntegral (dbar a) = 0 := by
  have u := manifoldIntegral_stokes a
  rw [← del_add_dbar, map_add] at u
  obtain ⟨b,hb⟩ := weilForm.surjective a
  have v := manifoldIntegral_stokes b
  rw [← int_weil, weilForm_eq, Form.weil, twist_d, ← Form.weil, ← weilForm_eq, hb,
    map_add, map_smul, map_smul, neg_smul, ← sub_eq_add_neg, ← smul_sub] at v
  have w := sub_eq_zero.mp ((smul_eq_zero.mp v).resolve_left Complex.I_ne_zero)
  constructor
  · linear_combination u/2 + w/2
  · linear_combination u/2 - w/2

end Plain

/-! ## Integrated pairing -/

omit [T2Space X] [CompactSpace X] in
lemma Spot.ext {a b : Form X} (h : ∀ s : Spot X, s.read a = s.read b) : a = b :=
  form_ext (fun e y hy => h ⟨_,e,y,hy⟩)

omit [T2Space X] [CompactSpace X] in
lemma realizable {A : Raw X}
    (h : ∀ x, ∃ a : Form X, ∀ᶠ s in around x, A s = s.read a) :
    ∃ a : Form X, ∀ s, s.read a = A s := by
  choose a ha using h
  choose U hu hx using fun x => around_open (around_iff.mp (ha x))
  have r i x (hi : x ∈ U i) : (a i).EqAt (restr le_top (a i) : Form X (U i)) x :=
    (restr_eq_iff _).mp rfl x hi
  obtain ⟨b,hb⟩ := gluing (U := ⊤) (fun i => (restr le_top (a i) : Form X (U i)))
    (fun x _ => ⟨x, hx x⟩) (fun i j x _ hi hj => by
      obtain ⟨s,rfl⟩ := Spot.exists_pt x
      exact ((r _ _ hi).symm.trans (s.reads_eq.mp
        ((hu _ hi _ rfl).symm.trans (hu _ hj _ rfl)))).trans (r _ _ hj))
  refine ⟨b, fun s => ?_⟩
  exact (s.reads_eq.mpr ((hb _ _ trivial (hx _)).trans (r _ _ (hx _)).symm)).trans
    (hu _ (hx _) _ rfl).symm

variable {L : Frames X} (t : Setting L)

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma Spot.read_sign (s : Spot X) (a : Form X) :
    s.read (sign a) = Ext.sign (s.read a) := eval_sign ..

def parity (L : Frames X) : Module.End ℂ L.forms :=
  pointwise (fun _ => Ext.sign.toLinearMap) sign Spot.read_sign

variable {f g : X → ℂ} {x : X} {A B : L.forms} {a b : Form X}

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma Models.parity (ha : Models x A.1 f a) :
    Models x (parity L A).1 f (sign a) := ha.pointwise

namespace Setting

def rawPair (A B : L.forms) : Raw X := fun s =>
  t.weight s.pt • (rev (Ext.bar (A.1 s)) * hstar (s.read t.ω.form) (B.1 s))

def Dual (t : Setting L) (x : X) (f g : X → ℂ) :=
  ∀ᶠ y in 𝓝 x, t.weight y * conj (f y) * g y = 1

omit [T2Space X] [CompactSpace X] in
lemma dual (hf : L.frame f x) : t.Dual x f (t.anti f) := by
  filter_upwards [L.ne hf] with y ne
  exact mul_inv_cancel₀ (mul_ne_zero (Complex.exp_ne_zero _) ((map_ne_zero _).mpr ne))

omit [T2Space X] [CompactSpace X] in
lemma Dual.symm {t : Setting L} (h : t.Dual x f g) : t.Dual x g f := by
  filter_upwards [h] with y e
  have v := congrArg (starRingEnd ℂ) e
  rw [map_mul, map_mul, weight, ← Complex.exp_conj, map_neg, Complex.conj_ofReal,
    starRingEnd_self_apply, map_one] at v
  rwa [mul_right_comm]

variable {t}

omit [T2Space X] in
lemma Dual.raw (h : t.Dual x f g) (ha : Models x A.1 f a) (hb : Models x B.1 g b) :
    ∀ᶠ s in around x, t.rawPair A B s = s.read (wedgeNorm t.ω a b) := by
  filter_upwards [ha, hb, tendsto_pt.eventually h] with s ea eb e
  rw [rawPair, ea, eb, Ext.bar_smul, map_smul, map_smul, smul_mul_assoc, mul_smul_comm,
    ← smul_assoc, smul_eq_mul, smul_smul, e, one_smul]
  change _ = (wedgeNorm t.ω a b).eval _ _
  rw [wedgeNorm, eval_mul, eval_reverseForm s.e s.hy, eval_bar, t.ω.eval_S s.e s.hy]
  rfl

variable (t)

lemma pair_ex (A B : L.forms) : ∃ a : Form X, ∀ s, s.read a = t.rawPair A B s := by
  refine realizable (fun x => ?_)
  obtain ⟨_,hf⟩ := L.cover x
  obtain ⟨_,ha⟩ := model A hf
  obtain ⟨_,hb⟩ := t.model_anti B hf
  exact ⟨_, (t.dual hf).raw ha hb⟩

def pair (A B : L.forms) : Form X := (t.pair_ex A B).choose

lemma read_pair (s : Spot X) (A B : L.forms) :
    s.read (t.pair A B) = t.weight s.pt •
      (rev (Ext.bar (A.1 s)) * hstar (s.read t.ω.form) (B.1 s)) :=
  (t.pair_ex A B).choose_spec _

variable {t}

lemma Dual.pair (h : t.Dual x f g) (ha : Models x A.1 f a) (hb : Models x B.1 g b) :
    ∀ᶠ y in 𝓝 x, (t.pair A B).EqAt (wedgeNorm t.ω a b) y := by
  rw [← around_read]
  filter_upwards [h.raw ha hb] with s e
  exact (t.read_pair ..).trans e

lemma Dual.flux (h : t.Dual x f g) (ha : Models x A.1 f a) (hb : Models x B.1 g b) :
    ∀ᶠ y in 𝓝 x, (t.pair (parity L A) B).EqAt (flux t.ω a b) y := by
  have revsign (v : Form X) : sign (reverseForm v) = reverseForm (sign v) := by
    induction v using degree_induction with
    | add => simp_all only [map_add]
    | hom _ _ h =>
      rw [h.sign_eq, map_smul, reverseForm_eq h, map_smul, h.sign_eq, smul_comm]
  rw [Kodaira.flux, revsign, ← bar_sign]
  exact h.pair ha.parity hb

variable (t)

def ip (A B : L.forms) := manifoldIntegral (t.pair A B)

lemma ip_add (A B C : L.forms) :
    t.ip (A+B) C = t.ip A C + t.ip B C := by
  rw [ip, ip, ip, ← map_add]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_add, read_pair, read_pair, read_pair, Submodule.coe_add, Pi.add_apply, map_add,
      map_add, add_mul, smul_add])

lemma ip_add' (A B C : L.forms) :
    t.ip C (A+B) = t.ip C A + t.ip C B := by
  rw [ip, ip, ip, ← map_add]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_add, read_pair, read_pair, read_pair, Submodule.coe_add, Pi.add_apply, map_add,
      mul_add, smul_add])

lemma ip_smul (A B : L.forms) (c : ℂ) : t.ip (c • A) B = conj c • t.ip A B := by
  rw [ip, ip, ← map_smul]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_smul, read_pair, read_pair, Submodule.coe_smul_of_tower, Pi.smul_apply,
      Ext.bar_smul, map_smul, smul_mul_assoc, smul_comm])

lemma ip_smul' (A B : L.forms) (c : ℂ) : t.ip A (c • B) = c • t.ip A B := by
  rw [ip, ip, ← map_smul]
  exact congrArg _ (Spot.ext fun s => by
    rw [map_smul, read_pair, read_pair, Submodule.coe_smul_of_tower, Pi.smul_apply,
      map_smul, mul_smul_comm, smul_comm])

open scoped ComplexOrder

omit [T2Space X] [CompactSpace X] in
lemma weight_pos : 0 < t.weight x := by
  rw [weight, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  exact ⟨Real.exp_pos _, rfl⟩

omit [CManifold X] [T2Space X] [CompactSpace X] in
lemma zero_transfer {s r : Spot X} (e : s.pt = r.pt) (h : A.1 s = 0) : A.1 r = 0 := by
  obtain ⟨f,hf⟩ := L.cover s.pt
  obtain ⟨a,ha⟩ := model A hf
  have hs : s.read a = s.read (0 : Form X) := by
    rw [map_zero]
    exact (smul_eq_zero.mp (ha.read.symm.trans h)).resolve_left (L.ne_zero hf)
  rw [s.reads_eq, e, ← r.reads_eq] at hs
  rw [e] at ha
  rw [ha.read, hs, map_zero, smul_zero]

lemma ip_pos (hne : A ≠ 0) : 0 < t.ip A A := by
  obtain ⟨s,hs⟩ : ∃ s, A.1 s ≠ 0 := by
    by_contra! h
    exact hne (Subtype.ext (funext h))
  have pos (r : Spot X) {m : ℕ} (b : Module.Basis (Fin m) ℝ (Cn r.n))
      (hb : Paired b) (hr : A.1 r ≠ 0) :
      0 < Ext.eval b (r.read (t.pair A A)) := by
    rw [read_pair, map_smul, ← density_def]
    exact mul_pos t.weight_pos (t.ω.density_pos r.e r.hy _ hb hr)
  refine manifoldIntegral_pos _ ?_ s.pt ?_
  · intro n e m b hb y hy
    let r : Spot X := ⟨n,e,y,hy⟩
    change 0 ≤ Ext.eval b (r.read (t.pair A A))
    by_cases h : A.1 r = 0
    · rw [read_pair, h, map_zero, map_zero, zero_mul, smul_zero, map_zero]
    exact (pos r b hb h).le
  · intro n e m b hb hx
    exact pos ⟨n,e,_,e.map_source hx⟩ b hb (fun h => hs (zero_transfer (by exact e.left_inv hx) h))

lemma ip_nonneg (A : L.forms) : 0 ≤ t.ip A A := by
  by_cases h : A = 0
  · rw [h, ← zero_smul ℂ (0 : L.forms), ip_smul, map_zero, zero_smul]
  exact (t.ip_pos h).le

lemma ip_conj (A B : L.forms) : conj (t.ip A B) = t.ip B A := by
  have aim x y : (t.ip x y).im + (t.ip y x).im = 0 := by
    have self z : (t.ip z z).im = 0 := (t.ip_nonneg z).2.symm
    have h := self (x+y)
    rwa [ip_add, ip_add', ip_add', Complex.add_im, Complex.add_im, Complex.add_im,
      self, self, zero_add, add_zero] at h
  apply Complex.ext
  · simpa [ip_smul, ip_smul', add_neg_eq_zero] using aim A (I • B)
  · exact neg_eq_of_add_eq_zero_right (aim A B)

@[implicit_reducible] def core : InnerProductSpace.Core ℂ L.forms where
  inner := t.ip
  conj_inner_symm A B := t.ip_conj B A
  re_inner_nonneg A := (t.ip_nonneg A).1
  definite _ h := by_contra (fun ne => (t.ip_pos ne).ne' h)
  add_left := t.ip_add
  smul_left := t.ip_smul

abbrev normed : NormedAddCommGroup L.forms := t.core.toNormedAddCommGroup

abbrev ips : letI := t.normed; InnerProductSpace ℂ L.forms :=
  InnerProductSpace.ofCore t.core.toCore

/-! ## Adjoint identities in the twist -/

open Module

def bs : End ℂ L.forms := (-I) • (t.Λ * t.dn - t.dn * t.Λ)

def ns : End ℂ L.forms := I • (t.Λ * db L - db L * t.Λ)

end Setting

omit [CompactSpace X] in
lemma Models.bs (ha : Models x A.1 (t.anti f) a) (hf : L.frame f x) :
    Models x (t.bs A).1 (t.anti f) (adj t.ω a) :=
  (((ha.dn hf).Λ t).sub ((ha.Λ t).dn hf)).smul _

omit [CompactSpace X] in
lemma Models.ns (ha : Models x A.1 f a) (hf : L.frame f x) :
    Models x (t.ns A).1 f (adj' t.ω a) :=
  (((ha.db hf).Λ t).sub ((ha.Λ t).db hf)).smul _

namespace Setting

open Module

lemma ip_db (A B : L.forms) : t.ip (db L A) B = t.ip A (t.bs B) := by
  rw [ip, ip, ← sub_eq_zero, ← map_sub]
  refine Eq.trans ?_ (stokes_parts (t.pair (parity L A) B)).1
  refine congrArg _ (ext_of_eqAt (fun x _ => ?_))
  obtain ⟨_,hf⟩ := L.cover x
  obtain ⟨_,ha⟩ := model A hf
  obtain ⟨_,hb⟩ := t.model_anti B hf
  have d := t.dual hf
  have k := eqAt_del (d.flux ha hb) trivial trivial
  rw [green] at k
  exact ((d.pair (ha.db hf) hb).self_of_nhds.sub
    (d.pair ha (hb.bs t hf)).self_of_nhds).trans k.symm

lemma ip_dn (A B : L.forms) : t.ip (t.dn A) B = t.ip A (t.ns B) := by
  rw [ip, ip, ← sub_eq_zero, ← map_sub]
  refine Eq.trans ?_ (stokes_parts (t.pair (parity L A) B)).2
  refine congrArg _ (ext_of_eqAt (fun x _ => ?_))
  obtain ⟨_,hf⟩ := L.cover x
  obtain ⟨_,ha⟩ := t.model_anti A hf
  obtain ⟨_,hb⟩ := model B hf
  have d := (t.dual hf).symm
  have k := eqAt_dbar (d.flux ha hb) trivial trivial
  rw [green'] at k
  exact ((d.pair (ha.dn hf) hb).self_of_nhds.sub
    (d.pair ha (hb.ns t hf)).self_of_nhds).trans k.symm

lemma ip_bs (A B : L.forms) : t.ip (t.bs A) B = t.ip A (db L B) := by
  rw [← ip_conj, ← ip_db, ip_conj]

lemma ip_ns (A B : L.forms) : t.ip (t.ns A) B = t.ip A (t.dn B) := by
  rw [← ip_conj, ← ip_dn, ip_conj]

def dirac : End ℂ L.forms := db L + t.bs

lemma ip_dirac (A B : L.forms) : t.ip (t.dirac A) B = t.ip A (t.dirac B) := by
  simp only [dirac, LinearMap.add_apply, ip_add, ip_add', ip_db, ip_bs]
  exact add_comm _ _

lemma weight_db (A : L.forms) : t.H (db L A) = db L (t.H A) + db L A := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨_,hf⟩ := L.cover x
  obtain ⟨_,ha⟩ := model A hf
  exact ⟨_, _, (ha.db hf).H t, by rw [plain_H_db]; exact ((ha.H t).db hf).add (ha.db hf)⟩

lemma weight_dn (A : L.forms) : t.H (t.dn A) = t.dn (t.H A) + t.dn A := by
  refine Subtype.ext (Models.ext fun x => ?_)
  obtain ⟨_,hf⟩ := L.cover x
  obtain ⟨_,ha⟩ := t.model_anti A hf
  exact ⟨_, _, (ha.dn hf).H t, by rw [plain_H_del]; exact ((ha.H t).dn hf).add (ha.dn hf)⟩

lemma weight_bs (A : L.forms) : t.H (t.bs A) = t.bs (t.H A) - t.bs A := by
  have e v := sub_eq_iff_eq_add.mp (t.H_Λ v)
  simp only [bs, LinearMap.smul_apply, LinearMap.sub_apply, End.mul_apply, map_smul, map_sub,
    weight_dn, e, map_add]
  module

lemma ip_zero (A : L.forms) : t.ip A 0 = 0 := by
  rw [← zero_smul ℂ (0 : L.forms), ip_smul', zero_smul]

lemma zero_ip (A : L.forms) : t.ip 0 A = 0 := by rw [← ip_conj, ip_zero, map_zero]

open scoped ComplexOrder

lemma vanish (h : t.ip A A = 0) : A = 0 :=
  by_contra fun ne => (t.ip_pos ne).ne' h

lemma bs_sq (A : L.forms) : t.bs (t.bs A) = 0 := by
  apply t.vanish
  rw [ip_bs, ip_bs, db_sq, ip_zero]

def lap : End ℂ L.forms := t.dirac * t.dirac

lemma lap_eq (A : L.forms) : t.lap A = db L (t.bs A) + t.bs (db L A) := by
  rw [lap, dirac, End.mul_apply, LinearMap.add_apply, LinearMap.add_apply, map_add, map_add,
    db_sq, bs_sq, zero_add, add_zero]

lemma H_lap (A : L.forms) : t.H (t.lap A) = t.lap (t.H A) := by
  simp only [lap_eq, map_add, weight_db, weight_bs, map_sub]
  abel

/-- The Kodaira–Nakano identity. -/
lemma nakano (A : L.forms) :
    t.lap A = t.dn (t.ns A) + t.ns (t.dn A) + (2 * Real.pi : ℂ) • t.H A := by
  rw [lap_eq, ← t.raise_Λ A, smul_sub, ← map_smul t.Λ,
    ← t.curvature A, ← t.curvature (t.Λ A)]
  simp only [bs, ns, LinearMap.smul_apply, LinearMap.sub_apply, End.mul_apply,
    map_smul, map_sub, map_add]
  module

lemma ip_lap (A B : L.forms) : t.ip (t.lap A) B = t.ip A (t.lap B) := by
  rw [lap, End.mul_apply, End.mul_apply, ip_dirac, ip_dirac]

lemma lap_lap_ker (h : t.lap (t.lap A) = 0) : t.lap A = 0 :=
  t.vanish (by rw [ip_lap, h, ip_zero])

lemma harmonic_vanish {q : ℂ} (hq : 0 < q) (hw : t.H A = q • A)
    (h : t.lap A = 0) : A = 0 := by
  by_contra ne
  have pos : 0 < (2 * Real.pi : ℂ) := mul_pos zero_lt_two ⟨Real.pi_pos,rfl⟩
  have e : 0 < t.ip A (t.lap A) := by
    rw [nakano, ip_add', ip_add', hw, ip_smul', ip_smul', ← ip_ns, ← ip_dn _ A]
    exact add_pos_of_nonneg_of_pos (add_nonneg (t.ip_nonneg _) (t.ip_nonneg _))
      (mul_pos pos (mul_pos hq (t.ip_pos ne)))
  rw [h, ip_zero] at e
  exact lt_irrefl _ e

def Split := IsCompl (LinearMap.ker t.dirac) (LinearMap.range t.dirac)

omit [CompactSpace X] in
lemma lap_preimage (sp : t.Split) (A : L.forms) :
    ∃ Y, t.lap (t.lap Y) = t.lap A := by
  have p (B : L.forms) : ∃ C, t.dirac (t.dirac C) = t.dirac B := by
    have h := (show IsCompl _ _ from sp).sup_eq_top
    obtain ⟨_,h,-,⟨C,rfl⟩,rfl⟩ := Submodule.mem_sup.mp (h.symm ▸ Submodule.mem_top (x := B))
    exact ⟨C, by rw [map_add, LinearMap.mem_ker.mp h, zero_add]⟩
  obtain ⟨B,e⟩ := p A
  obtain ⟨Y,f⟩ := p B
  exact ⟨Y, by rw [lap, End.mul_apply, End.mul_apply, f, e]; rfl⟩

lemma lap_db (B : L.forms) : t.lap (db L B) = db L (t.lap B) := by
  rw [lap_eq, db_sq, map_zero, add_zero, lap_eq, map_add, db_sq, zero_add]

lemma solve_of_split (sp : t.Split) {q : ℂ} (hq : 0 < q) (hw : t.H A = q • A)
    (h : db L A = 0) :
    ∃ B : L.forms, db L B = A ∧ t.H B = (q - 1) • B := by
  obtain ⟨X',e⟩ := t.lap_preimage sp A
  obtain ⟨Y,f⟩ := t.lap_preimage sp X'
  have g : t.lap (t.lap (t.lap Y)) = t.lap A := by rw [f,e]
  have w : t.H (t.lap Y) = q • t.lap Y := by
    rw [H_lap, ← map_smul, ← sub_eq_zero, ← map_sub]
    apply t.lap_lap_ker
    apply t.lap_lap_ker
    simp only [map_sub, map_smul, ← H_lap, g]
    rw [H_lap, hw, map_smul, sub_self]
  have d : db L (t.lap Y) = 0 := by
    rw [← lap_db]
    apply t.lap_lap_ker
    apply t.lap_lap_ker
    rw [lap_db, lap_db, lap_db, g, ← lap_db, h, map_zero]
  have sol : t.lap (t.lap Y) = A := by
    rw [← sub_eq_zero]
    apply t.harmonic_vanish hq
    · rw [map_sub, hw, H_lap, w, map_smul, smul_sub]
    · rw [map_sub, g, sub_self]
  refine ⟨t.bs (t.lap Y), ?_, ?_⟩
  · rwa [lap_eq, d, map_zero, add_zero] at sol
  · rw [weight_bs, w, map_smul]; module

end Setting
end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
