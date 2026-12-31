module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LocalLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Triangle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BrLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Edges
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Interface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Horizontal
public import OAI.NumberTheory.Langlands.PlaceAbsoluteValues

/-!
# Bracket law
-/

@[expose] public section

noncomputable section

/-! ## Triangular and slab bracket specialization -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections Triangle
open scoped Ac

section

variable {s : Scale} {B : Base} (r : Realization s B) (F : LField) (X Y Z : Wire s)

lemma map_regroup :
    r.map (F := F) (X.pair (Y.pair Z)) ((X.pair Y).pair Z) (regroup X.space Y.space Z.space) =
      (tAssoc (r.obj X).gen (r.obj Y).gen (r.obj Z).gen).inv := by
  rw [regroup_eq]
  have h := Mat.admission (F := F) |>.assoc X.space Y.space Z.space
  have e := (r.good F).seq (A := X.pair (Y.pair Z)) (B := (X.pair Y).pair Z)
    (C := X.pair (Y.pair Z)) h.transpose h
  rw [(Mat.assoc_orthogonal ..).transpose_seq, (r.good F).assoc, (r.good F).id] at e
  let j := tAssoc (r.obj X).gen (r.obj Y).gen (r.obj Z).gen
  exact j.hom_monic.cancel.mp (e.symm.trans j.inv_hom.symm)

lemma map_switch :
    r.map (F := F) (X.pair (Y.pair Z)) (X.pair (Z.pair Y)) (switch X.space Y.space Z.space) =
      aid (r.obj X).gen ⊗ₐ (tBraid (r.obj Y).gen (r.obj Z).gen).hom := by
  rw [switch_eq,
    tensor_map r F X X (Y.pair Z) (Z.pair Y) (Mat.admission.id _) (Mat.admission.braid ..),
    (r.good F).id, (r.good F).braid]

end

variable [RawAPI] [WinAPI] [Arith.HaveCanSpec]
  {s : Scale} {B : Base} [B.Valid] (r : Realization s B)
  {F : LField} (v : FinPlace F) (l u : ℝ)

local notation "z" => Arith.Place.canSpec (B.place F v.toPlace)
local notation "V" => vView r v l u

lemma sp_pull_ofFn (X Y : Wire s) (h : X.space.grade = Y.space.grade)
    (f : ∀ i, X.space.basis i → Y.space.basis i) (U) :
    (z).sp l u (r.obj X) ((r.map (F := F) X Y (Mat.ofFn f)).pull U) ≤
      ((V).mp X Y (Mat.ofFn f)).pull ((z).sp l u (r.obj Y) U) :=
  Mor.push_le_iff.mp ((push_v_le r v l u z X Y (Mat.admission.ofFn h f)
    ((Mat.map_ofFn ..).trans (Mat.map_ofFn ..).symm) _).trans
      ((z).sp_mono l u (r.obj Y) (Mor.push_le_iff.mpr le_rfl)))

lemma v_br {a b t : ℝ} (q : ℕ) (ht : 0 ≤ t) :
    (z).sp l u (r.obj (pair s a b)) (brackets r a b q t) = (V).brace a b q t :=
  sp_br r v l u q ht

lemma v_pkt {a t : ℝ} {P : Toric.Site} (h : P.Over F) :
    (z).sp l u (r.obj (bin s a)) ((axes r a).pkt P t) = (V).jet a (vxy v P) t :=
  sp_pkt r v l u h

variable [SideAPI]

lemma v_lft (X Y : Wire s) (U : (r.obj X).Cut) :
    (z).sp l u (r.obj (X.pair Y)) (U.tensor ⊤) =
      (V).lft X Y ((z).sp l u (r.obj X) U) :=
  SideAPI.lft z l u (r.obj X) (r.obj Y) U


lemma v_rgt (X Y : Wire s) (U : (r.obj Y).Cut) :
    (z).sp l u (r.obj (X.pair Y)) (.tensor ⊤ U) =
      (V).rgt X Y ((z).sp l u (r.obj Y) U) :=
  SideAPI.rgt z l u (r.obj X) (r.obj Y) U

variable {a b c : ℝ}

lemma sp_vu (U : (r.obj (pair s a b)).Cut) :
    (z).sp l u (r.obj (board s a b c)) (Tri.vu (shelf r c).gen U) ≤
      (V).mask12 c ((z).sp l u (r.obj (pair s a b)) U) := by
  rw [Screen.mask12, ← v_lft, Tri.vu,
    ← map_regroup r F (bin s a) (bin s b) (bin s c)]
  exact sp_pull_ofFn r v l u (board s a b c) (flat s a b c) rfl _ _

lemma sp_vh (U : (r.obj (pair s a c)).Cut) :
    (z).sp l u (r.obj (board s a b c)) (Tri.vh (shelf r b).gen U) ≤
      (V).mask13 b ((z).sp l u (r.obj (pair s a c)) U) := by
  rw [Tri.vh, Screen.mask13, ← map_switch r F (bin s a) (bin s b) (bin s c)]
  refine le_trans ?_ (Mor.pull_mono _ (sp_vu r v l u U))
  exact sp_pull_ofFn r v l u (board s a b c) (board s a c b) (Eq.refl 3) _ _


variable (a b c) {d e t : ℝ}

lemma bridge (q : ℕ) (hd : 0 ≤ d) (he : 0 ≤ e) (ht : d + e ≤ t) (ha : t < a) :
    let sp' := (z).sp l u (r.obj (board s a b c))
    sp' (Tri.vu (shelf r c).gen (brackets r a b 1 d)) ⊓
    sp' (Tri.vh (shelf r b).gen (brackets r a c q e)) ≤
      sp' (.tensor ⊤ (brackets r b c q t)) := by
  refine (inf_le_inf (sp_vu r v l u _) (sp_vh r v l u _)).trans ?_
  rw [v_rgt r v l u (bin s a) (pair s b c), v_br r v l u _ hd,
    v_br r v l u _ he, v_br r v l u _ ((add_nonneg hd he).trans ht)]
  exact (V).mask_bridge hd he ht ha

open ArithmeticIntersections.Toric

lemma slab {P : Site} (h : P.Over F) (he : 0 ≤ e) (ht : 0 ≤ t) (hb : e + t < b) :
    let sp' := (z).sp l u (r.obj (pair s a b))
    sp' (brackets r a b 1 e) ⊓ sp' (.tensor ⊤ ((axes r b).pkt P t)) ≤
      sp' (.tensor ((axes r a).pkt P (e + t)) ⊤) := by
  dsimp only
  rw [v_br r v l u _ he, v_rgt r v l u (bin s a) (bin s b),
    v_lft r v l u (bin s a) (bin s b), v_pkt r v l u h, v_pkt r v l u h]
  exact (V).via_right he ht hb

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric

/-! ## Local Frobenius bracket rule -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open OC ArithmeticIntersections ArithmeticIntersections.Toric

variable {B : Base} [B.Valid]

lemma gapAt_zero {R : Arith} (v : R.Place) (l u : ℝ) (A : R.Bundle) (X Y : A.Cut) :
    gapAt v l u A X Y = 0 ↔ v.canSpec.sp l u A X ≤ v.canSpec.sp l u A Y :=
  gap_eq_zero

lemma sp_prime_le [GroupGapAPI] (q : Nat.Primes) (F : LField) (l u : ℝ)
    (A : B.R.Bundle) (X Y : A.Cut)
    (h : ∀ v : FinPlace F, v.p = q →
      (B.place F v.toPlace).canSpec.sp l u A X ≤
      (B.place F v.toPlace).canSpec.sp l u A Y) :
    (B.prime q).canSpec.sp l u A X ≤ (B.prime q).canSpec.sp l u A Y := by
  have := (B.groups_prime F q).finite
  let := Fintype.ofFinite {v : FinPlace F // v.p = q}
  rw [← gapAt_zero, GroupGapAPI.split B q F]
  exact Finset.sum_eq_zero fun v _ => (gapAt_zero ..).mpr (h v.1 v.2)


section

variable {F : LField} (v : FinPlace F) {ζ : DyadRoot}

lemma vxy_pow (n : ℕ) (h : DyadRoot.Over ζ F) (k : DyadRoot.Over (ζ ^ n) F) :
    vxy v (.ofDyad (ζ ^ n)) = vxy v (.ofDyad ζ) ^ n := by
  have e : DyadRoot.eval' F (ζ ^ n) = DyadRoot.eval' F ζ ^ n := by
    apply Subtype.ext
    change (DyadRoot.eval' F (ζ ^ n) : F) = (DyadRoot.eval' F ζ : F) ^ n
    exact F.emb.injective (by simp [h.emb_eval', k.emb_eval'])
  apply Prod.ext <;> simp [vxy, e]

lemma norm_prime {q : Nat.Primes} (h : v.p = q) :
    ‖castV v (q.val : RingV v)‖ = Real.exp (-Real.log q.val) := by
  subst q
  have hp : 0 < (v.p.val : ℝ) := by exact_mod_cast v.p.prop.pos
  rw [map_natCast, ← map_natCast (algebraMap F v.toPlace.Comp),
    v.toPlace.norm_algebraMap, v.abv_p, Real.exp_neg, Real.exp_log hp]

end

variable [RawAPI] [WinAPI] {s : Scale} (r : Realization s B)

lemma silence_prime {F : LField} (v : FinPlace F) (l u : ℝ) (X : Wire s)
    {q : Nat.Primes} (hv : v.p = q) {ρ : ℝ} (hr : 0 ≤ ρ)
    (he : u - l ≤ ρ * Real.log q.val) :
    ((vView r v l u).lab X).Silence (fun i => (q.val : RingV v) ^ wid s i ρ) :=
  silence_wid r v l u X _ hr (norm_prime v hv).le he


variable [Arith.HaveCanSpec] [SideAPI] [GroupGapAPI]

lemma frob (a b : ℝ) (q : Nat.Primes) (ζ : DyadRoot) {ρ t u e : ℝ}
    (hr : 0 ≤ ρ) (ht : 0 ≤ t) (hu : 0 ≤ u) (he : t + (u + ρ) ≤ e) :
    let f := sp (B.prime q) (ρ * Real.log q.val) (r.obj (pair s a b))
    f (.tensor ((axes r a).pkt (.ofDyad (ζ ^ q.val)) t)
      ((axes r b).pkt (.ofDyad ζ) (q.val * u))) ≤ f (brackets r a b q.val e) := by
  obtain ⟨F,h,k⟩ := ((root_event ζ).and (root_event (ζ ^ q.val))).exists
  refine sp_prime_le q F _ _ _ _ _ fun v hv => ?_
  let z := (B.place F v.toPlace).canSpec
  have mono := z.sp_mono (-(ρ * Real.log q.val)) 0 (r.obj (pair s a b))
  refine le_trans (le_inf (mono (Sb.tensor_mono le_rfl le_top))
    (mono (Sb.tensor_mono le_top le_rfl))) ?_
  dsimp only [z]
  rw [v_br r v _ _ _ (by linarith), v_lft r v _ _ (bin s a) (bin s b),
    v_rgt r v _ _ (bin s a) (bin s b), v_pkt r v _ _ (Site.over_ofDyad.mpr k),
    v_pkt r v _ _ (Site.over_ofDyad.mpr h), vxy_pow v _ h k]
  refine Screen.rect_frob _ q.prop ?_ ht hu hr he
    (silence_prime r v _ _ _ hv hr (by simp))
  rw [← vxy_pow v _ h k]
  exact irr_vxy v (Site.over_ofDyad.mpr k)


theorem axes_br_law : BrLaw (B := B) (axes r) (brackets r) where
  rational := rational_brackets r
  rank _ _ q _ := rank_brackets r q
  rectangle := by
    intro a b P t u e ht hu he
    exact rectangle r a b P ht hu he
  slab a b p dur _ _ _ he ht hb :=
    slab r (botPrime p) (-dur) 0 a b (P := idSite) (Site.over_ofDyad.mpr DyadRoot.over_one)
      he ht hb
  frob := frob r
  bridge a b c q p dur _ _ _ _ hd he ht ha :=
    bridge r (botPrime p) (-dur) 0 a b c q hd he ht ha

theorem axesAPI : AxesAPI where
  law r' _ := axes_law r'
  local_law r' := axes_local r'
  bracket r' := axes_br_law r'

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
