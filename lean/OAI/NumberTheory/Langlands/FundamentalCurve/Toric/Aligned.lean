module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
import OAI.NumberTheory.Langlands.TensorStrip

/-!
# Transporting alignment and endpoint intersection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open CategoryTheory.Langlands


open OC
open scoped Ac

section

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] {X Y : C}

lemma len_tensor (U : Sb X) (V : Sb Y) :
    (len C).sb (U.tensor V) = (len C).sb U * (len C).sb V :=
  ((len C).rk_monic (U.incl_monic.tensor V.incl_monic)).trans (len_tObj ..)

lemma cancel_left {U : Sb X} (hu : U ≠ ⊥) {V W : Sb Y}
    (h : U.tensor V ≤ (⊤ : Sb X).tensor W) : V ≤ W := by
  have e : U.tensor (V ⊓ W) = U.tensor V := by
    rw [Sb.tensor_eq_inf, (tLeft_exact _).sub_inf, ← inf_assoc, ← Sb.tensor_eq_inf,
      ← Sb.top_tensor, inf_eq_left.mpr h]
  have k := congrArg (len C).sb e
  rw [len_tensor, len_tensor] at k
  exact inf_eq_left.mp ((len_faithful C).sb_eq inf_le_left
    (mul_left_cancel₀ (mt (len_faithful C).sb_eq_zero.mp hu) k))

end

namespace Desk

variable [RawAPI] {D : Desk} {a b c t : ℝ} {U : D.Cut a} {V : D.Cut b} {K : LField}

local notation "P" => gView D.r K

lemma align.point (al : D.align a b t U V) {p : K × K} {d : ℝ}
    (hu : U ≠ ⊥) (hj : U ≤ jet D.r a p d) (hd : 0 ≤ d) (ht : 0 ≤ t) (ha : t + d < a) :
    V ≤ jet D.r b p (t + d) := by
  rw [align, br_view D.r K _ ht] at al
  apply cancel_left hu
  exact (le_inf al (Sb.tensor_mono hj le_top)).trans ((P).via_left ht hd ha)

lemma align.left (al : D.align a b t U V) {f : Mor (D.E a).gen (D.E c).gen}
    (ht : 0 ≤ t) (hf : (P).Shift (a := a) c f) :
    D.align c b t (f.push U) V := by
  rw [align, br_view D.r K _ ht] at al ⊢
  obtain ⟨A, g, ok, h, rfl⟩ := hf
  have hi := (P).ok_id (line D.s b)
  have k := (P).push_brace (q := 1) ((P).admission.tensor ok hi) (h.left (seg D.s b)) ht
  refine le_trans ?_ ((Mor.push_mono _ al).trans k)
  change _ ≤ (D.r.map (pair D.s a b) (pair D.s c b) _).push _
  rw [tensor_map D.r K (bin _ a) (bin _ c) (bin _ b) (bin _ b) ok hi,
    (D.r.good K).id, Sb.push_tensor]
  simp
  exact le_rfl

lemma align.right (al : D.align a b t U V) {f : Mor (D.E b).gen (D.E c).gen}
    (ht : 0 ≤ t) (hf : (P).Shift (a := b) c f) :
    D.align a c t U (f.push V) := by
  rw [align, br_view D.r K _ ht] at al ⊢
  obtain ⟨A, g, ok, h, rfl⟩ := hf
  have hi := (P).ok_id (line D.s a)
  have k := (P).push_brace (q := 1) ((P).admission.tensor hi ok) (h.right (seg D.s a)) ht
  refine le_trans ?_ ((Mor.push_mono _ al).trans k)
  change _ ≤ (D.r.map (pair D.s a b) (pair D.s a c) _).push _
  rw [tensor_map D.r K (bin _ a) (bin _ a) (bin _ b) (bin _ c) hi ok,
    (D.r.good K).id, Sb.push_tensor]
  simp
  exact le_rfl

lemma Bond.shift {n : ℕ} {N : ℝ} (h : D.Bond n N a U) {f : Mor (D.E a).gen (D.E c).gen}
    (hf : (P).Shift (a := a) c f) :
    D.Bond n N c (f.push U) := by
  intro w hw hw'
  obtain ⟨T, ad, rat, al, al'⟩ := h w hw hw'
  have : 0 ≤ w / 1000 := div_nonneg ((Nat.cast_nonneg _).trans hw) (by positivity)
  exact ⟨T, ad, rat, al.right this hf, al'.left this hf⟩

open AddMonoidAlgebra
variable {F : ℤ[PairN]} {h : ℕ}

lemma hop_view (D : Desk) (K : LField) (hf : Auxiliary h F)
    (a b : ℝ) (j : ℕ) :
    D.hop F h j a b = (gView D.r K).hop F h j a b := by
  unfold hop Screen.hop
  rw [← hop_map (LField.incl (bot_le : ⊥ ≤ K))]
  exact (D.r.full.incl _ hf.hop_paid.adm).symm

lemma hop_shift (D : Desk) (hf : Auxiliary h F) (hb : a - 1 = b) :
    (gView D.r ⊥).Shift (a := a) b (D.hop F h 1 a b) :=
  ⟨_, _, hf.hop_paid.adm, hf.hop_code (by simpa), rfl⟩

end Desk

theorem loadProof [RawAPI] : LoadAPI where
  step {h F} hf K {l z} fac hl hz D {a b m} hb ha {_ _ J U} bond al no := by
    have sh := D.hop_shift hf hb
    refine ⟨bond.shift sh, al.left zero_le_one sh, ?_⟩
    rw [D.hop_view K hf]
    let P := gView D.r K
    let f := P.hop F h 1 a b
    have ker : J ⊓ f.ker = ⊥ := by
      by_contra hn
      obtain ⟨p, hp, d, hd, g, hg, ne, jet⟩ :=
        P.cut_hop hf hn hb hf.hop_paid.adm inf_le_right fac hl hz
      have al' : D.align a m 1 (J ⊓ f.ker) U :=
        (Sb.tensor_mono inf_le_left le_rfl).trans al
      apply no p hp
      exact ((al'.left zero_le_one hg).point ne jet zero_le_one zero_le_one
        (by linarith)).trans (mono_jet D.r _ (by norm_num))
    have t := (len D.B.R.G).sb_push_add f J
    rw [ker, Length.sb_bot, add_zero] at t
    exact t

open ArithmeticIntersections.Toric

lemma pkt_id [RawAPI] (D : Desk) (K : LField) (a t : ℝ) :
    (D.H a).pkt idSite t = jet D.r a ((1 : K), 1) t := by
  rw [← xy_id K]
  exact pkt_jet D.r (Site.over_ofDyad.mpr DyadRoot.over_one)

private lemma blind [RawAPI] (D : Desk) (Y : D.Cut D.W) (hy : Y ≠ ⊥) :
    ∃ (P : Site) (x : Option (⊥ : LField)),
      (∀ a t, (D.H a).pkt P t = jet D.r a (coords x) t) ∧
      ¬ Y ≤ jet D.r D.W (coords x) (D.W / 8 + D.W / 8) := by
  let K : LField := ⊥
  let d := D.W / 8 + D.W / 8
  by_cases h : Y ≤ jet D.r D.W ((1 : K), 0) d
  · refine ⟨idSite, some 1, pkt_id D K, fun h' => ?_⟩
    have hd : 0 ≤ d := by unfold d; linarith [D.W_ge]
    exact hy (le_bot_iff.mp ((le_inf h h').trans_eq
      ((gView D.r K).disjoint_jet hd hd (by simp [detB, coords])
        (by unfold d; linarith [D.W_ge]))))
  · exact ⟨.origin, some 0, fun _ _ => pkt_jet D.r Site.over_origin, h⟩

private lemma diagonal_jet [RawAPI] (D : Desk) (a b : ℝ)
    {e t : ℝ} (he : 0 ≤ e) (ht : 0 ≤ t) (p : (⊥ : LField) × (⊥ : LField)) :
    (D.diagonal a b e).push ((jet D.r a p t).tensor ⊤) ≤
      (jet D.r (a - e) p t).tensor ⊤ :=
  (gView D.r ⊥).push_lft ((gView D.r ⊥).okBr a b _ (b - e) 1 he)
    (br_code he rfl (by simp)) ht

private lemma tensor_top_inf {C : Ac} [Abel C] [Tensor C] [TensorExact C]
    {X : C} (Y : C) (U V : Sb X) :
    U.tensor (⊤ : Sb Y) ⊓ V.tensor ⊤ = (U ⊓ V).tensor ⊤ := by
  simp only [Sb.tensor_top, (tRight_exact _).sub_inf]

theorem landingProof [RawAPI] : LandingAPI where
  land D Y hy := by
    obtain ⟨P, x, e, no⟩ := blind D Y hy
    refine ⟨P, ?_⟩
    intro a w ha hw U h X send bad
    rw [e] at h bad
    have he : 0 < D.W / 8 := by linarith [D.W_ge]
    let V := U ⊓ jet D.r w (coords x) a
    have al : D.align w D.W (D.W / 8) V Y := by
      rw [Desk.align, ← D.diag_kernel]
      change _ ≤ Mor.pull _ ⊥
      rw [← Mor.push_le_iff, ← Sb.bot_tensor _ (⊤ : Sb (D.E (D.W - D.W / 8)).gen),
        ← bad, ← tensor_top_inf]
      exact le_inf ((Mor.push_mono _ (Sb.tensor_mono inf_le_left le_rfl)).trans send)
        ((Mor.push_mono _ (Sb.tensor_mono inf_le_right le_top)).trans
          (diagonal_jet D _ _ he.le ha _))
    obtain ⟨d, hd, g, hg, ne, j⟩ := (gView D.r ⊥).thin h ha
      (p := x) inf_le_right he
    exact no ((al.left he.le hg).point ne j he.le he.le (by linarith))


section Lowering

open Filter

/-- Price decrease on powered brackets: after chopping both output axes
at z, total nilpotence order suffices for vanishing on the rectangle. -/
lemma mixed_exp {R : Type} [CommRing R] {x y z : R × R} {i j e u v : ℕ} {I : Ideal R}
    (hx : Near I x z i) (hy : Near I y z j)
    (hz : irr z = ⊤) (h : i + j ≤ v + u + e) :
    (detB y z ^ v * detB x z ^ u) * detB x y ^ e ∈ I := by
  let J := irr (detB x z, detB z y)
  apply irr_pow_le hx hy.flip (h.trans (Nat.le_succ _))
  rw [pow_add, pow_add]
  apply Ideal.mul_mem_mul
  · obtain ⟨h1,h2⟩ : detB x z ∈ J ∧ detB z y ∈ J := irr_le.mp le_rfl
    have : detB y z ∈ J := by
      rw [show detB y z = -detB z y by unfold detB; ring]
      exact J.neg_mem h2
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow this v) (Ideal.pow_mem_pow h1 u)
  · apply Ideal.pow_mem_pow
    have k := irr_mul_det x z y
    rwa [hz, Ideal.top_mul, Ideal.span_singleton_le_iff_mem] at k

lemma Desk.diagonal_strip [RawAPI] (D : Desk) (a b : ℝ) {i j e u v : ℝ}
    (he : 0 ≤ e) (hi : 0 ≤ i) (hj : 0 ≤ j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h : i + j ≤ v + u + e) :
    (D.diagonal a b e).push
      (((D.H a).pkt idSite i).tensor ((D.H b).pkt idSite j)) ≤
        ((D.H (a - e)).pkt idSite u).tensor ⊤ ⊔
          Sb.tensor ⊤ ((D.H (b - e)).pkt idSite v) := by
  let K : LField := ⊥
  let P := gView D.r K
  let s := D.s
  let c := a - e
  let d := b - e
  let p := ((1 : K), (1 : K))
  have hp : irr p = ⊤ := by simp [p, irr]
  rw [pkt_id D K, pkt_id D K, pkt_id D K, pkt_id D K]
  let U := (P.jet a p i).tensor (P.jet b p j)
  change (D.diagonal a b e).push U ≤
    (P.jet c p u).tensor ⊤ ⊔ Sb.tensor ⊤ (P.jet d p v)
  rw [← P.ker_chop p hu rfl, ← P.ker_chop p hv rfl,
    ← Mor.ker_tensor_epic _ _, ← wr_seq_wl]
  rotate_left
  · exact Mor.epic_iff_range.mpr (P.chop_onto hp hu rfl)
  · exact Mor.epic_iff_range.mpr (P.chop_onto hp hv rfl)
  let A := Mat.tensor (linM s c (c - u) p u) (Mat.id (line s d))
  let B := Mat.tensor (Mat.id (line s (c - u))) (linM s d (d - v) p v)
  have oa : P.ok A := P.admission.tensor (P.okLin ..) (P.ok_id _)
  have ob : P.ok B := P.admission.tensor (P.ok_id _) (P.okLin ..)
  have formula :
      P.mp (pair s c d) (pair s (c - u) (d - v)) (Mat.seq A B) =
        P.chop c (c - u) p u ▷ₐ P.obj (bin s d) ≫ₐ
        P.obj (bin s (c - u)) ◁ₐ P.chop d (d - v) p v := by
    rw [P.seq _ (pair s (c - u) d) _ oa ob]
    unfold P gView gLect
    dsimp only
    rw [tensor_map D.r K (bin s c) (bin s (c - u)) (bin s d) (bin s d)
          (fair_lin p).adm (P.ok_id _),
        tensor_map D.r K (bin s (c - u)) (bin s (c - u)) (bin s d) (bin s (d - v))
          (P.ok_id _) (fair_lin p).adm, (D.r.good K).id, (D.r.good K).id]
    rfl
  rw [← formula]
  apply (P.test_push (pair s a b) (pair s c d) (pair s (c - u) (d - v))
    (P.okBr a b c d 1 he) (br_code he rfl (by simp [d]))
    (P.admission.seq oa ob) ((lin_code_left p hu rfl).seq (lin_code_right p hv rfl))).mpr
  rw [pow_one]
  have hx := (P.lft_test (p := p) (U := U) hi).mp (Sb.tensor_mono le_rfl le_top)
  have hy := (P.rgt_test (p := p) (U := U) hj).mp (Sb.tensor_mono le_top le_rfl)
  have h' : ∀ᶠ n in s.U, wid s n i + wid s n j ≤ wid s n v + wid s n u + wid s n e := by
    filter_upwards [wid_le s h, wid_add s hi hj, wid_add s hv hu,
      wid_add s (add_nonneg hv hu) he] with n hn e1 e2 e3
    omega
  filter_upwards [hx, hy, ((P.lab (pair s a b)).fst U).eventually h'] with n hx' hy' hn
  exact mixed_exp hx' hy' (irr_cst hp) hn

end Lowering

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
