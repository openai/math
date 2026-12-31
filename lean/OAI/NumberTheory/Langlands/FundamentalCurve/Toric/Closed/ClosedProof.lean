module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Closed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.OC.MatBasic
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ReefDFT.ReefJet
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.LocalLaw
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowCylinder
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.MapTensor

/-!
# Closed-endpoint dictionary

Both moment spaces (strict or closed convention) are identified:
truncation and its section realize mutually inverse isomorphisms.
Under this chart the heads and packets agree globally, and on windows
the shortenings also agree. Thus the specialization identity already
proved with the strict convention gives the literal-degree one here.
For padded bracket packets we reduce to unpadded by compatibility
of specialization with tensoring and interchange.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

namespace Closed

open ArithmeticIntersections OC
open scoped Ac

/-! ## Chart and jets -/

section

variable (s : Scale) (a : ℝ)

open Filter

lemma degree (q : ℚ) (hq : 0 ≤ q) : ∀ᶠ i in s.U, (wid s i q : ℝ) = q * s.K i := by
  have d : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hq)
  have val : (q.den : ℝ) * q = n := by
    rw [Rat.cast_def, e, Int.cast_natCast, mul_div_cancel₀ _ d.ne']
  filter_upwards [wid_mul_nat s (show 0 ≤ (q : ℝ) by exact_mod_cast hq) q.den, wid_nat s n]
    with i h k
  apply mul_left_cancel₀ d.ne'
  rw [← mul_assoc, val]
  rw [val, k] at h
  exact_mod_cast h.symm

lemma axis_rank : (axis s a).rank = max a 0 := by
  simp only [Space.rank, axis, Scale.lim, Fintype.card_fin, pow_one, Nat.cast_add, Nat.cast_one, add_div]
  apply Tendsto.limUnder_eq
  simpa using (wid_tends' s a).add (tendsto_const_nhds (x := (1 : ℝ)) |>.div_atTop s.grows_cast_K)

def inc : Mat (line s a) (axis s a) F := .ofFn fun _ => Fin.castSucc
def proj : Mat (axis s a) (line s a) F := (inc s a).transpose

lemma budget_i : (inc s a).Budget 0 := by
  unfold inc; exact Mat.budget_ofFn (X := line s a) (Y := axis s a) rfl _
lemma budget_p : (proj s a).Budget 0 := (budget_i s a).transpose

variable {s} [RawAPI] {B : Base} [B.Valid] (r : Realization s B)

structure Represents (e : chart r) : Prop where
  hom (w) : (E r w).map (r.obj (wire s w)) (e w).hom = r.map (bin s w) (wire s w) (inc s w)
  inv (w) : (r.obj (wire s w)).map (E r w) (e w).inv = r.map (wire s w) (bin s w) (proj s w)

lemma chart_exists : ∃ e, Represents r e := by
  have iso (w : ℝ) :
      ∃ e, (E r w).map (r.obj (wire s w)) (IsoA.hom e) = r.map (bin s w) (wire s w) (inc s w) ∧
        (r.obj (wire s w)).map (E r w) e.inv = r.map (wire s w) (bin s w) (proj s w) := by
    let i := r.map (bin s w) (wire s w) (inc s w)
    let p := r.map (wire s w) (bin s w) (proj s w)
    have h : i ≫ₐ p = aid _ := by
      have id : (inc s w).seq (proj s w) = Mat.id _ :=
        Mat.ofFn_retract (X := line s w) (Y := axis s w)
          (fun _ => Fin.castSucc) (fun _ => Fin.castSucc_injective _)
      unfold i p
      rw [← (r.good F).seq (budget_i s w).admissible (budget_p s w).admissible, id,
        (r.good F).id]
    have hp : p.Monic := by
      apply (len_faithful _).monic_of_rk
      rw [(len _).rk_epic ((show (i ≫ₐ p).Epic by rw [h]; exact (IsoA.refl _).hom_epic).of_seq)]
      exact (rank_shelf r w).trans ((RawAPI.rank r (wire s w)).trans (axis_rank s w)).symm
    let g : IsoA _ _ := ⟨i, p, h, hp.cancel.mp (by rw [Mor.seq_assoc, h]; simp)⟩
    have hi : (E r w).Integral (r.obj (wire s w)) g.hom :=
      (r.good F).integral (bin s w) (wire s w) (budget_i s w)
    have hj : (r.obj (wire s w)).Integral (E r w) g.inv :=
      (r.good F).integral (wire s w) (bin s w) (budget_p s w)
    exact ⟨hi.liftIso hj, hi.map_lift, hj.map_lift⟩
  choose e he he' using iso
  exact ⟨e, he, he'⟩

lemma head_ok (s) (w t : ℝ) : (head s w t).Admissible := by
  apply Paid.adm
  apply paid_one rfl
  intro v i y x
  rw [head, Matrix.diagonal_apply]
  split_ifs <;> simp

variable {r} {e : chart r}

omit [B.Valid] in
lemma head_chart (he : Represents r e) (w t) :
    (axes r w).head t = (E r w).map (r.obj (wire s w)) (e w).hom ≫ₐ
      r.map (wire s w) (wire s w) (head s w t) ≫ₐ
      (r.obj (wire s w)).map (E r w) (e w).inv := by
  rw [he.hom, he.inv]
  have id : (inc s w).seq ((head s w t).seq (proj s w)) = headM s w t := by
    apply Mat.ext; intro i y x
    unfold proj inc
    rw [Mat.ofFn_seq_apply, Mat.seq_ofFn_transpose_apply]
    simp [head, headM, Matrix.diagonal_apply]
  have hi := (budget_i s w).admissible
  have hm := head_ok s w t
  have hp := (budget_p s w).admissible
  rw [← (r.good F).seq hm hp, ← (r.good F).seq hi (hm.seq hp), id]
  rfl

open Polynomial in
lemma jets_ok (s) (w t : ℝ) : (jets s w t).Admissible := by
  apply Paid.adm
  apply paid_wid_arch (A := jets s w t) (t := w) (h := 1) rfl rfl
  intro v i y x
  rw [jets, ReefDFT.inject, Matrix.of_apply, one_mul, taylor_pow, taylor_X,
    coeff_X_add_C_pow, one_pow, one_mul]
  rcases v with v | v
  · rw [archFee, Real.exp_zero, one_pow]
    exact v.isNonarchimedean.apply_natCast_le_one (by simp) (by simp)
  · rw [archFee]
    change v _ ≤ _
    rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
    have : (2 : ℝ) ≤ Real.exp 1 := (by norm_num : (2:ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp _)
    exact le_trans (show _ ≤ (2 : ℝ) ^ wid s i w from by
      exact_mod_cast (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ y.isLt)))
        (pow_le_pow_left₀ (by norm_num) this _)

lemma pkt (he : Represents r e) {w t} (ht : 0 ≤ t) (h : t ≤ w) :
    (axes r w).pkt idSite t = (r.map (bin s t) (wire s w) (jets s w t) ≫ₐ
      (r.obj (wire s w)).map (E r w) (e w).inv).range := by
  have id : (jets s w t).seq (proj s w) = ReefDFT.rise s w t (unitAt F 1) := by
    rw [unitAt_one]
    apply Mat.ext; intro i y x
    unfold proj inc
    rw [Mat.seq_ofFn_transpose_apply]
    rfl
  rw [he.inv, ← (r.good F).seq (jets_ok s w t) (budget_p s w).admissible, id,
      ReefDFT.rise_range r (by simp) ht h]
  rfl

end

/-! ## Window -/

section

variable {s : Scale} {a b t : ℝ} {q : ℕ}
  {R S : Type} [CommRing R] [CommRing S]

lemma matrix_map (σ : R →+* S) :
    (matrix s a b q t).map σ = matrix s a b q t := by
  funext i
  rw [Mat.map_apply, matrix, matrix, ← cutM_map, map_pow, br_map]

lemma integral (v : FinPlace F) (s a b q t) :
    (matrix (R := v.Comp) s a b q t).AtMost 0 := by
  rw [← matrix_map (castV v)]
  exact cast_bound _

lemma win_closed {m n : ℕ} (i : Fin m × Fin n) :
    ((win (m+1)).prodMap (win (n+1))) (Prod.map Fin.castSucc Fin.castSucc i) =
      ((1,0), (1,0)) + ((win m).prodMap (win n)) i := by
  rcases i with ⟨j,k⟩
  change (win _ (Fin.castSucc j), win _ (Fin.castSucc k)) =
      ((1,0), (1,0)) + (win _ j, win _ k)
  simp [win_apply]
  omega

open AddMonoidAlgebra in
lemma compression :
    ((inc s a).tensor (inc s b)).seq
      ((matrix s a b q t).seq ((proj s (a-t)).tensor (proj s (b-q*t)))) =
        brM s a b (a-t) (b-q*t) q t := by
  unfold proj inc
  rw [← Mat.transpose_tensor, Mat.ofFn_tensor, Mat.ofFn_tensor]
  apply Mat.ext; intro i y x
  rw [Mat.ofFn_seq_apply, Mat.seq_ofFn_transpose_apply, matrix, cutM,
    Matrix.of_apply, win_closed, win_closed]
  have shift (a b : Two) :
      (single (a+b) (1 : F)) = single a 1 * single b 1 := by rw [single_mul_single, one_mul]
  rw [shift, mul_assoc, coeff_single_mul_add, one_mul]
  rfl

variable [WinAPI] {B : Base} {r : Realization s B}
  (v : Place F) (l u : ℝ) (X Y : Wire s)

omit [WinAPI] in
lemma budget_local {X Y : Space s} {M : Mat X Y F} (h : M.Budget 0) :
    (M.atPlace v).AtMost 0 := by simpa using h.atMost v

lemma win_integral {M : Mat X.space Y.space F} (h : M.Budget 0)
    {i : Mor (r.obj X).obj (r.obj Y).obj}
    (e : (r.obj X).map (r.obj Y) i = r.map X Y M) :
    r.win v l u X Y (M.atPlace v) = ((B.place F v).reduce l u).map i := by
  have w := (r.win_law v l u).spec X Y h.admissible.grade (budget_local v h)
  have t := w M h.admissible (by rw [sub_self]; exact Mat.atMost_zero _)
    (r.obj Y) (aid _) i (by rw [e, Arith.Bundle.map_aid]; simp)
  simpa using t

lemma win_conj (Y' Z : Wire s)
    {M : Mat X.space Y.space F} {N : Mat Y'.space Z.space F}
    (hm : M.Budget 0) (hn : N.Budget 0)
    {i : Mor (r.obj X).obj (r.obj Y).obj} {j : Mor (r.obj Y').obj (r.obj Z).obj}
    (hi : (r.obj X).map (r.obj Y) i = r.map X Y M)
    (hj : (r.obj Y').map (r.obj Z) j = r.map Y' Z N)
    (A : Mat Y.space Y'.space v.Comp)
    (ha : Y.space.grade = Y'.space.grade) (h : A.AtMost 0) :
    ((B.place F v).reduce l u).map i ≫ₐ r.win v l u Y Y' A ≫ₐ
      ((B.place F v).reduce l u).map j =
        r.win v l u X Z ((M.atPlace v).seq (A.seq (N.atPlace v))) := by
  have gm := hm.admissible.grade
  have gn := hn.admissible.grade
  have cm := budget_local v hm
  have cn := budget_local v hn
  rw [(r.win_law v l u).seq X Y Z gm (ha.trans gn) cm (by simpa using h.seq cn),
      (r.win_law v l u).seq Y Y' Z ha gn h cn,
      win_integral v l u X Y hm hi, win_integral v l u Y' Z hn hj]

lemma shorten_eq {e : chart r} (he : Represents r e) (v : FinPlace F) (l u a b q t) :
    shorten r e v.toPlace l u a b q t =
      r.win v.toPlace l u (pair s a b) (pair s (a-t) (b-q*t))
        (brM s a b (a-t) (b-q*t) q t) := by
  let c := a - t
  let d := b - q * t
  have hm : ((inc s a).tensor (inc s b)).Budget 0 := by
    simpa using (budget_i s a).tensor (budget_i s b)
  have hn : ((proj s c).tensor (proj s d)).Budget 0 := by
    simpa using (budget_p s c).tensor (budget_p s d)
  have hi : (product r a b).map (r.obj (wire₂ s a b)) ((e a).hom ⊗ₐ (e b).hom) =
      r.map (pair s a b) (wire₂ s a b) ((inc s a).tensor (inc s b)) := by
    rw [tensor_map r F (bin s a) (wire s a) (bin s b) (wire s b)
      (budget_i s a).admissible (budget_i s b).admissible, ← he.hom, ← he.hom]
    exact Arith.Bundle.map_tensor _ _ _ _ _ _
  have hj : (r.obj (wire₂ s c d)).map (product r c d) ((e c).inv ⊗ₐ (e d).inv) =
      r.map (wire₂ s c d) (pair s c d) ((proj s c).tensor (proj s d)) := by
    rw [tensor_map r F (wire s c) (bin s c) (wire s d) (bin s d)
      (budget_p s c).admissible (budget_p s d).admissible, ← he.inv, ← he.inv]
    exact Arith.Bundle.map_tensor _ _ _ _ _ _
  refine (win_conj v.toPlace l u (pair s a b) (wire₂ s a b) (wire₂ s c d)
    (pair s c d) hm hn hi hj _ (Eq.refl 2) (integral v s a b q t)).trans ?_
  unfold Mat.atPlace
  rw [← matrix_map (algebraMap F v.Comp), ← Mat.map_seq, ← Mat.map_seq,
      compression, brM_map]

lemma br_sp [RawAPI] [B.Valid] [Arith.HaveCanSpec]
    {e : chart r} (he : Represents r e) (v : FinPlace F) (l u a b q) {t} (ht : 0 ≤ t) :
    (B.place F v.toPlace).canSpec.sp l u (product r a b) (brackets r a b q t) =
      (shorten r e v.toPlace l u a b q t).ker := by
  rw [shorten_eq he, ← brM_map (castV v)]
  exact sp_br r v l u q ht

end

/-! ## Passive -/

section

open Arith

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good] (l u : ℝ)

lemma map_inter (A B C D : R.Bundle) :
    ((A.tensor B).tensor (C.tensor D)).map ((A.tensor C).tensor (B.tensor D))
      (tInterchange A.obj B.obj C.obj D.obj).hom =
    (tInterchange A.gen B.gen C.gen D.gen).hom := by
  have seq {X Y Z : R.Bundle}
      {i : Mor X.obj Y.obj} {j : Mor X.gen Y.gen}
      {k : Mor Y.obj Z.obj} {m : Mor Y.gen Z.gen}
      (h : X.map Y i = j) (p : Y.map Z k = m) :
      X.map Z (i ≫ₐ k) = j ≫ₐ m := by rw [Bundle.map_seq X Y, h, p]
  have tensor {X Y Z W : R.Bundle}
      {i : Mor X.obj Y.obj} {j : Mor X.gen Y.gen}
      {k : Mor Z.obj W.obj} {m : Mor Z.gen W.gen}
      (h : X.map Y i = j) (p : Z.map W k = m) :
      (X.tensor Z).map (Y.tensor W) (i ⊗ₐ k) = j ⊗ₐ m := by rw [Bundle.map_tensor, h, p]
  exact seq (A.map_tAssoc_hom B (C.tensor D)) (seq
    (tensor A.map_aid (seq (B.map_tAssoc_inv C D)
      (seq (tensor (B.map_tBraid_hom C) D.map_aid) (C.map_tAssoc_hom B D))))
    (A.map_tAssoc_inv C (B.tensor D)))

variable (P X Y : R.Bundle)

lemma sp_interleave (U : (X.tensor Y).Cut) {Z : R.C}
    (f : Mor (v.reduce l u (X.tensor Y).obj) Z) (h : s.sp l u (X.tensor Y) U = f.ker) :
    s.sp l u (pad P X Y) (duo P.gen U) = (interleave v l u P X Y f).ker := by
  let swap := (v.reduce l u).iso (tInterchange P.obj P.obj X.obj Y.obj)
  rw [duo, ← map_inter P P X Y,
    ← s.push_sp_monic l u ((P.tensor P).tensor (X.tensor Y)) (pad P X Y) swap.hom_monic,
    s.sp_top_tensor, h]
  let k := v.rgtComb l u (P.tensor P) (X.tensor Y)
  let t := tLeft (P.tensor P).obj
  change swap.hom.push (k.hom.push (t.sub f.ker)) = (swap.inv ≫ₐ k.inv ≫ₐ t.map f).ker
  rw [Mor.ker_seq, Mor.ker_seq, swap.push_eq_pull, k.push_eq_pull]
  rw [((R.exact_left (P.tensor P).obj).sub_ker f)]

end

public theorem proof [WinAPI] [RawAPI] [Arith.HaveCanSpec] : API := by
  refine ⟨degree, inferInstance, ?_⟩
  intro s B _ r
  obtain ⟨e, he⟩ := chart_exists r
  refine ⟨e, head_ok s, head_chart he, jets_ok s, pkt he, (integral · s), br_sp he, ?_⟩
  intro P v l u a b q t h
  exact sp_interleave _ _ _ _ _ _ _ _ (br_sp he v l u a b q h)

end Closed
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
