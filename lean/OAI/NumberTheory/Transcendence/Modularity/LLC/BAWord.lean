module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BOrdinary
import OAI.NumberTheory.Transcendence.Shared.SchemeFrobenius

/-!
# a and Fricke on the special fiber

Compute first for one exact step (level m*q to level m). On ordinaries,
the q-local part of the marking has a well-defined line demanded by
the label. The link computes when each column of the target marking is
zero. If the first column of the source marking is zero (includes SS),
Frobenius itself furnishes the link for a.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec

open Ordinary Matrix

variable {q : Nat.Primes} {m n : Lvl}

local notation "V" q:arg => (Fin 2 → ℤ_[q])

namespace Step

variable (e : m ≤ n) (hd : m.depth q < n.depth q) (hn : n.val = m.val * q.val)

local notation "S" => Scaled.single_a e hd

include hn

private lemma left_single (v : V q) :
    (S).left *ᵥ Col.single q v = Col.single q ![v 0, q.val * v 1] := by
  apply mulVec_single_eq
  rw [Scaled.localMat_left,hn,Nat.mul_div_cancel_left _ m.pos]
  funext i
  have hq : (q.val : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.mpr q.property.ne_zero
  fin_cases i <;> simp [GLAd.single,-map_inv,mulVec,dotProduct,Fin.sum_univ_two,hq]

private lemma decomp (z : Col) :
    ∃ v : V q, ∃ w, (S).left *ᵥ w = q.val • w ∧ z = Col.single q v + w := by
  let v := Col.proj q z
  let w := z - Col.single q v
  refine ⟨v,w,?_, (add_sub_cancel ..).symm⟩
  refine Col.atQ_ext fun r => ?_
  rw [Col.atQ_mulVec,Scaled.localMat_left,hn,Nat.mul_div_cancel_left _ m.pos,
    Nat.cast_smul_eq_nsmul,smul_mulVec,map_nsmul]
  by_cases hr : r = q
  · subst r
    have hw : Col.proj q w = 0 := by simp [w,v]
    have haz : Col.atQ q w = 0 := funext fun i => by
      change (Col.proj q w i : ℚ_[q]) = 0
      rw [hw]; simp
    rw [haz,mulVec_zero]
  · simp [GLAd.single,hr]

omit hn in
private lemma degree : (S).degree = q.val := by
  rw [Scaled.degree_eq_iff,GLAd.detAbs_single]
  simp [-map_inv]

variable {α : Mark n (kBar q)} {β : Mark m (kBar q)}

private lemma ker_range (P : α.E.Pt) :
    (∃ z, α.col ((S).ker *ᵥ z) = P) ↔
    ∃ t, α.col (Col.single q ![m.val * t, 0]) = P := by
  have hk (v : V q) :
      α.col ((S).ker *ᵥ Col.single q v) =
        α.col (Col.single q ![m.val * v 0,0]) := by
    rw [Scaled.ker,smul_mulVec,left_single e hd hn, ← map_nsmul]
    apply sub_eq_zero.mp
    rw [← map_sub, ← map_sub]
    have eq : m.val • ![v 0,q.val * v 1] - ![m.val * v 0,0] = n.val • ![0,v 1] := by
      ext i; fin_cases i <;> simp [hn,mul_assoc]
    rw [eq,map_nsmul,α.col_level]
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨v,w,hw,rfl⟩ := decomp e hd hn z
    refine ⟨v 0, ?_⟩
    rw [mulVec_add,map_add,hk,Scaled.ker,smul_mulVec,hw, ← mul_smul, ← hn,α.col_level,add_zero]
  · rintro ⟨t,rfl⟩
    exact ⟨_,hk ![t,0]⟩

private lemma col_zero {φ} (h : Links α β S φ) {k} (hf : Frame α k) (v : V q) :
    β.col (Col.single q v) = 0 ↔
    ∃ t : ℤ_[q], (q.val : ℤ_[q]) ^ n.depth q ∣
      GLq.integral q k⁻¹ 1 0 * (v 0 - m.val * t) +
      GLq.integral q k⁻¹ 1 1 * (q.val * v 1) := by
  rw [← h.marking,h.ker,ker_range e hd hn,left_single e hd hn]
  refine exists_congr fun t => ?_
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← map_sub,hf]
  simp [mulVec,dotProduct,Fin.sum_univ_two]

variable [LabelLaw] {x : (X n).pt (kBar q)}

omit hn in
private lemma line {x : (X m).pt (kBar q)} (hx : Models x β) (ho : ¬ isSS x) :
    lab x = 1 ↔ β.col (Col.single q ![1,0]) = 0 := by
  have : (Pi.single 0 1 : V q) = ![1,0] := by ext i; fin_cases i <;> simp
  simpa [OL.col0,this] using hx.lab_iff ho 1

omit hn in
private lemma reduced (hx : Models x α) (ho : ¬ isSS x) {k} (hf : Frame α k)
    {d} (h : d ≤ n.depth q) :
    OL.reduce h (lab x) = 1 ↔ (q.val : ℤ_[q]) ^ d ∣ GLq.integral q k⁻¹ 1 0 := by
  rw [(hx.lab_iff ho k).mpr ((hf.col _).mp rfl), OL.reduce_smul, OL.reduce_one]
  simpa only [mul_one,one_smul,GLq.red_apply,pow_dvd] using label_eq (d := d) k 1

variable [EC.KernelTheory] [StableLaw]

omit hn in
private lemma horizontal (hx : Models x α) (hl : lab x = 1) (s : ℤ_[q]) :
    α.col (Col.single q ![s,0]) = 0 := by
  by_cases ho : isSS x
  · exact hx.col_single_ss ho _
  obtain ⟨k,hk⟩ := exists_frame hx ho
  have hc := (reduced hx ho hk le_rfl).mp (by rw [hl,OL.reduce_one])
  rw [hk]
  simpa [mulVec,dotProduct,Fin.sum_univ_two] using dvd_mul_of_dvd_left hc s

private lemma frob [EC.LiftTheory] [Moves] (hm : Safe q m)
    (hx : Models x α) (hl : lab x = 1) :
    (move (S).dom).pt x =
      ((move (Dom.one e)).pt x).map (frobenius (kBar q) q) := by
  rw [move_one e]
  obtain ⟨φ,hdφ,hφ⟩ := (EC.KernelTheory.charLaw (kBar q) q).frob α.E
  refine hx.move_spec ((hx.restrict e hm.good_kBar).map _) (φ := φ)
    (hg := S) ⟨BasicLinks.of_injective ?_ ?_, ?_⟩
  · intro a b hab
    rw [hφ,hφ] at hab
    exact EC.Pt.map_injective (frobenius (kBar q) q).injective hab
  · intro z
    rw [hφ,Mark.map_col,Mark.restrict_col,show n.val / m.val = q.val by rw [hn,Nat.mul_div_cancel_left _ m.pos]]
    obtain ⟨v,w,hw,rfl⟩ := decomp e hd hn z
    rw [mulVec_add,left_single e hd hn,hw,smul_add, ← map_nsmul]
    apply congrArg (EC.Pt.map · _)
    rw [map_add,map_add,add_left_inj, ← sub_eq_zero, ← map_sub, ← map_sub,
      show ![v 0,q.val * v 1] - q.val • v = ![v 0 - q.val * v 0,0] by ext i; fin_cases i <;> simp]
    exact horizontal hx hl _
  · rw [(degree e hd).trans hdφ.symm]
    exact φ.hasDegree_degree

variable [MarkerLaw]

private lemma a (hm : Safe q m) (h₀ : m.depth q ≠ 0)
    (hx : Models x α) (ho : ¬ isSS x) :
    lab ((move (S).dom).pt x) = 1 ↔ lab x = 1 := by
  obtain ⟨k,hk⟩ := exists_frame hx ho
  obtain ⟨β,hy⟩ := hx.exists_move (S).dom hm.good_kBar
  obtain ⟨φ,hφ⟩ := links_special S hx hy
  rw [line hy (mt (isSS_move ..).mp ho),col_zero e hd hn hφ hk,
    ← OL.reduce_refl (lab x), reduced hx ho hk]
  have hu (t : ℤ_[q]) : IsUnit (1 - m.val * t) := by
    apply one_plus_unit
    rw [sub_sub_cancel_left,dvd_neg]
    exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (not_not.mp (mt Lvl.depth_eq_zero.mpr h₀))) _
  simp only [cons_val_zero,cons_val_one, mul_zero,add_zero]
  simp_rw [IsUnit.dvd_mul_right (hu _)]
  exact exists_const _

section
omit hn [LabelLaw] [EC.KernelTheory] [StableLaw] [MarkerLaw]

private def τ (q : Nat.Primes) : GLq.K q :=
  (GLq.integral q).symm (G2.w _)⁻¹

private lemma col_τ : OL.col0 (τ q) = Col.single q ![0,-1] := by
  rw [OL.col0,τ,MulEquiv.apply_symm_apply,G2.val_w_inv]
  congr 1
  ext i; fin_cases i <;> simp

private lemma fricke_decomp :
    move (Scaled.single_fricke e hd).dom =
      move (S).dom ≫ move (Dom.single_K m (τ q).property) := by
  rw [move_comp]
  apply move_congr
  rw [← map_mul,τ,GLq.coe_integral_symm]
  have eq : GLq.incl q (G2.w _) = GLq.w q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [map_inv (GLq.incl q),eq]
  apply congrArg
  apply Units.ext
  rw [GLq.val_W_inv,Units.val_mul,G2.val_w_inv]
  simp [-map_inv]

private lemma digit_test (hm : Safe q m) (he : m.depth q = 1) (A : GLq.GLZ q) :
    (∃ t : ℤ_[q], (q.val : ℤ_[q]) ^ 2 ∣
      A 1 0 * (0 - m.val * t) + A 1 1 * (q.val * -1)) ↔ ¬(q.val : ℤ_[q]) ∣ A 1 0 := by
  let u := (hm.away.val : ℤ_[q])
  have hu : IsUnit u := hm.away_unit (fun h => by
      have := h.map PadicInt.toZMod
      simp at this)
  have he' : (m.val : ℤ_[q]) = u * q.val := by
    simpa [he] using congrArg (Nat.cast : ℕ → ℤ_[q]) hm.away_mul.symm
  conv_lhs =>
    arg 1; ext t
    rw [he', show A 1 0 * _ + A 1 1 * _ =
      q.val * (-(A 1 0 * u * t + A 1 1)) by ring, sq,
      mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr q.property.ne_zero), dvd_neg]
  constructor
  · rintro ⟨t,ht⟩ hc
    apply (not_unit _).mpr _ A.det.isUnit
    rw [GeneralLinearGroup.val_det_apply,det_fin_two]
    exact dvd_sub (dvd_mul_of_dvd_right ((dvd_add_right (hc.mul_right u |>.mul_right t)).mp ht) _)
      (hc.mul_left _)
  · intro hc
    obtain ⟨t,ht⟩ := ((not_not.mp (mt (not_unit _).mp hc)).mul hu).dvd (a := -A 1 1)
    exact ⟨t,by rw [← ht,neg_add_cancel]; exact dvd_zero _⟩

end

private lemma fricke (hm : Safe q m) (he : m.depth q = 1) (hn' : n.depth q = 2)
    (hx : Models x α) (ho : ¬ isSS x) :
    lab ((move (Scaled.single_fricke e hd).dom).pt x) = 1 ↔
      lab ((move (Dom.one e)).pt x) ≠ 1 := by
  obtain ⟨k,hk⟩ := exists_frame hx ho
  obtain ⟨β,hy⟩ := hx.exists_move (S).dom hm.good_kBar
  obtain ⟨φ,hφ⟩ := links_special S hx hy
  have ho' := mt (isSS_move (S).dom x).mp ho
  rw [fricke_decomp e hd, Scheme.pt.pt_comp,lab_move_K hm _ ho',inv_smul_eq_iff,
    hy.lab_iff ho', col_τ, col_zero e hd hn hφ hk, lab_move_of_one hm (Dom.one e) rfl,
    Ne,reduced hx ho hk, he,pow_one, hn']
  exact digit_test hm he _

end Step

variable [LabelLaw] [EC.KernelTheory] [StableLaw] {x : (X n).pt (kBar q)} {α : Mark n (kBar q)}
  (hm : Safe q m) (e : m ≤ n) (hd : m.depth q < n.depth q)

include hm

variable [MarkerLaw] [EC.LiftTheory] [Moves]

private lemma interior (hx : Models x α) :
    (OL.reduce (Nat.succ_le_of_lt hd) (lab x) = 1 →
      (move (Scaled.single_a e hd).dom).pt x =
        ((move (Dom.one e)).pt x).map (frobenius (kBar q) q)) ∧
    (¬ isSS x → m.depth q ≠ 0 →
      (lab ((move (Scaled.single_a e hd).dom).pt x) = 1 ↔
        OL.reduce (Nat.succ_le_of_lt hd) (lab x) = 1)) ∧
    (¬ isSS x → m.depth q = 1 →
      (lab ((move (Scaled.single_fricke e hd).dom).pt x) = 1 ↔
        lab ((move (Dom.one e)).pt x) ≠ 1)) := by
  let l := hm.setDepth (m.depth q + 1)
  have em : m ≤ l := (hm.le_setDepth _).mpr (Nat.le_succ _)
  have en : l ≤ n := by
    refine Lvl.le_iff_depth.mpr fun r => ?_
    rw [hm.depth_setDepth]
    split
    · subst r; exact hd
    · exact Lvl.depth_mono _ e
  have hl := hm.mono em
  have hd' : l.depth q = m.depth q + 1 := hm.depth_setDepth_self _
  have h : m.depth q < l.depth q := hd'.ge
  have hn : l.val = m.val * q.val := by
    dsimp [l]
    rw [Lvl.Safe.setDepth,Lvl.val_mul,pow_succ, ← mul_assoc,hm.away_mul]
  obtain ⟨β,hy⟩ := hx.exists_move (Dom.one en) hl.good_kBar
  have he : lab ((move (Dom.one en)).pt x) = 1 ↔ OL.reduce (Nat.succ_le_of_lt hd) (lab x) = 1 := by
    rw [← (OL.reduce_bijective hd'.symm).injective.eq_iff,
      lab_move_of_one hl (Dom.one en) rfl, OL.reduce_reduce, OL.reduce_one]
  rw [← he, ← move_one_comp en (Dom.one em), ← move_one_comp en (Scaled.single_a em h).dom,
    ← move_one_comp en (Scaled.single_fricke em h).dom,
    Scheme.pt.pt_comp, Scheme.pt.pt_comp, Scheme.pt.pt_comp, ← isSS_move (Dom.one en)]
  exact ⟨Step.frob em h hn hm hy, fun ho h₀ => Step.a em h hn hm h₀ hy ho,
    fun ho h₀ => Step.fricke em h hn hm h₀ (by omega) hy ho⟩

private lemma frob (hl : OL.reduce (Nat.succ_le_of_lt hd) (lab x) = 1) :
    (move (Scaled.single_a e hd).dom).pt x =
      ((move (Dom.one e)).pt x).map (frobenius (kBar q) q) := by
  by_cases ho : isSS x
  · obtain ⟨α,hx⟩ := SS.models (hm.mono e) ⟨x,ho⟩
    exact (interior hm e hd hx).1 hl
  have hc := (Fiber.snd (X n) (kBar q)).natCast_zero q
    (Scheme.natCast_zero_Sp q (CharP.cast_eq_zero _ _))
  obtain ⟨Z,hZ,h⟩ := closed_eq (q := q) (Fiber.fst .. ≫ move (Scaled.single_a e hd).dom)
    ((special q n).frobenius q hc ≫ Fiber.fst .. ≫ move (Dom.one e))
  have he (y : (X n).pt (kBar q)) :
      Fiber.ofPt y ∈ Z ↔ (move (Scaled.single_a e hd).dom).pt y =
        ((move (Dom.one e)).pt y).map (frobenius (kBar q) q) := by
    simpa only [Scheme.pt.pt_comp, Scheme.frobenius_pt,Scheme.pt.pt_map,Fiber.fst_point]
      using! h (Fiber.point y (.id _))
  rw [← he]
  refine Fiber.of_models (hm.mono e).good_kBar
    (open_label {l | OL.reduce (Nat.succ_le_of_lt hd) l = 1}) (fun z => z.val ∈ Z)
    (hZ.preimage continuous_subtype_val) ?_
    ⟨_,(ofPt_mem_ordinary x).mpr ho,hl⟩
  exact fun y _ hy hz => (he _).mpr ((interior hm e hd hy).1 hz.2)

omit hm

public theorem ALaw.assemblyStep : ALaw where
  frob_move_a hm e hd _ hl := frob hm e hd hl
  lab_move_a {q m n} hm e hd h₀ x := by
    by_cases ho : isSS x
    · rw [lab_of_isSS ((isSS_move ..).mpr ho),lab_of_isSS ho,OL.reduce_one]
      simp
    have h := Fiber.lc_of_models (hm.mono e).good_kBar (isOpen_ordinary ..)
      ((lc_label_move (Scaled.single_a e hd).dom).prodMk (label_locallyConstant q n))
      (fun p => p.1 = 1 ↔ OL.reduce (Nat.succ_le_of_lt hd) p.2 = 1)
    simp only [Set.domRestrict_apply,specialMove_ofPt,label_ofPt] at h
    simpa only [specialMove_ofPt,label_ofPt] using h
      (fun _ _ hy ho => (interior hm e hd hy).2.1 ((ofPt_mem_ordinary _).mp ho) h₀)
      ⟨_,(ofPt_mem_ordinary x).mpr ho⟩
  lab_move_fricke {q m n} hm e hd he x ho := by
    have h := Fiber.lc_of_models (hm.mono e).good_kBar (isOpen_ordinary q n)
      ((lc_label_move (Scaled.single_fricke e hd).dom).prodMk (lc_label_move (Dom.one e)))
      (fun p => p.1 = 1 ↔ p.2 ≠ 1)
    simp only [specialMove_ofPt,label_ofPt] at h
    simpa only [specialMove_ofPt,label_ofPt] using h
      (fun _ _ hy ho => (interior hm e hd hy).2.2 ((ofPt_mem_ordinary _).mp ho) he)
      ⟨_,(ofPt_mem_ordinary x).mpr ho⟩
  frob_move_fricke {q m n} hm e hd x := by
    apply SS.pt_injective
    change (move _).pt x.pt = _
    rw [Step.fricke_decomp e hd, Scheme.pt.pt_comp]
    exact (congrArg SS.pt (ss_K hm (Step.τ q).property
      (x.move (Scaled.single_a e hd).dom))).trans
      (frob hm e hd (x := x.pt) (by rw [lab_of_isSS x.property,OL.reduce_one]))

end OAI.NumberTheory.Transcendence.Modularity.LLC.StrataSpec
