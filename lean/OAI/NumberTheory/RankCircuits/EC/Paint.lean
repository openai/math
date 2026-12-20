module
public import OAI.NumberTheory.RankCircuits.EC.Palette
public import OAI.NumberTheory.RankCircuits.EC.Read
public import OAI.NumberTheory.RankCircuits.EC.Clear

/-!
# Painting palette letters

MW packet explicit evaluation: Q-word reading is the core-half
pair ψ ratio with input shifted by Q. Then multiply by the Fourier
phase on the sheet-grid. The point of this construction is to get
simultaneously RR ("MDS") health, sharp/exact label cost, and
cheap three-way collision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Job

variable {E : Env} (J : Job E)

instance : NeZero J.paintN := by unfold paintN; infer_instance

lemma d_paint : J.d ∣ J.paintN := ⟨8*J.d,by unfold paintN; ring⟩

lemma paint_dvd : J.paintN ∣ J.mainN :=
  ⟨4*J.d^2,by unfold mainN paintN; ring⟩

def paint := E.level J.paintN

lemma paint_main : J.paint ≤ J.main := E.level_mono J.paint_dvd

lemma paint_zero : pr (0 : Z) ∈ J.paint := by simp

open Palette

def bead (b i : Bool) : Z :=
  if i then t.up - (mark b).up else (mark b).up

lemma bead_grid (b i) : pr (bead b i) ∈ grid 2 := by
  cases i
  · exact (mark b).up_mem
  · rw [bead,ite_eq_left rfl,map_sub]; exact (grid _).sub_mem t.up_mem (mark b).up_mem

def notch (z : Z) (b i) := Z.frac 2 z + bead b i - J.b.up

def paintBase := t.up - J.b.up - J.b.up

lemma notch_add (z b i) :
    J.notch z b i + J.notch z b (!i) = J.paintBase + z := by

  rw [← Z.nsmul_frac 2 z]
  cases i <;> simp only [notch, paintBase, Z.frac_nsmul, bead, Bool.not_false, Bool.not_true,
    Bool.false_eq_true, ↓reduceIte] <;> abel

lemma notch_guard {z} (hz : pr z ∈ J.paint) (b i) : J.Buoy (pr (J.notch z b i)) := by
  have d : J.paintN * 2 ∣ J.mainN := ⟨2*J.d^2,by unfold paintN mainN; ring⟩
  simp only [notch,sub_eq_add_neg,map_add,map_neg,pr_up]
  exact J.b_buoy.neg.add_left (J.main.add_mem (E.level_mono d (E.frac_level hz))
    (main_of_grid (grid_mono ((dvd_mul_left ..).trans d) (bead_grid ..))))

lemma notch_height (z b i) :
    E.height (pr (J.notch z b i)) = E.height (pr z) / 4 := by
  rw [notch,sub_eq_add_neg,map_add,map_add,map_neg,pr_up,E.height_add_tors _ J.b_tors.neg,
    E.height_add_tors _ (torsion_of_grid (bead_grid ..))]
  rw [← Z.nsmul_frac 2 z,Z.frac_nsmul,map_nsmul,two_nsmul,E.height_quad.dbl]
  ring

lemma notch_tors (b i) : IsOfFinAddOrder (pr (J.notch 0 b i)) := by
  simp only [notch,map_zero,zero_add,sub_eq_add_neg,map_add,map_neg,pr_up]
  exact (torsion_of_grid (bead_grid ..)).add J.b_tors.neg

def dab (z b x) :=
  E.T.psi (J.notch z b false) x * E.T.psi (J.notch z b true) x

lemma dab_sec (z b) : E.T.Sec 2 (J.paintBase+z) (J.dab z b) :=

  ((E.T.sec_psi _).mul (E.T.sec_psi _)).adjust rfl (J.notch_add z b false)

lemma dab_quote {z x} (hz : pr z ∈ J.paint) (b) (hx : pr x ∈ grid J.mainN) :
    J.Quote 2 (E.height (pr z)/2) (J.dab z b x) := by
  have e (i) := (J.notch_guard hz b i).quote_at hx
  simp only [notch_height] at e
  rw [show E.height (pr z)/2 = E.height (pr z)/4 + E.height (pr z)/4 by ring]
  exact (e false).mul (e true)

lemma dab_inv (b) {x} (hx : pr x ∈ grid J.mainN) :
    J.Quote 4 0 (J.dab 0 b x)⁻¹ := by
  have e (i) := (J.notch_guard J.paint_zero b i).inv_at (J.notch_tors ..) hx
  simpa only [dab,mul_inv,add_zero] using (e false).mul (e true)

lemma dab_cover (x) : J.dab 0 false x ≠ 0 ∨ J.dab 0 true x ≠ 0 := by
  suffices ∀ i j : Bool, pr (bead false i) ≠ pr (bead true j) by
    suffices ∀ i j : Bool, E.T.psi (J.notch 0 false i) x ≠ 0 ∨ E.T.psi (J.notch 0 true j) x ≠ 0 by
      simp only [dab,mul_ne_zero_iff]
      rw [and_or_right,or_and_left,or_and_left]
      exact ⟨⟨this ..,this ..⟩,⟨this ..,this ..⟩⟩
    intro i j
    simp only [ne_eq,Theta.psi_eq_zero]

    by_contra! h
    have e := add_left_cancel (h.1.trans h.2.symm)
    exact this i j (by simpa [notch] using e)
  have un : u.val ≠ 0 := fun h ↦ u_ne (Subtype.ext h)
  have tu : t.val ≠ u.val := fun h ↦ apart (Subtype.ext h)
  rintro (_|_) (_|_) <;> simp [bead, mark, un.symm, tu, eq_comm (a := (0:Pt)), sub_eq_zero]

  simpa [eq_sub_iff_add_eq] using un

namespace Palette

variable {J} (P : J.Palette)

lemma paint_mul_dvd : J.paintN * P.m ∣ J.mainN := by
  refine dvd_trans (mul_dvd_mul_left _ (mul_dvd_mul_left 2 P.dvd)) ?_
  exact ⟨2*J.d,by unfold paintN mainN; ring⟩

lemma m_dvd : P.m ∣ J.mainN := dvd_of_mul_left_dvd P.paint_mul_dvd

def input (q : P.Word) (x : Grid J.d) := x.up + q.val.up

lemma input_mem (q : P.Word) (x) : pr (P.input q x) ∈ grid J.mainN := by
  rw [input,map_add]
  exact (grid _).add_mem (grid_mono J.d_dvd x.up_mem) (grid_mono P.m_dvd q.val.up_mem)

def letter (z b q x) :=
  J.read (J.dab z b (P.input q x) / J.dab 0 false (P.input q x))

lemma incl_letter {z} (hz : pr z ∈ J.paint) (b q x) :
    J.incl (P.letter z b q x) = J.dab z b (P.input q x) / J.dab 0 false (P.input q x) :=
  J.incl_read (J.S.div_mem (J.dab_quote hz _ (P.input_mem ..)).mem
    (J.dab_quote J.paint_zero _ (P.input_mem ..)).mem)

lemma letter_quote {z} (hz : pr z ∈ J.paint) (b q x) :
    J.Quote 6 (E.height (pr z)/2) (J.incl (P.letter z b q x)) := by
  rw [P.incl_letter hz]
  exact (J.dab_quote hz b (P.input_mem ..)).div (J.dab_inv _ (P.input_mem ..))

lemma letter_stamp {z} (hz : pr z ∈ J.paint) (b q x) :
    J.Stamp (E.height (pr z)/2) (P.letter z b q x) :=
  (P.letter_quote hz ..).stamp

lemma letter_zero (q x) : P.letter 0 false q x = 1 := by
  apply J.incl.injective
  rw [P.incl_letter J.paint_zero,div_self (J.dab_quote J.paint_zero _ (P.input_mem ..)).ne,
    map_one]

def dye (z b) (q : P.Word) (x) :=
  J.dab z b (x + q.val.up) * phase ((2:ℤ) • q.val.up) x

def tagBase (q : P.Word) :=
  J.paintBase + (2:ℤ) • q.val.up

lemma dye_sec (z b q) : E.T.Sec 2 (P.tagBase q + z) (P.dye z b q) :=
  ((J.dab_sec z b).translate q.val.up).adjust rfl (add_right_comm ..)

lemma dye_zero_sec (b q) : E.T.Sec 2 (P.tagBase q) (P.dye 0 b q) :=
  (P.dye_sec ..).adjust rfl (add_zero _)

lemma dye_cover (q x) : P.dye 0 false q x ≠ 0 ∨ P.dye 0 true q x ≠ 0 := by
  simpa [dye] using J.dab_cover (x + q.val.up)

lemma dye_agree {z} (hz : pr z ∈ J.paint) (b q) (x : Grid J.d) :
    P.dye z b q x.up / P.dye 0 false q x.up = J.incl (P.letter z b q x) := by
  rw [dye,dye,mul_div_mul_right _ _ (phase.ne_zero _ _),P.incl_letter hz]
  rfl

lemma letter_ratio {z} (hz : pr z ∈ J.paint) (b q) :
    J.Ratio 2 z (P.letter z b q) :=
  ratio_of (P.dye_sec ..) (P.dye_zero_sec ..)
    (fun _ ↦ (P.letter_stamp hz ..).ne)
    (fun _ ↦ (P.dye_agree hz ..).symm)

lemma letter_blue (b q x) :
    E.TwoWay ((J.k:ℝ)^100) (J.incl (P.letter 0 b q x)) := by
  rw [Base.twoWay_iff]
  intro w
  have inv : J.Quote 6 (E.height (pr 0) / 2) (J.incl (P.letter 0 b q x))⁻¹ := by
    rw [P.incl_letter J.paint_zero,inv_div]
    exact (J.dab_quote J.paint_zero _ (P.input_mem ..)).div (J.dab_inv _ (P.input_mem ..))
  have c : J.coin w ^ 6 ≤ E.allow w ((J.k:ℝ)^100) :=
    (pow_le_pow_right₀ (J.one_le_coin w) (by decide : 6 ≤ 100)).trans
     ((J.coin_pow _).trans (E.allow_mono w (by mist only [J.k_large])))
  have lo := inv.bound w
  have hi := (P.letter_quote J.paint_zero b q x).bound w
  simp only [map_zero,Base.height_zero,zero_div] at lo hi
  constructor <;> mist +canonProp only [c,lo,hi,inv.ne]

def sign (s : P.Sheet) (q : P.Word) :=
  J.read (Grid.chi P.m q.val s)

lemma incl_sign (s q) :
    J.incl (P.sign s q) = Grid.chi P.m q.val s :=
  J.incl_read (J.chi_mem (P.m_dvd.trans J.main_dvd) _ _)

lemma chi_unit (s : P.Sheet) (q : P.Word) (w : World) :
    w.v (Grid.chi P.m q.val s) = 1 := by
  rw [Grid.chi_def,map_pow,w.v_phase,one_pow]

def eval (z : Z) (s : P.Sheet) (q : P.Word) (x : Grid J.d) :=
  P.sign s q * P.letter z (P.half s) q x

lemma eval_stamp {z} (hz : pr z ∈ J.paint) (s q x) :
    J.Stamp (E.height (pr z)/2) (P.eval z s q x) := by
  refine Quote.stamp (n := 6) ?_
  rw [eval,map_mul]
  exact (P.letter_quote hz ..).mul_left
    (J.quote_unit (J.incl_mem _) fun w ↦ by rw [P.incl_sign,P.chi_unit])

def coeff (s : P.Sheet) (q : P.Word) : J.K := (P.sign s q)⁻¹ / P.count

lemma coeff_ht (s q) :
    ht (P.coeff s q) ≤ (P.m:ℝ)^2 := by
  have c : (0 : Divisor J.K).Cost (P.sign s q) := by
    intro v
    simp [← J.world_v, P.incl_sign]
  have h := c.ht_le le_rfl
  simp only [Divisor.deg_zero] at h

  refine (ht_div_le ..).trans ?_
  rw [ht_inv,ht_natCast,←Nat.cast_pow,←P.twice_count]
  push_cast
  have cp : (0:ℝ) < P.count := by exact_mod_cast NeZero.pos _
  linarith [Real.log_le_sub_one_of_pos cp]

lemma extract [DecidableEq P.Word] (z b q r x) :
    (∑ s : P.Half b, P.coeff s.val q * P.eval z s.val r x) =
      if q = r then P.letter z b q x else 0 := by
  apply J.incl.injective
  rw [map_sum]
  have e (s : P.Half b) :
      J.incl (P.coeff s.val q * P.eval z s.val r x) =
      Grid.chi P.m (r.val - q.val) s.val * (J.incl (P.letter z b r x) / P.count) := by
    rw [eval,s.prop,coeff,map_mul,map_div₀,map_inv₀,map_natCast,map_mul,
      P.incl_sign,P.incl_sign,Bichar.sub_left]
    ring
  simp_rw [e]
  rw [←Finset.sum_mul,P.orthogonality]
  split
  · subst r
    rw [mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne _)]
  · rw [zero_mul,map_zero]

end Palette
end OAI.NumberTheory.RankCircuits.EC.Job
