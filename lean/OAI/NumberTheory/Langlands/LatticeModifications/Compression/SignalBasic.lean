module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Catalyst
public import OAI.NumberTheory.Langlands.EN.CanvasBasic

/-!
# The categorical signal

If a chart exists (e.g., covering catalyst and surjective digit), and the
digit has caps [0,T], signal is uniquely specified and attains its formula
in every chart. Also the signal itself has caps.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN Canvas Lab

variable {ι B : Type} [AddCommGroup B] {D : ALab finiteKit} {J : Mark ι B D}
variable {a : Catalyst ι B} {K : ML ι B}
variable {H : Geo finiteKit} {x : State H D.lab} {T : ℝ}
variable {R P : Lab finiteKit} {e : Gate a.C.lab (R.prod (D.lab.prod P))}

namespace Catalyst

lemma IsChart.residue_sub (he : a.IsChart J e) (c c') :
    (e c).1 = (e c').1 ↔ ∃ j : J.J, c - c' = a.q j := by
  rw [he.residue]
  simp only [Subtype.exists, sub_eq_iff_eq_add', exists_prop]

lemma IsChart.digit_sub (he : a.IsChart J e) {c c'} (j : J.J) (hj : c-c' = a.q j) :
    (e c).2.1 - (e c').2.1 = J.digit j := by
  rw [sub_eq_iff_eq_add', sub_eq_iff_eq_add'.mp hj, he.digit]

lemma IsChart.periodic (he : a.IsChart J e)
    (hc : a.Covers K J) {u v} (hu : u ∈ K) (hv : v ∈ K) :
    ((e (a.q u)).1 = (e (a.q v)).1 ∧ (e (a.q u)).2.1 = (e (a.q v)).2.1) ↔
      Cong J.J0 u v := by
  rw [he.residue_q hc hu hv, Cong.iff, Cong.iff]
  by_cases hm : u - v ∈ J.J
  · rw [Mark.mk_mem_J0 hm, ← he.digit_sub _ (hc.sub hu hv).symm, sub_eq_zero, and_iff_right hm]
  · exact iff_of_false (hm ∘ And.left) (fun hh => hm (J.J0_le hh))

variable {y : State H a.C.lab}

omit [AddCommGroup B] in
lemma fills_chart {I : Type*} (hy : push e y = anchor H R T ⊗ₑ x ⊗ₑ 0)
    (c : I → a.C) :
    Fills (tile c y)
      (tile (fun i => (e (c i)).1) (anchor H R T) * tile (fun i => (e (c i)).2.1) x) := by
  rw [tile_gen c e y, hy, tile_tens, tile_tens, ← mul_assoc]
  exact (fills_refl _).plus_right (fills_zero ..)

section

variable [Control H]

omit [AddCommGroup B] in
lemma low_of_chart (hy : push e y = anchor H R T ⊗ₑ x ⊗ₑ 0)
    (cap : Caps D x 0 T) :
    LowAll y 0 := by
  rw [← lowAll_push_iff e, hy]
  exact ((lowAll_anchor _ _ _).mono cap.le).tens (cap.lowAll.tens (lowAll_zero _ _))

lemma coherent (he : a.IsChart J e) (cap : Caps D x 0 T)
    (hy : push e y = anchor H R T ⊗ₑ x ⊗ₑ 0)
    {R' P' : Lab finiteKit} {f : Gate a.C.lab (R'.prod (D.lab.prod P'))}
    (hf : a.IsChart J f) :
    push f y = anchor H R' T ⊗ₑ x ⊗ₑ 0 := by
  let z := push f.symm (anchor H R' T ⊗ₑ x ⊗ₑ 0)
  have hz : push f z = anchor H R' T ⊗ₑ x ⊗ₑ 0 := push_push_symm ..
  suffices y = z by rwa [this]
  refine (fills_chart hy id).ext ?_ (low_of_chart hy cap)
  convert fills_chart hz id using 1
  refine cap.high.tile_fibers (Prod.fst_surjective.comp e.surjective)
    (Prod.fst_surjective.comp f.surjective) ?_ ?_
  · exact fun i j => (he.residue i j).trans (hf.residue i j).symm
  · intro c c' h
    obtain ⟨j,hj⟩ := (he.residue_sub ..).mp h
    exact (he.digit_sub j hj).trans (hf.digit_sub j hj).symm

lemma IsChart.push_signal (he : a.IsChart J e) (cap : Caps D x 0 T) :
    push e (a.signal J T x) = anchor H R T ⊗ₑ x ⊗ₑ 0 := by
  let W (y : State H a.C.lab) :=
    ∀ (R P : Lab finiteKit) (e : Gate a.C.lab (R.prod (D.lab.prod P))), a.IsChart J e →
      push e y = anchor H R T ⊗ₑ x ⊗ₑ 0
  refine Classical.epsilon_spec (p := W) ?_ _ _ e he
  exact ⟨push e.symm (anchor H R T ⊗ₑ x ⊗ₑ 0),
    fun _ _ _ hf => coherent he cap (push_push_symm ..) hf⟩

lemma IsChart.eq_signal_iff (he : a.IsChart J e) (cap : Caps D x 0 T) :
    y = a.signal J T x ↔ push e y = anchor H R T ⊗ₑ x ⊗ₑ 0 := by
  rw [← he.push_signal cap, (push_injective e).eq_iff]

lemma IsChart.tile_signal (he : a.IsChart J e) (cap : Caps D x 0 T)
    {I : Type*} (c : I → a.C) :
    tile c (a.signal J T x) =
      tile (fun i => (e (c i)).1) (anchor H R T) *
      (tile (fun i => (e (c i)).2.1) x * tile (fun i => (e (c i)).2.2) (0 : State H P)) := by
  rw [tile_gen c e, he.push_signal cap, tile_tens, tile_tens]

lemma IsChart.fills_signal (he : a.IsChart J e) (cap : Caps D x 0 T)
    {I : Type*} (c : I → a.C) :
    Fills (tile c (a.signal J T x))
      (tile (fun i => (e (c i)).1) (anchor H R T) * tile (fun i => (e (c i)).2.1) x) :=
  fills_chart (he.push_signal cap) c

lemma caps_of_chart (he : a.IsChart J e) (cap : Caps D x 0 T)
    (hy : push e y = anchor H R T ⊗ₑ x ⊗ₑ 0) :
    Caps a.C y 0 T := by
  have hl := low_of_chart hy cap
  refine ⟨cap.le,hl _ _,?_⟩
  let A := a.C.lab
  let L := A.prod A
  let g := (Shift.reg a.C).gate
  let hot := anchor H A T
  rw [High, ← tile_iff_push]
  change tile (@id L) (hot ⊗ₑ y) = tile g (hot ⊗ₑ y)
  have h (f : Gate L L) : Fills (tile f (hot ⊗ₑ y))
      (tile (fun i => ((f i).1,(e (f i).2).1)) (anchor H (A.prod R) T) *
       tile (fun i => (e (f i).2).2.1) x) := by
    rw [tile_tens, tile_anchor_pair, mul_assoc]
    exact (fills_chart hy _).mul_left _
  refine (h (.refl _)).eq ?_ rfl (valid_tile_iff.mpr ⟨g,fun _ => rfl⟩)
    (((lowAll_anchor _ _ _).mono cap.le).tens hl)
  have surj (f : Gate L L) : Function.Surjective (fun i => ((f i).1,(e (f i).2).1)) :=
    (Function.surjective_id.prodMap (Prod.fst_surjective.comp e.surjective)).comp f.surjective

  have sub {i j : L} (h : i.1 = j.1) : (g i).2 - (g j).2 = i.2 - j.2 := by
    change i.2 + i.1 - (j.2 + j.1) = _
    rw [h, add_sub_add_right_eq_sub]
  convert h g using 1
  refine cap.high.tile_fibers (surj _) (surj g) ?_ ?_
  · intro i j
    simp only [Gate.refl_apply]
    rw [Prod.mk.injEq, Prod.mk.injEq, he.residue_sub, he.residue_sub]
    refine and_congr_right fun h => ?_
    rw [sub h]
  · intro i j h
    have hij := congrArg Prod.fst h
    change i.1 = j.1 at hij
    obtain ⟨u,hu⟩ := (he.residue_sub i.2 j.2).mp (congrArg Prod.snd h)
    exact (he.digit_sub u hu).trans
      (he.digit_sub u ((sub hij).trans hu)).symm

lemma Covers.caps_signal (hc : a.Covers K J) (hv : J.Valid) (cap : Caps D x 0 T) :
    Caps a.C (a.signal J T x) 0 T := by
  obtain ⟨_,_,_,he⟩ := hc.exists_chart hv
  exact caps_of_chart he cap (he.push_signal cap)

end
end Catalyst

variable {y : State H a.C.lab}
variable {D₀ : ALab finiteKit} {J₀ : Mark ι B D₀} {x₀ : State H D₀.lab}

namespace Catalyst

/-- Presentation as signal in some chart. See `IsChart.push_signal`. -/
@[expose] def Presents (a : Catalyst ι B) (y : State H a.C.lab)
    (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Prop :=
  ∃ (R P : Lab finiteKit) (e : Gate a.C.lab (R.prod (D.lab.prod P))),
    a.IsChart J e ∧ push e y = anchor H R T ⊗ₑ x ⊗ₑ 0

lemma Presents.trans (h : a.Presents y J T x) (r : Refines J J₀ T x x₀) :
    a.Presents y J₀ T x₀ := by
  obtain ⟨R,P,e,he,hy⟩ := h
  obtain ⟨S,Q,f,hf,hx⟩ := r.read
  let u := D₀.lab
  let g : Gate (D.lab.prod P) (S.prod (u.prod (Q.prod P))) :=
    (f.prod (.refl _)).trans ((Gate.assoc ..).trans ((Gate.refl _).prod (.assoc ..)))
  let b : Gate a.C.lab ((R.prod S).prod (u.prod (Q.prod P))) :=
    e.trans (((Gate.refl _).prod g).trans (Gate.assoc ..).symm)
  have eq (c) (j : J₀.J) :
      (e (c + a.q j)).2.1 = (e c).2.1 + (show D from J.catalyst.q j) := by
    rw [J.catalyst_q _ (r.le j.property)]
    exact he.digit c ⟨_,r.le j.property⟩

  refine ⟨_,_,b,⟨?_,?_⟩,?_⟩
  · intro c d
    change ((e c).1, (f (e c).2.1).1) = ((e d).1, (f (e d).2.1).1) ↔ _
    erw [Prod.mk.injEq, he.residue_sub, hf.residue_sub]
    constructor
    · rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
      erw [he.digit_sub i hi, J.catalyst_q _ (r.le j.property)] at hj
      have hk : i.val - j.val ∈ J.J0 :=
        Mark.mem_J0.mpr ⟨J.J.sub_mem i.property (r.le j.property),
          (map_sub J.digit i ⟨_,r.le j.property⟩).trans (sub_eq_zero.mpr hj)⟩
      exact ⟨i, by simpa using J₀.J.add_mem (J₀.J0_le (r.period hk)) j.property,
        sub_eq_iff_eq_add'.mp hi⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨⟨j,r.le hj⟩, add_sub_cancel_left ..⟩, ⟨⟨j,hj⟩, sub_eq_iff_eq_add'.mpr (eq d ⟨j,hj⟩)⟩⟩
  · intro c j
    change (f (e _).2.1).2.1 = _
    rw [eq c j]
    exact hf.digit ..
  · unfold b g u
    rw [anchor_prod, push_trans, hy, push_trans, push_prod, push_refl, push_trans, push_prod,
      push_refl, hx, push_trans, push_assoc, push_prod, push_refl, push_assoc, zero_tens_zero,
      push_assoc_symm]

variable [Control H]

lemma Presents.caps (h : a.Presents y J T x) (cap : Caps D x 0 T) :
    Caps a.C y 0 T := by
  obtain ⟨_,_,_,he,hy⟩ := h
  exact caps_of_chart he cap hy

lemma Presents.eq_signal (h : a.Presents y J T x) (cap : Caps D x 0 T) :
    y = a.signal J T x := by
  obtain ⟨_,_,_,he,hy⟩ := h
  exact (he.eq_signal_iff cap).mpr hy

lemma Covers.presents (hc : a.Covers K J) (hv : J.Valid) (cap : Caps D x 0 T) :
    a.Presents (a.signal J T x) J T x := by
  obtain ⟨_,_,_,he⟩ := hc.exists_chart hv
  exact ⟨_,_,_,he,he.push_signal cap⟩

end Catalyst

namespace Refines

lemma presents (r : Refines J J₀ T x x₀) :
    J.catalyst.Presents x J₀ T x₀ :=
  r.read

lemma trans {D' : ALab finiteKit} {J' : Mark ι B D'} {x' : State H D'.lab}
    (r' : Refines J' J T x' x) (r : Refines J J₀ T x x₀) :
    Refines J' J₀ T x' x₀ :=
  ⟨r.le.trans r'.le, r'.period.trans r.period, r'.presents.trans r⟩

lemma refl (hv : J.Valid) (T : ℝ) (x : State H D.lab) : Refines J J T x x := by
  let e := (Gate.prodUnit D.lab).symm.trans (Gate.unitProd _).symm
  refine ⟨le_rfl,le_rfl,_,_,e,⟨?_,?_⟩,?_⟩
  · intro c d
    obtain ⟨j,hj,he⟩ := hv.models.surj (c-d)
    exact iff_of_true rfl ⟨j,hj, sub_eq_iff_eq_add'.mp he.symm⟩
  · intro c j
    rw [J.catalyst_q _ j.property]
    rfl
  · rw [← tile_iff_push, tile_tens, tile_tens, tile_unit, tile_unit, mul_one, one_mul]
    rfl

variable [Control H]

lemma caps (r : Refines J J₀ T x x₀) (cap : Caps D₀ x₀ 0 T) : Caps D x 0 T :=
  r.presents.caps cap

lemma eq_signal (r : Refines J J₀ T x x₀) (cap : Caps D₀ x₀ 0 T) :
    x = J.catalyst.signal J₀ T x₀ :=
  r.presents.eq_signal cap

lemma signal_eq (r : Refines J J₀ T x x₀) (cap : Caps D₀ x₀ 0 T)
    (hv : J.Valid) (hc : a.Covers K J) :
    a.signal J T x = a.signal J₀ T x₀ :=
  ((hc.presents hv (r.caps cap)).trans r).eq_signal cap

lemma of_signal (hv : J.Valid) (hv₀ : J₀.Valid)
    (le : J₀.J ≤ J.J) (period : J.J0 ≤ J₀.J0) (cap : Caps D₀ x₀ 0 T) :
    Refines J J₀ T (J.catalyst.signal J₀ T x₀) x₀ :=
  ⟨le,period,(hv.models.covers period le).presents hv₀ cap⟩

end Refines

section

variable {κ C : Type} [AddCommGroup C]

/-- Adopt a new quotient function on the same label. -/
abbrev Catalyst.change (a : Catalyst ι B) (q : G κ C → a.C) :
    Catalyst κ C :=
  ⟨a.C,q⟩

lemma Catalyst.IsChart.transfer (he : a.IsChart J e)
    {J' : Mark κ C D} {q : G κ C → a.C}
    (f : J.J ≃ J'.J)
    (hq : ∀ j : J.J, q (f j) = a.q j) (hd : ∀ j, J'.digit (f j) = J.digit j) :
    (a.change q).IsChart J' e where
  residue c d := by
    change _ ↔ ∃ j ∈ J'.J, c = d + q j
    conv_lhs => erw [he.residue_sub]
    constructor
    · rintro ⟨j,hj⟩
      rw [← hq, sub_eq_iff_eq_add'] at hj
      exact ⟨_,(f j).property,hj⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨f.symm ⟨i,hi⟩,by rw [← hq,f.apply_symm_apply]; exact add_sub_cancel_left ..⟩
  digit c i := by
    obtain ⟨j,rfl⟩ := f.surjective i
    change (e (c + q (f j))).2.1 = _
    rw [hq, hd]
    exact he.digit ..

lemma Refines.push (r : Refines J J₀ T x x₀)
    (L : V ι ≃ₗ[ℝ] V κ) (b : B ≃+ C) :
    Refines (J.push L b) (J₀.push L b) T x x₀ where
  le := ML.push_mono _ _ r.le
  period := by
    rw [Mark.push_J0, Mark.push_J0]
    exact ML.push_mono _ _ r.period
  read := by
    obtain ⟨R,P,e,he,hx⟩ := r.read
    refine ⟨R,P,e,he.transfer (q := (J.push L b).catalyst.q)
      (J₀.J.moveEquiv L b).toEquiv ?_ (J₀.push_digit L b),hx⟩
    intro j
    have hj := r.le j.property
    change (J.push L b).catalyst.q (move L b j) = _
    rw [Mark.catalyst_q _ _ ((ML.move_mem_push ..).mpr hj), Mark.catalyst_q _ _ hj]
    exact J.push_digit L b ⟨_,hj⟩

end
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
