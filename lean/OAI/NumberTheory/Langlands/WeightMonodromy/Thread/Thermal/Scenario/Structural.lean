module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario.Wit

/-! # Structural witnesses -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

namespace Scenario

variable (a : T.Scenario)

/-- Width at both ends. -/
def band (J : ℝ) (i : Index) :=
  (a.p i).width (a.τ i) (ends (i.s * J) i.sites)

/-- Asymptotic width property. -/
def Clear : Prop :=
  ∀ J : ℝ, 0 ≤ J → Tendsto (fun i => a.band J i / i.s) omega.f (𝓝 J)

def fee (i : Index) :=
  (a.p i).width (a.τ i) i.sites * Real.log 2

lemma fee_nonneg (i : Index) : 0 ≤ a.fee i :=
  mul_nonneg ((a.law i).width_nonneg _) (Real.log_nonneg (by norm_num))

variable {x : T.Raw A} {y : T.Raw B}

lemma of_fee (hc : a.Clear) (f : Mor A.obj B.obj)
    (h : ∀ᶠ i in omega.f, a.Pair x i (f.wireOver K i.n) y (a.fee i)) :
    a.Wit x f y := by
  have e (i) : a.band 0 i = (a.p i).width (a.τ i) i.sites := by
    simp [band,ends, show pt 0 0 = 0 from rfl]
  refine ⟨fun i => a.fee i / i.s, ?_, ?_⟩
  · simpa only [fee,mul_div_right_comm _ (Real.log 2),zero_mul,e]
      using (hc 0 le_rfl).mul_const (Real.log 2)
  · simpa only [mul_div_cancel₀ _ (Index.s_pos _).ne']

lemma wi_equiv (e : A.Iso B) (t : ∀ n, A.Raw n ≃ B.Raw n)
    (ht : e.hom.Tracks (fun n => t n)) (ht' : e.inv.Tracks (fun n => (t n).symm))
    (h : ∀ᶠ i in omega.f, send (wire K (t i.n)) (a.dn x i) = a.dn y i ∧
      send (wire K (t i.n)) (a.up x i) = a.up y i) :
    a.Wi x e y := by
  apply a.wi_of_send
  filter_upwards [h,over_track K ht, over_track K ht'] with i hi ha hb
  rw [ha,hb,wire_symm,transpose_transpose]
  exact hi

lemma mul_one (x : T.Raw A) : a.Wi (x.mul 0) (.mulOne _) x :=
  a.wi_equiv _ _ (Mor.Tracks.tRUnit A.obj) (Mor.Tracks.tRUnit_inv A.obj)
    (Eventually.of_forall fun i => ⟨send_mul_one (a.dn x i), send_mul_one (a.up x i)⟩)

lemma one_mul (x : T.Raw A) : a.Wi (Raw.mul 0 x) (.oneMul _) x :=
  a.wi_equiv _ _ (Mor.Tracks.tLUnit A.obj) (Mor.Tracks.tLUnit_inv A.obj)
    (Eventually.of_forall fun i => ⟨send_one_mul (a.dn x i), send_one_mul (a.up x i)⟩)

lemma comm (x : T.Raw A) (y : T.Raw B) :
    a.Wi (x.mul y) (.mulComm ..) (y.mul x) :=
  a.wi_equiv _ _ (Mor.Tracks.tBraid A.obj B.obj) (Mor.Tracks.tBraid_inv A.obj B.obj)
    (Eventually.of_forall fun i =>
      ⟨send_comm (a.dn x i) (a.dn y i), send_comm (a.up x i) (a.up y i)⟩)

lemma assoc (x : T.Raw A) (y : T.Raw B) (z : T.Raw D) :
    a.Wi ((x.mul y).mul z) (.mulAssoc ..) (x.mul (y.mul z)) :=
  a.wi_equiv _ _ (Mor.Tracks.tAssoc A.obj B.obj D.obj)
    (Mor.Tracks.tAssoc_inv A.obj B.obj D.obj)
    (Eventually.of_forall fun i =>
      ⟨send_assoc (a.dn x i) (a.dn y i) (a.dn z i), send_assoc (a.up x i) (a.up y i) (a.up z i)⟩)

lemma mul_origin (A B : Row Wires) :
    a.Wi ((0 : T.Raw A).mul (0 : T.Raw B)) (.refl _) 0 :=
  a.wi_refl (Eventually.of_forall fun i => by
    have e := outer_label (K := K) (I := A.Raw i.n) (J := B.Raw i.n) 0
    exact ⟨e,e⟩)

lemma shift_zero (x : T.Raw A) :
    a.Wi (x.shift 0) (.refl _) x :=
  a.wi_refl (Eventually.of_forall fun _ => by simp [dn,up,Raw.shift])

lemma shift_shift (x : T.Raw A) (s t : ℝ) :
    a.Wi ((x.shift s).shift t) (.refl _) (x.shift (s+t)) :=
  a.wi_refl (Eventually.of_forall fun _ => by
    simp [dn,up,Raw.shift,Sheet.shift_shift,mul_add,add_comm])

set_option backward.isDefEq.respectTransparency.types false in
lemma mul_shift (x : T.Raw A) (y : T.Raw B) (s t : ℝ) :
    a.Wi ((x.shift s).mul (y.shift t)) (.refl _) ((x.mul y).shift (s+t)) :=
  a.wi_refl (Eventually.of_forall fun _ => by
    simp [dn,up,Raw.shift, Raw.mul,Sheet.zipWith_shift_left,
      Sheet.zipWith_shift_right, Sheet.shift_shift,mul_add,add_comm])

variable [SheetAPI]

lemma shift_mono (hx : x.Supported) {s t : ℝ} (hle : s ≤ t) :
    a.Wit (x.shift s) (aid _) (x.shift t) := by
  apply Wit.free
  filter_upwards [a.support hx,over_aid K A.obj] with i sz e
  rw [e,Pair,transpose_one]
  have h := mul_le_mul_of_nonneg_left hle i.s_pos.le
  constructor
  · exact Link.one ((a.law i).weak_shift sz.1 le_rfl (h.trans (le_add_of_nonneg_right le_rfl)))
  · exact Link.one ((a.law i).weak_shift sz.2 le_rfl
      ((neg_le_neg h).trans (le_add_of_nonneg_right le_rfl)))

section

variable (hx : x.Supported) (hy : y.Supported) (h : A.Same B)
include hx hy

lemma inl : a.Wit x bip.inl (x.sum h y) := by
  apply Wit.free
  filter_upwards [a.support hx,a.support hy,over_inl K A.obj B.obj] with i sx sy e
  rw [e]
  exact ⟨Link.inl (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.1 sy.1,
    Link.fst (J := B.Raw i.n) (a.law i).toLaw ⟨_,i.zero_mem⟩ sx.2 sy.2⟩

lemma fst : a.Wit (x.sum h y) bip.fst x := by
  apply Wit.free
  filter_upwards [a.support hx,a.support hy,over_fst K A.obj B.obj] with i sx sy e
  rw [e,Pair,transpose_transpose]
  exact ⟨Link.fst (J := B.Raw i.n) (a.law i).toLaw ⟨_,i.zero_mem⟩ sx.1 sy.1,
    Link.inl (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.2 sy.2⟩

lemma inr : a.Wit y bip.inr (x.sum h y) := by
  apply Wit.free
  filter_upwards [a.support hx,a.support hy,over_inr K A.obj B.obj] with i sx sy e
  rw [e]
  exact ⟨Link.inr (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.1 sy.1,
    Link.snd (a.law i).toLaw ⟨_,i.zero_mem⟩ sx.2 sy.2⟩

lemma snd : a.Wit (x.sum h y) bip.snd y := by
  apply Wit.free
  filter_upwards [a.support hx,a.support hy,over_snd K A.obj B.obj] with i sx sy e
  rw [e,Pair,transpose_transpose]
  exact ⟨Link.snd (a.law i).toLaw ⟨_,i.zero_mem⟩ sx.1 sy.1,
    Link.inr (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.2 sy.2⟩

end

lemma diag (hc : a.Clear) (hx : x.Supported) :
    a.Wit x (bip.inl + bip.inr) (x.sum .rfl x) := by
  apply a.of_fee hc
  filter_upwards [a.support hx, over_diag K A.obj] with i sx e
  rw [e]
  exact ⟨(Link.diag (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.1).mono (a.fee_nonneg i),
    Link.codiag (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.2⟩

lemma codiag (hc : a.Clear) (hx : x.Supported) :
    a.Wit (x.sum .rfl x) (bip.fst + bip.snd) x := by
  apply a.of_fee hc
  filter_upwards [a.support hx, over_codiag K A.obj] with i sx e
  rw [e,Pair,transpose_transpose]
  exact ⟨Link.codiag (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.1,
    (Link.diag (a.law i).toLaw (a.side i) ⟨_,i.zero_mem⟩ sx.2).mono (a.fee_nonneg i)⟩


/-- Small tag at an endpoint. -/
def Subtag {I J : Type} (i : Index) (z : Sheet Space (I ⊕ J → K))
    (x : Sheet Space (I → K)) (y : Sheet Space (J → K)) : Prop :=
  ∃ s, s.Nonempty ∧ s ⊆ i.sites ∧ x.support ⊆ s ∧ y.support ⊆ s ∧ z = forkSum s x y

omit [SheetAPI] in
lemma Subtag.support {I J : Type} {i : Index} {z : Sheet Space (I ⊕ J → K)}
    {x : Sheet Space (I → K)} {y : Sheet Space (J → K)}
    (h : Subtag i z x y) : z.support ⊆ i.sites := by
  obtain ⟨s,hs,h,hx,hy,rfl⟩ := h
  exact (support_forkSum hs hx hy).trans h

lemma retag {I J : Type} {i : Index} {z : Sheet Space (I ⊕ J → K)}
    {x : Sheet Space (I → K)} {y : Sheet Space (J → K)}
    (h : Subtag i z x y) :
    (a.p i).Weak i.sites (forkSum i.sites x y) z (a.fee i) ∧
    (a.p i).Weak i.sites z (forkSum i.sites x y) (a.fee i) := by
  obtain ⟨s,hs,h,hx,hy,rfl⟩ := h
  obtain ⟨le,ge⟩ := (a.law i).weak_retag (a.side i) hs h
    (x := x.map fun v => Sum.elim v (0 : J → K))
    (y := y.map fun v => Sum.elim (0 : I → K) v) (by simpa) (by simpa)
  exact ⟨ge,le.mono (a.fee_nonneg i)⟩

lemma wi_retag (hc : a.Clear) (h : A.Same B) (z : T.Raw h.sum)
    (hz : ∀ᶠ i : Index in omega.f,
      Subtag i (I := A.Raw i.n) (J := B.Raw i.n) (a.dn z i) (a.dn x i) (a.dn y i) ∧
      Subtag i (I := A.Raw i.n) (J := B.Raw i.n) (a.up z i) (a.up x i) (a.up y i)) :
    a.Wi (x.sum h y) (.refl _) z := by
  constructor
  · apply a.of_fee hc (aid _)
    filter_upwards [hz,over_aid K h.sum.obj] with i hi e
    rw [e,Pair,transpose_one]
    exact ⟨Link.one (a.retag hi.1).1, Link.one (a.retag hi.2).2⟩
  · apply a.of_fee hc (aid _)
    filter_upwards [hz,over_aid K h.sum.obj] with i hi e
    rw [e,Pair,transpose_one]
    exact ⟨Link.one (a.retag hi.1).2, Link.one (a.retag hi.2).1⟩

set_option backward.isDefEq.respectTransparency.types false in
omit [SheetAPI] in
lemma subtag_single (i : Index) {I J α β : Type} [Countable α] [Countable β]
    (v : α → I → K) (w : β → J → K) (g : α → ℝ) (f : β → ℝ) :
    Subtag i
      (.mk (.single 0 (Sum.elim g f))
        (Sum.elim (fun j => Sum.elim (v j) 0) (fun j => Sum.elim (0 : I → K) (w j))))
      (.mk (.single 0 g) v) (.mk (.single 0 f) w) := by
  let h := Finset.mem_singleton_self (0 : Space)
  refine ⟨{0},⟨_,h⟩,Finset.singleton_subset_iff.mpr i.zero_mem,
    Sheet.support_single h, Sheet.support_single h, ?_⟩
  rw [forkSum,Sheet.map_mk,Sheet.map_mk,Sheet.fork_mk ⟨_,h⟩ (Sheet.support_single h)
    (Sheet.support_single h)]
  apply Sheet.reindex (.refl _)
  · rintro _ (_|_) (_|_) <;> simp
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> rfl

omit [SheetAPI] in
lemma subtag_label (i : Index) (I J : Type) [Finite I] [Finite J] :
    Subtag (K := K) i (label 0 id) (label 0 (id : I → I)) (label 0 (id : J → J)) := by
  unfold label
  convert subtag_single i _ _ _ _ using 2
  · congr 1
    exact funext (by rintro (_|_) <;> rfl)
  · funext a b
    cases a <;> cases b <;> simp

lemma wi_sum_origin (hc : a.Clear) (h : A.Same B) :
    a.Wi (Raw.sum h 0 0) (.refl _) 0 :=
  a.wi_retag hc h _ (Eventually.of_forall fun i =>
    let t := subtag_label (K := K) i (A.Raw i.n) (B.Raw i.n)
    ⟨t,t⟩)

end Scenario
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
