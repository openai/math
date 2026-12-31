module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.Anchor.Interpolate

/-!
# Descent through larger words and frame identities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gram

open Filter Set MeasureTheory

namespace Anchor

variable {A Z : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [One Z]
variable {q : Z → A} {d : ℕ} [NeZero d] {D : Data A}

variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  (c : Anchor q d D)

/-- A property forced on all clouds in a probe experiment. This form
survives transfer to larger words without having to identify composite
label pulls. -/
def Forced (_c : Anchor q d D) (p : I → A)
    (P : D.W I → (I → V d) → Prop) : Prop :=
  ∀ᵐ w ∂(D.law _), ∀ v : I → V d, stamp v = D.receipt p w → P w v

theorem Forced.pull {c : Anchor q d D} {p : I → A} {P}
    (h : c.Forced p P) (e : I ↪ J) {p' : J → A} (hp : Test q p') (he : p' ∘ e = p) :
    c.Forced p' (fun w v => P (D.pull e w) (v ∘ e)) := by
  subst p
  filter_upwards [(c.laws.mp e).quasiMeasurePreserving.ae h, c.laws.restrict e hp] with _ hw hr
  exact fun v hv => hw _ (hr v hv)

theorem forced_cert :
    c.Forced (fun _ => q 1) (fun w v =>
      (c.Cert v ↔ w ∈ c.good) ∧
      (w ∈ c.good → c.gauge v ∘ v = c.center w)) :=
  Eventually.of_forall fun _ _ hv => ⟨c.cert_iff hv, c.gauge_center hv⟩

theorem normalize {a} (ha : Ad q a) :
    c.Forced (joint a (q 1)) (fun w v => w ∈ c.ok →
      c.Cert (v ∘ Sum.inr) ∧ ∀ x, c.Model w a x →
        (c.gauge (v ∘ Sum.inr)) ∘ (v ∘ Sum.inl) = x) := by
  filter_upwards [c.forced_cert.pull .inr (test ha) rfl] with w hw
  intro v hv ho
  refine ⟨(hw v hv).1.mpr ho.2, ?_⟩
  intro x hx
  let y := Sum.elim x (c.center (D.pull .inr w))
  let g := c.gauge (v ∘ Sum.inr)
  have h : stamp (g ∘ v) = stamp y := by
    rw [stamp_rot, hv]; exact Eq.symm hx
  have e := block_determines h (c.center_basis _) Sum.inr ((hw v hv).2 ho.2) rfl
  exact funext fun i => congrFun e (.inl i)

/-- The isometry labels convert partner coordinates to mark coordinates,
on any cloud with certified blocks. -/
def Ratio (R : D.W (Pair d) → OrthoGroup d) : Prop :=
  c.Forced (fun _ => q 1) (fun w v =>
    (w ∈ c.ok → c.Cert (v ∘ Sum.inl) ∧ c.Cert (v ∘ Sum.inr)) ∧
    (c.Cert (v ∘ Sum.inl) → c.Cert (v ∘ Sum.inr) →
      R w * c.gauge (v ∘ Sum.inr) = c.gauge (v ∘ Sum.inl)))

theorem ratio_exists (sel : Selector) : ∃ R, c.Ratio R ∧ Measurable (proj ∘ R) := by
  obtain ⟨g, gm, hg⟩ := c.orientation sel 1
  refine ⟨fun w => (g w)⁻¹, ?_, measurable_proj_inv gm⟩
  unfold Ratio
  rw [show (fun _ : Pair d => q 1) = joint (q 1) (q 1) by funext i; cases i <;> rfl]
  have ht := test (d := d) (ad q 1)
  filter_upwards [hg, c.normalize (ad q 1),
    c.forced_cert.pull .inl ht rfl, c.forced_cert.pull .inr ht rfl] with w hw hn hl hr
  intro v hv
  obtain ⟨el, gl⟩ := hl v hv
  obtain ⟨er, _⟩ := hr v hv
  refine ⟨fun ho => ⟨el.mpr ho.1, er.mpr ho.2⟩, ?_⟩
  intro cl cr
  have ho : w ∈ c.ok := ⟨el.mp cl, er.mp cr⟩
  have e := (hn v hv ho).2 _ (hw ho)
  rw [← gl ho.1] at e
  rw [inv_mul_eq_iff_eq_mul]
  exact block_iso_ext (c.cert_basis cl) (fun i => congrFun e i)

variable {c} {R : D.W (Pair d) → OrthoGroup d}

theorem Ratio.cocycle (h : c.Ratio R) :
    ∀ᵐ w ∂(D.law (Fin d ⊕ Pair d)), D.pull .inl w ∈ c.good → D.pull .inr w ∈ c.ok →
      R (D.pull (.sumMap (.refl _) .inl) w) * R (D.pull .inr w) =
        R (D.pull (.sumMap (.refl _) .inr) w) := by
  have ht := Test.const q 1 (Fin d ⊕ Pair d)
  unfold Ratio at h
  filter_upwards [c.laws.exists_cloud ht, c.forced_cert.pull .inl ht rfl,
    h.pull .inr ht rfl,
    h.pull (.sumMap (.refl _) .inl) ht rfl,
    h.pull (.sumMap (.refl _) .inr) ht rfl] with w ⟨v, hv⟩ hc h23 h12 h13
  intro hl hr
  have c1 := (hc v hv).1.mpr hl
  obtain ⟨c2, c3⟩ := (h23 v hv).1 hr
  have e := (h23 v hv).2 c2 c3
  apply mul_right_cancel (b := c.gauge ((v ∘ Function.Embedding.inr) ∘ Sum.inr))
  rw [mul_assoc, e]
  exact ((h12 v hv).2 c1 c2).trans ((h13 v hv).2 c1 c3).symm

variable {Y : D.W (Pair d) → BasisLabel d A}

omit [Fintype I] [Nonempty I] in
private theorem pad_here {E : Type} [Zero E] (x : I → E) :
    pad .inl x = here x := by
  funext i
  cases i with
  | inl i => exact pad_apply .inl x i
  | inr i =>
    apply pad_zero
    rintro ⟨_, h⟩
    cases h

theorem Fits.self (h : c.Fits Y) {a} (ha : Ad q a) (x) :
    ∀ᵐ w ∂(D.law (Pair d)), w ∈ c.ok →
      D.fee (here (fun _ => a)) (here x) w = ‖combo (Y w) a x‖ ^ 2 ∧
      D.fee (fun _ => a) x (D.pull .inl w) = ‖combo (Y w) a x‖ ^ 2 := by
  have ht : Test q (fun _ : Fin d => a) := fun _ => ha
  rw [← pad_here, ← pad_here]
  filter_upwards [c.laws.pad_fee .inl _ ht x, c.model_stamp ha, h _ ha] with _ he hs hm
  intro ho
  have e := congrFun (hs _ (hm ho)).symm x
  exact ⟨he.trans e, e⟩

private theorem Fits.move (h : c.Fits Y) {a} (ha : Ad q a) (x) :
    c.Forced (joint a (q 1)) (fun w v => w ∈ c.ok →
      c.Cert (v ∘ Sum.inr) ∧
      combo (Y w) a x = c.gauge (v ∘ Sum.inr) (mark v (here x))) := by
  filter_upwards [c.normalize ha, h _ ha] with w hn hm
  intro v hv ho
  obtain ⟨hc, he⟩ := hn v hv ho
  refine ⟨hc, ?_⟩
  change mark (eval a (Y w)) x = _
  rw [← he _ (hm ho), ← pad_here, mark_pad]
  unfold mark
  simp only [map_sum, map_smul]
  rfl

omit [NeZero d] in
private theorem restrict_same (laws : Laws q d D)
    (e : I ↪ J) {p p' : J → A} (hp : Test q p) (hp' : Test q p')
    (he : p ∘ e = p' ∘ e) {x : J → ℤ} (hx : ∀ j ∉ range e, x j = 0) :
    D.fee p x =ᵐ[D.law J] D.fee p' x := by
  have : pad e (x ∘ e) = x := by
    funext j
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      exact pad_apply _ _ _
    · rw [pad_zero _ _ _ hj, hx j hj]
  rw [← this]
  refine (laws.restrict_fee e hp _).trans ?_
  rw [he]
  exact (laws.restrict_fee e hp' _).symm

omit [NeZero d] [Nonempty I] [Nonempty J] in
private theorem mark_sum (v : I ⊕ J → V d) (x y) {r g k : OrthoGroup d} (he : r * k = g) :
    stamp v (Sum.elim x y) =
      ‖g (mark (v ∘ Sum.inl) x) + r (k (mark (v ∘ Sum.inr) y))‖ ^ 2 := by
  change _ = ‖g _ + (r * k) (mark (v ∘ Sum.inr) y)‖ ^ 2
  rw [he, ← map_add, g.norm_map, stamp, mark, Fintype.sum_sum_type]
  rfl

theorem Fits.cross (h : c.Fits Y) (hr : c.Ratio R)
    {a b} (ha : Ad q a) (hb : Ad q b) (x y) :
    ∀ᵐ w ∂(D.law (Pair d ⊕ Pair d)), D.pull .inl w ∈ c.ok → D.pull .inr w ∈ c.ok →
      D.fee (Sum.elim (here (fun _ => a)) (here (fun _ => b))) (Sum.elim (here x) (here y)) w =
        ‖combo (Y (D.pull .inl w)) a x +
          R (D.pull (.sumMap .inr .inr) w) (combo (Y (D.pull .inr w)) b y)‖ ^ 2 := by
  let p : Pair d ⊕ Pair d → A := Sum.elim (joint a (q 1)) (joint b (q 1))
  have ht : Test q p := (test ha).elim (test hb)
  have eq : D.fee (Sum.elim (here (fun _ => a)) (here (fun _ => b)))
        (Sum.elim (here x) (here y)) =ᵐ[D.law _]
        D.fee p (Sum.elim (here x) (here y)) := by
    apply restrict_same c.laws (.sumMap .inl .inl) _ ht
    · funext i; cases i <;> rfl
    · rintro ((i|i)|(i|i)) hi
      · exact (hi ⟨.inl i, rfl⟩).elim
      · rfl
      · exact (hi ⟨.inr i, rfl⟩).elim
      · rfl
    · exact (Test.elim (fun _ => ha) (Test.zero _ _)).elim
        (Test.elim (fun _ => hb) (Test.zero _ _))
  unfold Ratio at hr
  filter_upwards [eq, c.laws.exists_cloud ht,
    (h.move ha x).pull .inl ht rfl, (h.move hb y).pull .inr ht rfl,
    hr.pull (.sumMap .inr .inr) ht (by funext i; cases i <;> rfl)] with w he ⟨v, hv⟩ hx hy hg
  intro ho ho'
  obtain ⟨cx, ex⟩ := hx v hv ho
  obtain ⟨cy, ey⟩ := hy v hv ho'
  rw [he, ex, ey]
  refine (congrFun hv.symm _).trans ?_
  exact mark_sum _ _ _ ((hg v hv).2 cx cy)

end Anchor

theorem frameAPI_of_selector (sel : Selector) : FrameAPI where
  exists_frames h := by
    obtain ⟨c⟩ := h.anchor sel
    obtain ⟨Y, K, hy, ym, kc, yr, yb, yn⟩ := c.fit_exists sel
    obtain ⟨R, hr, rm⟩ := c.ratio_exists sel
    exact ⟨⟨c.good, K, Y, R⟩,
      ⟨c.meas_good, c.pos, rm, ym, kc, yr, yb, yn,
        fun r z => hy.self ⟨r, z, rfl⟩, hr.cocycle,
        fun r r' z z' => hy.cross hr ⟨r, z, rfl⟩ ⟨r', z', rfl⟩⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Gram
