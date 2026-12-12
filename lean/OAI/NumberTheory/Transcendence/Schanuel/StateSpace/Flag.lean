module

public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Shear
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Grading

/-!
# Grading and triangular gates (§D)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof

open CAT Circuit Filter
open scoped unitInterval NNReal Topology

open Equiv

attribute [local instance] proveReading proveDefectLaw proveControlLaw proveSplitLaw proveGradeLaw

/-!
When grading after two different gates whose discrepancy respects the first coordinate,
we can forget the discrepancy provided it is free after raising.
-/

section
variable {A : StateSpace} {X Q K Y R L T : Type}

lemma grade_eq_of_raise (x y : A (Q × K)) (s : ℝ≥0) (h : raise s x = raise s y) :
    grade x = grade y := by
  apply dist_eq_zero.mp
  rw [← raise_isometry s (grade_product x) (grade_product y), ← grade_raise, ← grade_raise, h, dist_self]

/-- Flow to a statistic makes the statistic hotter (for control purposes). -/
lemma send_wave [Alphabet T] {l : ℝ} {x : A X} (hx : Lower l x) (π : X → Q)
    (s : ℝ≥0) (g : Q → Perm T) :
    Free (wave π s x ⊠ A.anchor T (l+s)) (byKey (g ∘ π)) := by
  have h := (free (hx (g ∘ π))).wave (Prod.map π id) s (byKey g) fun _ => rfl
  rwa [wave_prod, wave_id, shift_anchor] at h

def Responds (e : X ≃ Q × K) (d : Y ≃ R × L) (x : A X)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L) : Prop :=
  gradeQuotient d (run f x) = run g (gradeQuotient e x) ∧ gradeKernel d (run f x) = run h (gradeKernel e x)

lemma correct [Alphabet T] [AddCommGroup T]
    (e : X ≃ Q × K) (d : Y ≃ R × L)
    (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    {l u : ℝ} {x : A X} (hx : Lower l x) (lu : l ≤ u)
    (b : T → Perm X) (add : ∀ r t p, b (r+t) p = b r (b t p))
    (stable : ∀ t p, (e (b t p)).1 = (e p).1)
    (upper : Free (A.anchor T u ⊠ x) (byKey b))
    (α : Q → T)
    (k : ∀ q k, d (f (b (α q) (e.symm (q,k)))) = (g q, h k)) :
    Responds e d x f g h := by
  let π p := (e p).1
  let a := f.trans d
  let c := e.trans (prodCongr g h)
  let m := c.trans a.symm
  have am p : a (m p) = c p := a.apply_symm_apply _
  have m_eq p : m p = b (α (π p)) p := by
    obtain ⟨⟨q,r⟩,rfl⟩ := e.symm.surjective p
    apply a.injective
    rw [am]
    simp [π, c, a, k]
  have cp p : (c p).1 = g (π p) := rfl
  have ap p : (a p).1 = g (π p) := by
    obtain ⟨p,rfl⟩ := m.surjective p
    rw [am, cp, m_eq]
    exact congrArg g (stable _ _).symm
  let s : ℝ≥0 := ⟨u-l, sub_nonneg.mpr lu⟩
  have free_m : Free (wave π s x) m := by
    apply echo (A.anchor T u) (fun p => α (π p)) b _ _ add
      (fun t p => congrArg α (stable t p)) m_eq
    · have hs : l+s = u := add_sub_cancel l u
      have send := send_wave hx π s (fun q => Equiv.subRight (α q))
      rw [hs] at send
      exact send
    · rw [← wave_right]
      apply upper.wave _ _ (Equiv.refl Q) fun p => stable p.1 p.2
  have eq : grade (run a x) = grade (run c x) := by
    apply grade_eq_of_raise _ _ s
    have ac := run_target free_m.eq c a fun p => (am p).symm
    rw [run_wave _ _ _ cp, run_wave _ _ _ ap] at ac
    exact ac.symm
  rw [run_trans f d, run_trans e (prodCongr g h),
      grade_run, grade_pack e, run_prod] at eq
  exact grade_agrees _ _ _ _ eq

variable [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
  {e : X ≃ Q × K} (he : GoodChart e)

def slide (he : GoodChart e) (k : K) : Perm X :=
  Equiv.addRight (he.incl k)

lemma slide_add (r t : K) (p : X) :
    slide he (r+t) p = slide he r (slide he t p) := by
  simp [slide, add_assoc, add_comm (he.incl r)]

lemma slide_stable (t : K) (p : X) :
    (e (slide he t p)).1 = (e p).1 := by
  simp [slide, he.add]

lemma slide_symm (t : K) (q : Q) (k : K) :
    slide he t (e.symm (q,k)) = e.symm (q,k+t) :=
  he.add_symm q k t

lemma slide_upper [Alphabet K] {u : ℝ} {x : A X} (hx : Upper u x) :
    Free (A.anchor K u ⊠ x) (byKey (slide he)) := by
  apply (free (hx he.incl)).inv.same
  intro; rfl

include he in
lemma sections (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : Triangular d e f.symm g.symm h.symm)
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    Responds e d x f g h := by
  obtain ⟨α,k⟩ := H
  have := (alphabets (run e x)).2
  apply correct e d f g h hx.lower hx.ordered (slide he)
    (slide_add he) (slide_stable he) (slide_upper he hx.upper)
    (fun q => α (g q))
  intro q r
  rw [slide_symm]
  apply d.symm.injective
  apply f.symm.injective
  apply e.injective
  simp [k]

end

lemma ok_gradeQuotient_section {A : StateSpace} {X Q K Y R L : Type}
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : Triangular d e f.symm g.symm h.symm)
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    gradeQuotient d (run f x) = run g (gradeQuotient e x) :=
  (sections he d f g h H hx).1

lemma ok_gradeKernel_section {A : StateSpace} {X Q K Y R L : Type}
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    (d : Y ≃ R × L) (f : X ≃ Y) (g : Q ≃ R) (h : K ≃ L)
    (H : Triangular d e f.symm g.symm h.symm)
    {x : A X} {l u : ℝ} (hx : Caps l u x) :
    gradeKernel d (run f x) = run h (gradeKernel e x) :=
  (sections he d f g h H hx).2

section

variable {A : StateSpace} {X Q K Y R L : Type}
  [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]

def Accepted (e : X ≃ Q × K) (d : Y ≃ R × L)
    (x : A X) (y : A Y) (f : X → Y) (g : Q → R) (h : K → L) : Prop :=
  Responds (zipChart e d) (zipChart e d) (x ⊠ y) (shear f) (shear g) (shear h)

variable {e : X ≃ Q × K} {d : Y ≃ R × L} {x : A X} {y : A Y}
  {f : X → Y} {g : Q → R} {h : K → L}

lemma accept_exact (k : ∀ q t r s,
    d (d.symm (r,s) - f (e.symm (q,t))) = (r - g q, s - h t)) :
    Accepted e d x y f g h := by
  apply pair_run
  intro qr ts
  simp [k]

lemma accept (hd : GoodChart d) (H : Triangular e d f g h)
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    Accepted e d x y f g h := by
  obtain ⟨a,k⟩ := H
  obtain ⟨c,sub⟩ := hd.sub
  have := (alphabets (run d y)).2
  let b (t : L) := (Equiv.refl X).prodCongr (slide hd t)
  let α (p : Q × R) := a p.1 - c p.2 (g p.1)
  refine correct _ _ _ _ _ (hx.pack hy.lower) hy.ordered b ?_ ?_ ?_ α ?_
  · intro r t p; exact Prod.ext rfl (slide_add hd r t p.2)
  · intro t p; simp [b, slide_stable]
  · apply ((slide_upper hd hy.upper).pad x).via
    · route_state
    · intro; rfl
  · rintro ⟨q,r⟩ ⟨t,s⟩
    have k' : f (e.symm (q,t)) = d.symm (g q, h t + a q) := by
      apply d.injective
      simp [k]
    simp [b, α, slide_symm, k', sub]
    abel

lemma Accepted.disp (H : Accepted e d x y f g h) :
    displacement g (gradeQuotient e x) (gradeQuotient d y) ^ 2 +
    displacement h (gradeKernel e x) (gradeKernel d y) ^ 2 ≤ displacement f x y ^ 2 := by
  have hh := dist_grade (zipChart e d) (run (shear f) (x ⊠ y)) (x ⊠ y)
  rw [H.1, H.2, gradeQuotient_zip, gradeKernel_zip] at hh
  exact hh

lemma Accepted.zero (H : Accepted e d x y f g h) (hz : Free (x ⊠ y) (shear f)) :
    Free (gradeQuotient e x ⊠ gradeQuotient d y) (shear g) ∧
    Free (gradeKernel e x ⊠ gradeKernel d y) (shear h) := by
  obtain ⟨q,k⟩ := H
  rw [hz.eq, gradeQuotient_zip] at q
  rw [hz.eq, gradeKernel_zip] at k
  exact ⟨q.symm, k.symm⟩

lemma Accepted.cost (H : Accepted e d x y f g h) :
    defect g (gradeQuotient e x) (gradeQuotient d y) +
    defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y := by
  have hg := entropy_grade (zipChart e d) (run (shear f) (x ⊠ y)) Prod.snd Prod.snd
  rw [H.1, H.2, gradeQuotient_zip, gradeKernel_zip, entropy_run, entropy_run, entropy_run] at hg
  unfold defect
  rw [add_add_add_comm, grade_length]
  refine add_le_add (hg.trans_eq ?_) le_rfl
  exact entropy_congr _ (fun _ _ hz => d.injective hz) (fun _ _ hz => congrArg d hz)

lemma accept_outQ (e : X ≃ Q × K) (x : A X) (y : A Y) (g : Q → Y) :
    Accepted e (allQ Y) x y (fun p => g (e p).1) g (fun _ => 0) := by
  apply accept_exact
  intros; simp

lemma accept_inK (hd : GoodChart d) (x : A X) (y : A Y) (h : X → L) :
    Accepted (allK X) d x y (fun p => d.symm (0,h p)) (fun _ => 0) h := by
  apply accept_exact
  intro _ t r s
  rw [allK_symm_apply, sub_zero, sub_eq_add_neg, ← hd.incl_apply, ← map_neg hd.incl,
    hd.incl_apply, hd.add_symm, d.apply_symm_apply, sub_eq_add_neg]

lemma accept_inQ (hd : GoodChart d) {l u : ℝ} (hx : Lower l x) (hy : Caps l u y)
    (f : X → Y) (g : X → R) (k : ∀ p, (d (f p)).1 = g p) :
    Accepted (allQ X) d x y f g (fun _ => 0) := by
  refine accept hd ⟨fun p => (d (f p)).2, fun p _ => ?_⟩ hx hy
  rw [allQ_symm_apply, zero_add]
  exact Prod.ext (k p) rfl

lemma accept_outK (e : X ≃ Q × K) {l u : ℝ} (hx : Lower l x) (hy : Caps l u y)
    (f : X → Y) (h : K → Y) (a : Q → Y) (k : ∀ q t, f (e.symm (q,t)) = h t + a q) :
    Accepted e (allK Y) x y f (fun _ => 0) h :=
  accept GoodChart.allK ⟨a, fun q t => Prod.ext rfl (k q t)⟩ hx hy

end

lemma ok_defect_grade {A : StateSpace} {X Q K Y R L : Type} [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
    {e : X ≃ Q × K} {d : Y ≃ R × L}
    {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
    (H : Triangular e d f g h) {x : A X} {y : A Y}
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    defect g (gradeQuotient e x) (gradeQuotient d y) +
    defect h (gradeKernel e x) (gradeKernel d y) ≤ defect f x y :=
  (accept hd H hx hy).cost

lemma ok_displacement_grade {A : StateSpace} {X Q K Y R L : Type}
    [AddCommGroup Y] [AddCommGroup R] [AddCommGroup L]
    {e : X ≃ Q × K} {d : Y ≃ R × L}
    {f : X → Y} {g : Q → R} {h : K → L} (hd : GoodChart d)
    (H : Triangular e d f g h) {x : A X} {y : A Y}
    {l u : ℝ} (hx : Lower l x) (hy : Caps l u y) :
    displacement g (gradeQuotient e x) (gradeQuotient d y) ^ 2 +
    displacement h (gradeKernel e x) (gradeKernel d y) ^ 2 ≤ displacement f x y ^ 2 :=
  (accept hd H hx hy).disp

lemma ok_defect_gradeQuotient_out {A : StateSpace} {X Q K Y : Type} [AddCommGroup Y]
    (e : X ≃ Q × K) (x : A X) (y : A Y) (f : Q → Y) :
    defect f (gradeQuotient e x) y ≤ defect (fun p => f (e p).1) x y := by
  simpa only [defect_zero, add_zero, gradeQuotient_allQ] using (accept_outQ e x y f).cost

lemma ok_defect_gradeKernel_in {A : StateSpace} {X Q K Y : Type} [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y]
    {e : Y ≃ Q × K} (he : GoodChart e)
    (x : A X) (y : A Y) (f : X → K) :
    defect f x (gradeKernel e y) ≤ defect (fun p => e.symm (0, f p)) x y := by
  simpa only [defect_zero, zero_add, gradeKernel_allK] using (accept_inK he x y f).cost

lemma ok_defect_gradeQuotient_in {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    {l u : ℝ} {x : A X} (hx : Caps l u x) :
    defect (fun p => (e p).1) x (gradeQuotient e x) ≤ D x x := by
  have H := (accept_inQ he hx.lower hx id (fun p => (e p).1) (fun _ => rfl)).cost
  rw [defect_zero, add_zero, gradeQuotient_allQ] at H
  exact H

lemma ok_defect_gradeKernel_out {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {e : X ≃ Q × K} (he : GoodChart e)
    {l u : ℝ} {x : A X} (hx : Caps l u x) :
    defect (fun k => e.symm (0, k)) (gradeKernel e x) x ≤ D x x := by
  have H := (accept_outK e hx.lower hx id (fun k => e.symm (0,k)) (fun q => e.symm (q,0))
    (fun q k => (he.split q k).trans (add_comm ..))).cost
  rw [defect_zero, zero_add, gradeKernel_allK] at H
  exact H

/-! ## Caps and grading -/

lemma ok_Lower_gradeQuotient {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
    Lower l (gradeQuotient e x) := by
  have := (alphabets (run e x)).1
  let := groupFor Q
  rw [lower_iff]
  have H := ((accept_outQ e x (A.anchor Q l) id).zero (from_lower hx _)).1
  rw [gradeQuotient_allQ] at H
  exact H

section

variable {A : StateSpace} {X Q K : Type} [AddCommGroup K]

lemma lowerK_from [Alphabet K] (e : X ≃ Q × K) {l t : ℝ} {x : A X}
    (hx : Lower l x) (ht : l ≤ t)
    (f : X → K) (a : Q → K) (k : ∀ q r, f (e.symm (q,r)) = r + a q)
    (hf : Free (x ⊠ A.anchor K t) (shear f)) :
    Lower t (gradeKernel e x) := by
  have H := ((accept_outK e hx (caps_anchor A ht le_rfl) f id a k).zero hf).2
  rw [gradeKernel_allK] at H
  rw [lower_iff]; exact H

variable [AddCommGroup X] [AddCommGroup Q]

lemma upperQ_from [Alphabet Q] {e : X ≃ Q × K} (he : GoodChart e) {l u t : ℝ} {x : A X}
    (hx : Caps l u x) (ht : l ≤ t)
    (f : Q → X) (k : ∀ q, (e (f q)).1 = q)
    (hf : Free (A.anchor Q t ⊠ x) (shear f)) :
    Upper t (gradeQuotient e x) := by
  have H := ((accept_inQ he (Lower.mono (lower_anchor A t) ht) hx f id k).zero hf).1
  rw [gradeQuotient_allQ] at H
  rw [upper_iff]; exact H

end

lemma ok_Lower_gradeKernel {A : StateSpace} {X Q K : Type} {l : ℝ} {x : A X} (hx : Lower l x) (e : X ≃ Q × K) :
    Lower l (gradeKernel e x) := by
  have := (alphabets (run e x)).2
  let := groupFor K
  apply lowerK_from e hx le_rfl (fun p => (e p).2) (fun _ => 0)
  · intros; simp
  · exact from_lower hx _

lemma ok_Caps_gradeQuotient {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {x : A X} (hx : Caps l u x)
    {e : X ≃ Q × K} (he : GoodChart e) :
    Caps l u (gradeQuotient e x) := by
  have := (alphabets (run e x)).1
  refine ⟨hx.ordered, ok_Lower_gradeQuotient hx.lower e, ?_⟩
  apply upperQ_from he hx hx.ordered (fun q => e.symm (q,0))
  · intro; simp
  · exact hx.upper _

lemma ok_Caps_gradeKernel {A : StateSpace} {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
    {l u : ℝ} {x : A X} (hx : Caps l u x)
    {e : X ≃ Q × K} (he : GoodChart e) :
    Caps l u (gradeKernel e x) := by
  refine ⟨hx.ordered, ok_Lower_gradeKernel hx.lower e, ?_⟩
  intro T _ f
  have H := ((accept_inK he (A.anchor T u) x f).zero (free (hx.upper _))).2
  rwa [gradeKernel_allK] at H

lemma ok_upper_gradeQuotient_mix {A : StateSpace} {X Y : Type} [AddCommGroup Y] (f : X → Y) (x : A X)
    {u : ℝ} {y : A Y} (hy : Upper u y) :
    Upper u (gradeQuotient (mixQuot f) (x ⊠ y)) := by
  intro T _ g
  let a := A.anchor T u
  let b (t : T) := (Equiv.refl X).prodCongr (Equiv.subRight (g t))
  have hb : Free (a ⊠ x ⊠ y) (byKey b) := by
    apply ((free (hy g)).pad x).via
    · change run _ (A.anchor T u ⊠ x ⊠ y) = _
      route_state
    · intro; rfl
  let c := zipChart (allQ T) (mixQuot f)
  have h : ∀ q k, c (byKey b (c.symm (q,k))) = (shear g q, Equiv.refl _ k) := by
    rintro ⟨t,r⟩ ⟨_,s⟩
    simp [c, b, ← add_sub_assoc]
  have H := gradeQuotient_run c c _ _ _ h (a ⊠ x ⊠ y)
  unfold c at H
  rw [hb.eq, gradeQuotient_zip, gradeQuotient_allQ] at H
  exact H.symm

/-! ## Comparator -/

lemma ok_length_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    A.length (lowOut x y) = A.length x - D x y := by
  have h := entropy_run (prodComm X X) (y ⊠ x) (fun p => p.1 - p.2)
  have swap : run (prodComm X X) (y ⊠ x) = x ⊠ y := run_swap y x
  rw [swap] at h
  rw [lowOut, gradeQuotient_length, D, defect, sub_add_eq_sub_sub_swap, sub_self, zero_sub]
  exact congrArg Neg.neg h

lemma ok_length_highOut {A : StateSpace} {X : Type} [AddCommGroup X] (x y : A X) :
    A.length (highOut x y) = A.length y + D x y := by
  have h := grade_length (diffChart X) (x ⊠ y)
  rw [length_pack] at h
  change A.length (lowOut x y) + A.length (highOut x y) = _ at h
  rw [ok_length_lowOut] at h
  linarith

lemma common_caps {A : StateSpace} {X : Type} [AddCommGroup X]
    {l u l' u' : ℝ} {x y : A X} (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (max u u') (x ⊠ y) :=
  (hx.mono (min_le_left ..) (le_max_left ..)).pack (hy.mono (min_le_right ..) (le_max_right ..))

lemma ok_Caps_lowOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (min l l') (min u u') (lowOut x y) := by
  have := A.alphabet x
  have h := common_caps hx hy
  refine ⟨min_le_min hx.ordered hy.ordered, ok_Lower_gradeQuotient h.lower _, ?_⟩
  rcases min_choice u u' with h1|h2
  · rw [h1]
    apply upperQ_from GoodChart.diff h ((min_le_left ..).trans hx.ordered) (fun p => (p,0))
    · intro; simp
    · apply ((free (hx.upper id)).pad y).via
      · route_state
      · intro; simp
  · rw [h2]
    apply upperQ_from GoodChart.diff h ((min_le_right ..).trans hy.ordered) (fun p => (0,-p))
    · intro; simp
    · apply ((free (hy.upper (fun p : X => -p))).pad x).via
      · route_state
      · intro; simp

lemma ok_Caps_highOut {A : StateSpace} {X : Type} [AddCommGroup X] {l u l' u' : ℝ} {x y : A X}
    (hx : Caps l u x) (hy : Caps l' u' y) :
    Caps (max l l') (max u u') (highOut x y) := by
  have := A.alphabet x
  have h := common_caps hx hy
  refine ⟨max_le_max hx.ordered hy.ordered, ?_, (ok_Caps_gradeKernel h GoodChart.diff).upper⟩
  rcases max_choice l l' with h1|h2
  · rw [h1]
    apply lowerK_from (diffChart X) h.lower (min_le_left ..) Prod.fst id
    · intros; exact add_comm _ _
    · apply ((from_lower hx.lower id).pad y).via
      · route_state
      · intro; rfl
  · rw [h2]
    apply lowerK_from (diffChart X) h.lower (min_le_right ..) Prod.snd (fun _ => 0)
    · intros; simp
    · apply ((from_lower hy.lower id).pad x).via
      · route_state
      · intro; rfl

end OAI.NumberTheory.Transcendence.Schanuel.StateSpace.Proof
