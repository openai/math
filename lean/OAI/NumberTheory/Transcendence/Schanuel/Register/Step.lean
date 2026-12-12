module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.RoundingLaws

/-!
# Steps on registers
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

lemma MovingFlags.LogScale.Good.smul_one {ι α : Type*} [DecidableEq α]
    {F : Type*} [SeminormedRing F]
    {u : Ultrafilter ι} {r : LogScale u} {p} {z : UltraGerm u F} (hz : r.Good p z) :
    r.All p (z • (1 : Matrix α α (UltraGerm u F))) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split
  · simpa
  · rw [mul_zero]
    exact r.good_zero

namespace Bits

variable {n : ℕ}

lemma stitch (s : ℕ) (x : Bits n) :
    place 0 n (cut 0 s x) + place s n (cut s (n-s) x) = x := by
  rw [place, place, cut_val, cut_top_val (by omega), pow_zero, one_mul, Nat.div_one,
    ← Nat.cast_add, Nat.mod_add_div, ZMod.natCast_zmod_val]

lemma cut_place_disjoint {p n s t b : ℕ} (h : t + p ≤ s) (x : Bits p) :
    cut s b (place t n x) = 0 := by
  have : (place t n x).val < 2^s := by
    rcases le_total n s with hns | hsn
    · exact (ZMod.val_lt _).trans_le (Nat.pow_le_pow_right (by decide) hns)
    rw [place_val (h.trans hsn)]
    calc
      _ < 2^t * 2^p := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) h
  rw [cut, Nat.div_eq_of_lt this, Nat.cast_zero]

end Bits

namespace ComplexDigits

lemma stitch {n} (s : ℕ) (x : ComplexDigits n α) :
    place 0 n (cut 0 s x) + place s n (cut s (n-s) x) = x :=
  funext fun _ => Prod.ext (Bits.stitch _ _) (Bits.stitch _ _)

lemma cut_place_disjoint {p n s t b} (h : t + p ≤ s) (x : ComplexDigits p α) :
    cut s b (place t n x) = 0 :=
  funext fun _ => Prod.ext (Bits.cut_place_disjoint h _) (Bits.cut_place_disjoint h _)

lemma chart_symm_low_place {n a b} (e : n = a + b) (x : ComplexDigits a α) :
    (chart a b e α).symm (x, 0) = place 0 n x := by
  have key (z : Bits a) : (Bits.chart a b e).symm (z, 0) = Bits.place 0 n z := by
    simp [Bits.chart_symm_apply]
  exact funext fun _ => Prod.ext (key _) (key _)

end ComplexDigits

/-! ## Universal description -/

namespace Register

open Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]
variable {M : DigitScale ι} {n : ι → ℕ}

section

variable (M n) (α : Type) [Finite α] (s : ι → ℕ)

lemma band_step : Band 0 1 (step M.toScaledFamily n α s) :=
  (band_anchor _ _ le_rfl zero_le_one).forward (M.quasi_place s 0 n α)

lemma map_step_place :
    Map (fun i => ComplexDigits.place 0 (n i)) (anchor _ (fun i => ComplexDigits (s i) α) 0)
      (step M.toScaledFamily n α s) :=
  map_forward (M.quasi_place s 0 n α) _ _

lemma map_step_cut :
    Map (fun i => ComplexDigits.cut (s i) (n i - s i)) (step M.toScaledFamily n α s) (anchor _ _ 1) :=
  (map_from_forward (M.quasi_place s 0 n α)).mpr
    ⟨(Map.zero ..).congr (fun _ _ => (ComplexDigits.cut_place_disjoint (by simp) _).symm),
      map_anchor (M.quasi_cut n s (n-s) α) _⟩

lemma step_eq_back :
    step M.toScaledFamily n α s =
      back (fun i => ComplexDigits.cut (s i) (n i - s i)) 0 (anchor _ _ 1) := by
  refine le_antisymm ?_ ((map_step_cut ..).back_le (band_step ..).lower)
  apply le_of_map_id
  let q := M.quasi_cut n s (n-s) α
  exact (((map_step_place M n α s).comp
    ((map_anchor (M.quasi_cut n 0 s α) 0).mono_left (le_back q 0 _))).add
    (((map_anchor (M.quasi_place (n-s) s n α) 1).anti_right (band_step ..).upper).comp
       (map_back q 0 _))).congr (fun _ _ => ComplexDigits.stitch ..)

end

variable [Finite α]

lemma le_step {x : Register M.toScaledFamily n α} {s} :
    x ≤ step M.toScaledFamily n α s ↔
      Map (fun i => ComplexDigits.place 0 (n i)) (anchor _ (fun i => ComplexDigits (s i) α) 0) x ∧
      x ≤ anchor _ _ 1 :=
  le_forward (M.quasi_place s 0 n α)

lemma step_le {x : Register M.toScaledFamily n α} {s} :
    step M.toScaledFamily n α s ≤ x ↔
      anchor _ _ 0 ≤ x ∧
      Map (fun i => ComplexDigits.cut (s i) (n i - s i)) x (anchor _ _ 1) := by
  rw [step_eq_back]
  exact back_le (M.quasi_cut n s (n-s) α)

/-- If the low-to-high block is thin. -/
lemma map_steps [Finite β] {m s t : ι → ℕ}
    {f : ∀ i, ComplexDigits (m i) β → ComplexDigits (n i) α} (q : M.QuasiAdditive f)
    (h : M.Thin (fun i (x : ComplexDigits (t i) β) =>
       ComplexDigits.cut (s i) (n i - s i) (f i (ComplexDigits.place 0 (m i) x)))) :
    Map f (step M.toScaledFamily m β t) (step M.toScaledFamily n α s) := by
  rw [step_eq_back M n]
  refine (map_to_back (M.quasi_cut n s (n-s) α)).mpr
    ⟨(map_anchor q 0).mono_left (band_step ..).lower,
      (map_from_forward (M.quasi_place t 0 m β)).mpr
        ⟨map_thin h _ _, map_anchor ((M.quasi_cut n s (n-s) α).comp q) _⟩⟩

lemma arrow_step [Finite β] (M : DigitScale ι) (n : ι → ℕ) {s t : ι → ℕ}
    {g : Matrix β α (UltraGerm M.U ℂ)} (h : M.Small ((M.dy t / M.dy s) • g)) :
    Arrow g (step M.toScaledFamily n α s) (step M.toScaledFamily n β t) :=
  map_steps (M.quasi_q ..) (M.blockThin_q _ h)

lemma arrow_step_self [Finite β] (M : DigitScale ι) (n s : ι → ℕ)
    {g : Matrix β α (UltraGerm M.U ℂ)} (h : M.Small g) :
    Arrow g (step M.toScaledFamily n α s) (step M.toScaledFamily n β s) :=
  arrow_step M n (by rwa [div_self (M.dy_ne_zero _), one_smul])

lemma maxwell_step (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s) :
    Maxwell M (step M.toScaledFamily n α s) :=
  fun _ hz _ => arrow_step_self M n s hz.smul_one

lemma step_anti (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α]
    {s t : ι → ℕ} (h : ∀ᶠ i in M.U, s i ≤ t i) :
    step M.toScaledFamily n α t ≤ step M.toScaledFamily n α s := by
  apply le_of_map_id
  apply map_steps .id
  exact Scale.Thin.zero.congr_eventually (h.mono fun _ hi x =>
    (ComplexDigits.cut_place_disjoint (by simpa using hi) x).symm)

lemma step_congr (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α]
    {s t : ι → ℕ} (h : s =ᶠ[M.U] t) :
    step M.toScaledFamily n α s = step M.toScaledFamily n α t :=
  le_antisymm (step_anti M n α h.ge) (step_anti M n α h.le)

@[simp] lemma step_full (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :
    step M.toScaledFamily n α n = anchor _ _ 0 := by
  refine le_antisymm (le_of_map_id ?_) (band_step ..).lower
  exact (map_step_place M n α n).congr fun _ _ =>
    funext fun _ => Prod.ext (Bits.place_self _) (Bits.place_self _)

@[simp] lemma step_zero (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] :
    step M.toScaledFamily n α 0 = anchor _ _ 1 := by
  refine le_antisymm (band_step ..).upper (le_of_map_id ?_)
  exact (map_step_cut M n α 0).congr fun _ _ =>
    funext fun _ => Prod.ext (Bits.cut_self _) (Bits.cut_self _)

lemma step_min (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s : ι → ℕ) :
    step M.toScaledFamily n α (fun i => min (s i) (n i)) = step M.toScaledFamily n α s := by
  rcases M.U.eventually_or.mp (Eventually.of_forall fun i => le_total (s i) (n i)) with h | h
  · exact step_congr _ _ _ (h.mono fun _ hi => min_eq_left hi)
  · rw [step_congr _ _ _ (t := n) (h.mono fun _ hi => min_eq_right hi)]
    apply le_antisymm _ (step_anti M n α h)
    rw [step_full]
    exact (band_step ..).lower

@[simp] lemma conj_step (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s) :
    conj (step M.toScaledFamily n α s) = step M.toScaledFamily n α s := by
  suffices Map (fun _ x => ComplexDigits.bar _ _ x) (step M.toScaledFamily n α s) (step M.toScaledFamily n α s)
    from (relabel_eq_iff (.addEquiv _)).mpr ⟨this,this⟩
  refine (map_from_forward (M.quasi_place s 0 n α)).mpr ⟨?_,
    (map_anchor (.addEquiv _) 1).anti_right (band_step ..).upper⟩
  exact ((map_step_place M n α s).comp (map_anchor (.addEquiv _) 0)).of_near
    (M.place_bar s 0 n α).symm

lemma step_split (M : DigitScale ι) {n a b : ι → ℕ} (α : Type) [Finite α]
    (e : ∀ i, n i = a i + b i) :
    relabel (fun i => ComplexDigits.chart _ _ (e i) α) (step M.toScaledFamily n α a) =
      pack (anchor _ _ 0) (anchor _ _ 1) := by
  have : b = n - a := funext fun i => by simp [e]
  subst b
  have q := M.qiso_chart n a (n-a) e α
  rw [relabel_eq_iff q]
  constructor
  · exact map_to_pack.mpr
      ⟨(map_anchor (.comp .fst q.quasi) 0).mono_left (band_step ..).lower,
        map_step_cut ..⟩
  · exact (map_from_pack q.symm.quasi).mpr
      ⟨(map_step_place ..).congr (fun _ _ => (ComplexDigits.chart_symm_low_place ..).symm),
        (map_anchor (q.symm.quasi.comp .inr) 1).anti_right (band_step ..).upper⟩

lemma length_step (M : DigitScale ι) (n : ι → ℕ) (α : Type) [Finite α] (s) :
    (step M.toScaledFamily n α s).length = M.mass (fun i => ComplexDigits (n i - s i) α) := by
  have e : ∀ i, n i = min (s i) (n i) + (n i - s i) := by intro; omega
  rw [← step_min, ← length_relabel (M.qiso_chart n (fun i => min (s i) (n i)) (n-s) e α),
    step_split, length_pack, length_anchor, length_anchor]
  simp

omit [StateSpace.Facts] [DigitScale.Facts] in
lemma bus_mass (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :
    B.mass (fun i => ComplexDigits (n i) α) =
      algebraMap ℝ _ (Nat.card α * (2 * Real.log 2)) * B.eval (fun i => n i) := by
  rw [← Scale.eval_const_mul]
  unfold ScaledFamily.mass
  congr 1; ext; rw [ComplexDigits.width_eq]; ring

end Register

namespace FullRegister

open Register Growth.LimitState

variable [StateSpace.Facts] [DigitScale.Facts]

section

variable (M : DigitScale ι) (α : Type) [Finite α]

lemma band_marker : Band 0 1 (marker M α) := band_step ..

@[simp] lemma conj_marker : conj (marker M α) = marker M α := conj_step ..

lemma maxwell_marker : Maxwell M (marker M α) := maxwell_step M _ _ _

variable {α} in
lemma arrow_marker [Finite β] {g : Matrix β α (UltraGerm M.U ℂ)} (h : M.Small g) :
    Arrow g (marker M α) (marker M β) :=
  arrow_step_self M _ _ h

lemma marker_split :
    relabel (fun i => ComplexDigits.chart (M.N i) (M.N i) rfl α) (marker M α) =
      pack (anchor _ _ 0) (anchor _ _ 1) :=
  step_split M α (a := M.N) (b := M.N) (n := M.width) (fun _ => rfl)

lemma length_marker :
    (marker M α).length = M.mass (fun i => ComplexDigits (M.N i) α) := by
  rw [marker, length_step]
  simp [DigitScale.width]

end

/-! ### Box bounds -/

variable {M : DigitScale ι} [Finite α] {x y z : FullRegister M α} {d e : ι → ℕ}

lemma Boxed.band (h : Boxed d x) : Band 0 1 x :=
  ⟨zero_le_one, (band_step ..).lower.trans h.1, h.2.trans (band_step ..).upper⟩

lemma Boxed.enlarge (h : Boxed d x) (he : ∀ᶠ i in M.U, d i ≤ e i) : Boxed e x :=
  ⟨(step_anti _ _ _ (he.mono fun _ hi => Nat.add_le_add_left hi _)).trans h.1,
    h.2.trans (step_anti _ _ _ (he.mono fun _ hi => Nat.sub_le_sub_left hi _))⟩

lemma boxed_step {s : ι → ℕ}
    (hl : ∀ᶠ i in M.U, M.N i - d i ≤ s i) (hu : ∀ᶠ i in M.U, s i ≤ M.N i + d i) :
    Boxed (M := M) d (step M.toScaledFamily M.width α s) :=
  ⟨step_anti _ _ _ hu, step_anti _ _ _ hl⟩

lemma boxed_marker (M : DigitScale ι) (α : Type) [Finite α] (d) : Boxed d (marker M α) :=
  boxed_step (.of_forall fun _ => Nat.sub_le ..) (.of_forall fun _ => Nat.le_add_right ..)

lemma tight_marker (M : DigitScale ι) (α : Type) [Finite α] : Tight (marker M α) :=
  ⟨0, M.slack_zero, boxed_marker ..⟩

section
omit [DigitScale.Facts]
lemma Boxed.between (hx : Boxed d x) (hy : Boxed d y) (hl : x ≤ z) (hu : z ≤ y) :
    Boxed d z :=
  ⟨hx.1.trans hl, hu.trans hy.2⟩

lemma Boxed.inf (hx : Boxed d x) (hy : Boxed d y) : Boxed d (x ⊓ y) :=
  ⟨le_inf hx.1 hy.1, inf_le_left.trans hx.2⟩

lemma Boxed.sup (hx : Boxed d x) (hy : Boxed d y) : Boxed d (x ⊔ y) :=
  ⟨hx.1.trans le_sup_left, sup_le hx.2 hy.2⟩

lemma Boxed.geo (hx : Boxed d x) (hy : Boxed d y) (t) : Boxed d (x.geo y t) :=
  ⟨(geo_self _ t).symm.le.trans (geo_mono hx.1 hy.1 _),
    (geo_mono hx.2 hy.2 _).trans (geo_self _ _).le⟩
end

lemma Boxed.conj (h : Boxed d x) : Boxed d (conj x) :=
  ⟨(conj_step ..).symm.le.trans (conj_mono h.1), (conj_mono h.2).trans (conj_step ..).le⟩

lemma Tight.band (h : Tight x) : Band 0 1 x :=
  let ⟨_,_,hx⟩ := h
  hx.band

lemma Tight.common [Finite β] {y : FullRegister M β} (hx : Tight x) (hy : Tight y) :
    ∃ d, M.Slack d ∧ Boxed d x ∧ Boxed d y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact ⟨d+e, hd.add he, hx.enlarge (.of_forall fun _ => Nat.le_add_right ..),
    hy.enlarge (.of_forall fun _ => Nat.le_add_left ..)⟩

lemma Tight.uniform {J : Type} [Finite J] {β : J → Type} [∀ j, Finite (β j)]
    {x : ∀ j, FullRegister M (β j)} (h : ∀ j, Tight (x j)) :
    ∃ d, M.Slack d ∧ ∀ j, Boxed d (x j) := by
  classical
  let := Fintype.ofFinite J
  choose d hd hx using h
  refine ⟨∑ j, d j, Finset.sum_induction d M.Slack (fun _ _ => DigitScale.Slack.add) M.slack_zero
    (fun j _ => hd j), fun j => (hx j).enlarge (.of_forall fun i => ?_)⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j => d j i) (by intros; exact Nat.zero_le _) (Finset.mem_univ j)

lemma Tight.conj (h : Tight x) : Tight (conj x) :=
  let ⟨d,hd,hx⟩ := h
  ⟨d,hd,hx.conj⟩

lemma Tight.between (hx : Tight x) (hy : Tight y) (hl : x ≤ z) (hu : z ≤ y) :
    Tight z :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.between c hl hu⟩

lemma Tight.inf (hx : Tight x) (hy : Tight y) : Tight (x ⊓ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.inf c⟩

lemma Tight.sup (hx : Tight x) (hy : Tight y) : Tight (x ⊔ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.sup c⟩

lemma Tight.geo (hx : Tight x) (hy : Tight y) (t) : Tight (x.geo y t) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.geo c _⟩

lemma Padded.band (h : Padded x) : Band 0 1 x :=
  let ⟨_,_,hx⟩ := h
  hx.band

lemma Padded.common [Finite β] {y : FullRegister M β} (hx : Padded x) (hy : Padded y) :
    ∃ d, M.Fringe d ∧ Boxed d x ∧ Boxed d y := by
  obtain ⟨d,hd,hx⟩ := hx
  obtain ⟨e,he,hy⟩ := hy
  exact ⟨d+e, hd.add he, hx.enlarge (.of_forall fun _ => Nat.le_add_right ..),
    hy.enlarge (.of_forall fun _ => Nat.le_add_left ..)⟩

lemma Padded.uniform {J : Type} [Finite J] {β : J → Type} [∀ j, Finite (β j)]
    {x : ∀ j, FullRegister M (β j)} (h : ∀ j, Padded (x j)) :
    ∃ d, M.Fringe d ∧ ∀ j, Boxed d (x j) := by
  classical
  let := Fintype.ofFinite J
  choose d hd hx using h
  refine ⟨∑ j, d j, Finset.sum_induction d M.Fringe (fun _ _ => DigitScale.Fringe.add) M.fringe_zero
    (fun j _ => hd j), fun j => (hx j).enlarge (.of_forall fun i => ?_)⟩
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun j => d j i) (by intros; exact Nat.zero_le _) (Finset.mem_univ j)

lemma Padded.conj (h : Padded x) : Padded (conj x) :=
  let ⟨d,hd,hx⟩ := h
  ⟨d,hd,hx.conj⟩

lemma Padded.between (hx : Padded x) (hy : Padded y) (hl : x ≤ z) (hu : z ≤ y) :
    Padded z :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.between c hl hu⟩

lemma Padded.inf (hx : Padded x) (hy : Padded y) : Padded (x ⊓ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.inf c⟩

lemma Padded.sup (hx : Padded x) (hy : Padded y) : Padded (x ⊔ y) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.sup c⟩

lemma Padded.geo (hx : Padded x) (hy : Padded y) (t) : Padded (x.geo y t) :=
  let ⟨d,hd,b,c⟩ := hx.common hy
  ⟨d,hd,b.geo c _⟩

lemma padded_marker (M : DigitScale ι) (α : Type) [Finite α] : Padded (marker M α) :=
  (tight_marker ..).padded

lemma Padded.half (hx : Padded x) : Boxed M.half x :=
  let ⟨_,hd,b⟩ := hx
  b.enlarge hd.le_half

end FullRegister

end OAI.NumberTheory.Transcendence.Schanuel
