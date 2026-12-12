module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.GAd
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CDomLocal
public import OAI.NumberTheory.Transcendence.Modularity.LLC.ModelLevel


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC
open Filter Topology

/-- Principal compact open. -/
abbrev K (m : Lvl) := GLAd.Kp m.val

lemma mem_K (m : Lvl) (g : GLAd) :
    g ∈ K m ↔ ∀ q, g q ∈ GLq.Kp q (m.depth q) :=
  GLAd.mem_Kp m.val g

lemma single_mem_K (m : Lvl) (q) (g) :
    GLAd.single q g ∈ K m ↔ g ∈ GLq.Kp q (m.depth q) :=
  GLAd.single_mem_Kp m.val q g

lemma K_le (m : Lvl) : K m ≤ GLAd.K := GLAd.Kp_le _

lemma K_co (m : Lvl) : (K m).IsCO := GLAd.co_Kp _

lemma K_anti : Antitone K :=
  fun _ _ h => GLAd.Kp_anti _ h

lemma K_basis : (𝓝 (1 : GLAd)).HasBasis (fun _ => True) (fun m => ↑(K m)) :=
  GLAd.Kp_basis.to_hasBasis
    (fun n hn => ⟨Lvl.twenty.mul n (Nat.pos_of_ne_zero hn), trivial, GLAd.Kp_anti _ (dvd_mul_left ..)⟩)
    (fun m _ => ⟨m.val, m.ne, le_rfl⟩)

/-- Level condition. -/
def Dom (m n : Lvl) (g : GLAd) :=
  m ≤ n ∧ ∀ k ∈ K n, g⁻¹ * k * g ∈ K m

variable {l m n : Lvl} {q : Nat.Primes} {g h : GLAd}

lemma Dom.le (hg : Dom m n g) : m ≤ n := hg.1

lemma Dom.conj (hg : Dom m n g) {k} (hk : k ∈ K n) :
    g⁻¹ * k * g ∈ K m := hg.2 k hk

lemma Dom.one (h : m ≤ n) : Dom m n 1 :=
  ⟨h, fun _ hk => by simpa using K_anti h hk⟩

@[simp] lemma dom_one : Dom m n 1 ↔ m ≤ n :=
  ⟨Dom.le, Dom.one⟩

lemma Dom.mul (hg : Dom m n g) (hh : Dom l m h) : Dom l n (g * h) :=
  ⟨hh.le.trans hg.le, fun _ hk => by
    simpa only [mul_inv_rev, mul_assoc] using hh.conj (hg.conj hk)⟩

lemma Dom.mono_left (hg : Dom m n g) (hl : l ≤ m) : Dom l n g := by
  simpa using hg.mul (Dom.one hl)

lemma Dom.mono_right (hg : Dom m n g) (hl : n ≤ l) : Dom m l g := by
  simpa using (Dom.one hl).mul hg

lemma Dom.of_mem (hle : m ≤ n) (hg : g ∈ GLAd.K) : Dom m n g := by
  refine ⟨hle, fun k hk => ?_⟩
  exact K_anti hle (Subgroup.mem_normalizer_iff''.mp (GLAd.Kp_normal _ hg) k |>.mp hk)

lemma Dom.k (m) (hg : g ∈ GLAd.K) : Dom m m g := Dom.of_mem le_rfl hg

lemma eventually_dom (m : Lvl) (g : GLAd) : ∀ᶠ n in atTop, Dom m n g := by
  obtain ⟨l,_,hl⟩ := K_basis.mem_iff.mp
    ((continuous_const.mul continuous_id' |>.mul continuous_const).continuousAt
      (show (K m : Set GLAd) ∈ 𝓝 (g⁻¹ * 1 * g) by simpa using (K_co m).nhds))
  filter_upwards [eventually_ge_atTop l,eventually_ge_atTop m] with n h1 h2
  exact ⟨h2,fun _ hk => hl (K_anti h1 hk)⟩

lemma dom_iff_local : Dom m n g ↔ ∀ q, ∀ k ∈ GLq.Kp q (n.depth q),
    (g q)⁻¹ * k * g q ∈ GLq.Kp q (m.depth q) := by
  constructor
  · intro hg q k hk
    have := (mem_K ..).mp (hg.conj ((single_mem_K ..).mpr hk)) q
    simpa [GLAd.single] using this
  · intro h
    constructor
    · rw [Lvl.le_iff_depth]
      intro q
      have hle := (GLq.conj_Kp_le ..).mp (h q)
      refine le_of_not_gt fun hgt => (pow_right_strictAnti₀ (GLq.r_pos q) (GLq.r_lt q) hgt).not_ge ?_
      exact (le_mul_of_one_le_left (pow_nonneg (GLq.r_pos q).le _) (GLq.one_le_condNum ..)).trans hle
    · exact fun k hk => (mem_K ..).mpr (fun q => h q _ ((mem_K ..).mp hk q))

lemma dom_iff : Dom m n g ↔ ∀ k ∈ K n, g⁻¹ * k * g ∈ K m := by
  refine ⟨fun h => h.2, fun h => dom_iff_local.mpr (fun q k hk => ?_)⟩
  have := (mem_K ..).mp (h _ ((single_mem_K ..).mpr hk)) q
  simpa [GLAd.single] using this

lemma dom_iff_condNum : Dom m n g ↔
    ∀ q, GLq.condNum q (g q) * GLq.r q ^ n.depth q ≤ GLq.r q ^ m.depth q := by
  simp [dom_iff_local, GLq.conj_Kp_le]

@[simp] lemma dom_inv : Dom m n g⁻¹ ↔ Dom m n g := by simp [dom_iff_condNum]

lemma Dom.inv (hg : Dom m n g) : Dom m n g⁻¹ := dom_inv.mpr hg

lemma dom_single (q) (x : GLq q) :
    Dom m n (GLAd.single q x) ↔
      m ≤ n ∧ GLq.condNum q x * GLq.r q ^ n.depth q ≤ GLq.r q ^ m.depth q := by
  refine ⟨fun h => ⟨h.le, by simpa [GLAd.single] using dom_iff_condNum.mp h q⟩, ?_⟩
  rintro ⟨hm,h⟩
  apply dom_iff_condNum.mpr
  intro r
  rcases eq_or_ne r q with rfl|hne
  · simpa [GLAd.single]
  · simpa [GLAd.single,hne] using dom_iff_condNum.mp (Dom.one hm) r

lemma dom_sup_left (m l n : Lvl) (g) :
    Dom (m ⊔ l) n g ↔ Dom m n g ∧ Dom l n g := by
  refine ⟨fun h => ⟨h.mono_left le_sup_left, h.mono_left le_sup_right⟩,
    fun h => dom_iff_condNum.mpr (fun q => ?_)⟩
  rw [Lvl.depth_sup]
  rcases le_total (m.depth q) (l.depth q) with hle|hle
  · rw [max_eq_right hle]; exact dom_iff_condNum.mp h.2 q
  · rw [max_eq_left hle]; exact dom_iff_condNum.mp h.1 q

lemma exists_dom_depth (m : Lvl) (q) {g : GLAd} (hg : g q ∈ GLq.K q) :
    ∃ n, Dom m n g ∧ Safe q n ∧ n.depth q = m.depth q := by
  obtain ⟨l,hl0,hl⟩ := ((eventually_ge_atTop Lvl.twenty).and (eventually_dom m g)).exists
  have hs := (Lvl.safe_twenty q).mono hl0
  refine ⟨_, dom_iff_condNum.mpr (fun r => ?_), hs.setDepth_safe _, hs.depth_setDepth_self _⟩
  rw [hs.depth_setDepth]
  split
  · subst r; rw [GLq.condNum_of_mem_K q hg, one_mul]
  · exact dom_iff_condNum.mp hl r

lemma Dom.z (m) (u) : Dom m m (GLAd.z u) := by simp [dom_iff_condNum]

@[simp] lemma dom_z_mul (u) : Dom m n (GLAd.z u * g) ↔ Dom m n g :=
  ⟨fun h => by simpa using (Dom.z n u).inv.mul h, (Dom.z n u).mul⟩

lemma K_sup (m n) : K (m ⊔ n) = K m ⊓ K n := by
  apply le_antisymm (le_inf (K_anti le_sup_left) (K_anti le_sup_right))
  intro g hg
  apply (mem_K ..).mpr
  intro q
  rw [Lvl.depth_sup]
  rcases le_total (m.depth q) (n.depth q) with h | h
  · rw [max_eq_right h]; exact (mem_K ..).mp hg.2 q
  · rw [max_eq_left h]; exact (mem_K ..).mp hg.1 q

/-- Integral (all local entries). -/
def WholeAd (g : GLAd) := ∀ q, GLq.sm q (g q) ≤ 1

lemma WholeAd.mul (hg : WholeAd g) (hh : WholeAd h) : WholeAd (g*h) :=
  fun q => (GLq.sm_mul_le ..).trans
    ((mul_le_of_le_one_left (GLq.sm_pos q (h q)).le (hg q)).trans (hh q))

lemma wholeAd_K (hg : g ∈ GLAd.K) : WholeAd g :=
  fun q => (GLq.sm_of_mem_K q ((GLAd.mem_K _).mp hg q)).le

lemma mem_GLAd_K : g ∈ GLAd.K ↔ WholeAd g ∧ WholeAd g⁻¹ :=
  ⟨fun hg => ⟨wholeAd_K hg, wholeAd_K (inv_mem hg)⟩,
    fun h => (GLAd.mem_K _).mpr (fun q => (GLq.mem_K_sm ..).mpr ⟨h.1 q,h.2 q⟩)⟩

/-- Normalize height by a rational scalar. -/
lemma exists_scalar (g : GLAd) :
    ∃ c : ℚˣ, 0 < c.val ∧ ∀ q : Nat.Primes, ‖(c.val : ℚ_[q])‖ = GLq.sm q (g q) := by
  choose k hk using fun q => GLq.exists_zpow_sm q (g q)
  let u q := GLq.πq q ^ (-k q)
  have hu (q) : ‖(u q).val‖ = (GLq.sm q (g q))⁻¹ := by
    rw [hk, ← zpow_neg, ← GLq.norm_q, ← norm_zpow]
    simp [u]
  let d : Ifd := ⟨u,g.2.mono fun q hq =>
      (GLq.mem_Ostar ..).mpr (by rw [hu, GLq.sm_of_mem_K q (g := g q) hq, inv_one])⟩
  exact ⟨Ifd.abs d, Ifd.abs_pos d, fun q =>
    (Ifd.norm_abs d q).trans (by change ‖(u q).val‖⁻¹ = _; rw [hu,inv_inv])⟩

/-- Rational scalar insertion. -/
def central : ℚˣ →* GLAd := GLAd.z.comp Ifd.rat

lemma central_eq (c) : central c = GLAd.z (Ifd.rat c) := rfl

lemma central_apply (c) (q) :
    central c q = GLq.z q (Ifd.rat c q) := GLAd.z_apply ..

lemma central_comm (c) (g : GLAd) : central c * g = g * central c := by
  refine RestrictedProduct.ext _ _ (fun q => ?_)
  rw [RestrictedProduct.mul_apply, RestrictedProduct.mul_apply, central_apply, G2.z_comm]

lemma sm_central_mul (c) (g : GLAd) (q) :
    GLq.sm q ((central c * g) q) = ‖(c.val : ℚ_[q])‖ * GLq.sm q (g q) := by
  rw [RestrictedProduct.mul_apply, central_apply, GLq.sm_z_mul, Ifd.val_rat]

lemma Dom.of_central (m) (c) : Dom m m (central c) := Dom.z ..

@[simp] lemma dom_central_mul (c) : Dom m n (central c * g) ↔ Dom m n g :=
  dom_z_mul _

def Lvl.ratio (m n : Lvl) : ℚˣ :=
  Units.mk0 (n.val : ℚ) (Nat.cast_ne_zero.mpr n.ne) / Units.mk0 (m.val : ℚ) (Nat.cast_ne_zero.mpr m.ne)

lemma Lvl.val_ratio (m n) : (ratio m n).val = (n.val : ℚ) / m.val := by simp [ratio]

lemma Lvl.ratio_cast (h : m ≤ n) : (ratio m n).val = ↑(n.val / m.val : ℕ) := by
  rw [val_ratio,Nat.cast_div h (Nat.cast_ne_zero.mpr m.ne)]

lemma Lvl.ratio_norm (m n) (q : Nat.Primes) :
    ‖((ratio m n).val : ℚ_[q])‖ = GLq.r q ^ n.depth q / GLq.r q ^ m.depth q := by
  simp only [val_ratio,Rat.cast_div,Rat.cast_natCast,norm_div,
    GLq.norm_nat_eq _ n.ne,GLq.norm_nat_eq _ m.ne, depth]

lemma dom_iff_ratio : Dom m n g ↔ ∀ q : Nat.Primes,
    ‖((m.ratio n).val : ℚ_[q])‖ * GLq.condNum q (g q) ≤ 1 := by
  rw [dom_iff_condNum]
  refine forall_congr' (fun q => ?_)
  rw [Lvl.ratio_norm, div_mul_eq_mul_div, div_le_one (pow_pos (GLq.r_pos q) _), mul_comm]

/-- Integral scaling conditions. -/
structure Scaled (m n : Lvl) (g : GLAd) : Prop where
  le : m ≤ n
  whole_left : WholeAd (central (m.ratio n) * g)
  whole_right : WholeAd g⁻¹

lemma Scaled.dom (h : Scaled m n g) : Dom m n g := by
  apply dom_iff_ratio.mpr
  intro q
  rw [GLq.condNum, ← mul_assoc, ← sm_central_mul]
  exact (mul_le_of_le_one_left (GLq.sm_pos q (g q)⁻¹).le (h.whole_left q)).trans
    (h.whole_right q)

lemma Scaled.of_mem (hle : m ≤ n) (hg : g ∈ GLAd.K) : Scaled m n g := by
  refine ⟨hle, fun q => ?_, wholeAd_K (inv_mem hg)⟩
  rw [sm_central_mul, GLq.sm_of_mem_K q ((GLAd.mem_K _).mp hg q), mul_one,
    Lvl.ratio_cast hle,Rat.cast_natCast]
  exact GLq.norm_nat ..

lemma Scaled.one (hle : m ≤ n) : Scaled m n 1 := Scaled.of_mem hle (one_mem _)

lemma Dom.exists_scaled (hg : Dom m n g) :
    ∃ c : ℚˣ, 0 < c.val ∧ Scaled m n (central c * g) ∧
      ∀ q : Nat.Primes, ‖(c.val : ℚ_[q])‖ = GLq.sm q (g q)⁻¹ := by
  obtain ⟨c,hc,e⟩ := exists_scalar g⁻¹
  refine ⟨c,hc,⟨hg.le,fun q => ?_,fun q => ?_⟩, e⟩
  · rw [sm_central_mul, sm_central_mul, e, mul_comm (GLq.sm q (g⁻¹ q))]
    exact dom_iff_ratio.mp hg q
  · rw [mul_inv_rev, ← map_inv, ← central_comm, sm_central_mul]
    simp [e]
    exact (inv_mul_cancel₀ (GLq.sm_pos ..).ne').le

lemma Lvl.ratio_mul (l m n) : ratio m n * ratio l m = ratio l n := div_mul_div_cancel ..

lemma Scaled.mul (hg : Scaled m n g) (hh : Scaled l m h) :
    Scaled l n (g * h) := by
  refine ⟨hh.le.trans hg.le, ?_, ?_⟩
  · rw [← Lvl.ratio_mul l m n, map_mul, mul_assoc, ← mul_assoc (central (l.ratio m)),
      central_comm (l.ratio m), mul_assoc g, ← mul_assoc]
    exact hg.whole_left.mul hh.whole_left
  · rw [mul_inv_rev]
    exact hh.whole_right.mul hg.whole_right

end OAI.NumberTheory.Transcendence.Modularity.LLC
