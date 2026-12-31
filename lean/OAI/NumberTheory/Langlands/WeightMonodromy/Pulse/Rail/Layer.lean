module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Rail

/-!
# One field layer

Fresh independent leaves in each residue-field factor. Heating anchors
letterwise has the usual price and one-digit output gains the full-band
price over this budget, by independent decoupling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open MT Chain Analysis.Langlands.Square NumberField
open Real hiding Angle

variable {X : ℝ} {W : Web} {K : GField} {s : Set ℕ} {H h : ℝ}

namespace Rail

variable (T : Rail X)

def start (h : ℝ) := h * weight X T.m / ratio X

lemma start_nonneg (hh : 0 ≤ h) : 0 ≤ T.start h :=
  div_nonneg (mul_nonneg hh (T.large.weight_pos _).le) T.large.ratio_pos.le

def ignition (W : Web) (a : T.Row K) (h : ℝ) : Deal W :=
  ∑ j, heatTap W (T.start h) (digits W.p 1 (a j))
    (ω.real (T.A j) * log (Nat.card (Word K W.p 1)) * chi W.δ (T.start h))

structure Layer (W : Web) (s : Set ℕ) (a b : T.Row K) : Prop extends T.Input W s a b where
  lit {h : ℝ} {i} {M : Model (W.B i)} :
    (T.ignition W a h).ask i M → ∀ j, Warm M (T.start h) (a j)
  worth {H h : ℝ} (ht : Temp X W H) (hh : 0 ≤ h) (he : h ≤ H) :
    (T.ignition W a h).budget + credit X W K H h ≤
    price W.δ ((T.ignition W a h).pool ⊓ fun M => Warm M H (T.clean W 1 a b))

variable {T} {a b : T.Row K} [Calibrated W]

lemma ignition_good (ha : Packet W s T.A a) (hh : 0 ≤ h) :
    (T.ignition W a h).Good s :=
  Deal.Good.sum (fun j _ => ((ha j).map _).heat_good (T.reg j).meas (T.start_nonneg hh)
    (log_range_le _))

lemma Layer.base (hx : T.Layer W s a b) (ht : Temp X W H) :
    credit X W K H 0 ≤
    price W.δ (fun M : Model (W.B W.z) => Warm M H (T.clean W 1 a b)) := by
  have h : (T.ignition W a 0).pool = ⊤ := by
    refine top_unique (fun M _ => (Deal.pool_sum ..).mpr (fun j _ => ?_))
    change Warm M (T.start 0) _
    rw [start,zero_mul,zero_div]
    exact M.tap_zero ((hx.anchor j).uses.map _)
  have hb : (T.ignition W a 0).budget = 0 := by
    simp [ignition, Deal.budget_sum, heatTap,tap,Deal.plain,start,chi.zero]
  simpa only [h,top_inf_eq,hb,zero_add] using hx.worth ht (h := 0) le_rfl ht.pos.le

private def gain (X : ℝ) (W : Web) (H h : ℝ) :=
  chi W.δ (H-h) - X⁻¹ ^ 100 * H

private def val (T : Rail X) (W : Web) (j : Fin T.n) (L H h : ℝ) :=
  ω.real (T.A j) * L * chi W.δ (T.start h) +
  ω.real (T.C j) * L * gain X W H h

private def both (T : Rail X) (W : Web) (j : Fin T.n)
    {F : Type} [Field F] [Finite F]
    (x y : Ω → F) (H h : ℝ) : Ctx (W.B W.z) :=
  (fun M => Warm M (T.start h) x) ⊓
  (fun M => Warm M H ((T.get j).chain T.m x y T.m))

private lemma field (T : Rail X) (src : FullPrice (W.B W.z) W.p) (j : Fin T.n)
    (F : Type) [Field F] [Finite F] [CharP F W.p.val] (hs : s.Infinite) :
    ∃ x y : Ω → F, Beam W s (T.A j) x ∧ Beam W s (T.D j) y ∧
    ∀ H h, Temp X W H → 0 ≤ h → h ≤ H →
      val T W j (log (Nat.card F)) H h ≤ price W.δ (both T W j x y H h) := by
  obtain ⟨i,hi⟩ := hs.nonempty
  obtain ⟨k,hk,hne⟩ := hs.exists_notMem_finset {i}
  have hx := Bright.leaf (W:=W) (T.reg j) F hi
  refine ⟨_,_,hx.toBeam,Beam.leaf (T.sep.region j) _ hk, ?_⟩
  intro H h ht hh he
  rw [val,← hx.heat_price (T.start_nonneg hh)]
  rw [← le_sub_iff_add_le']
  exact src.bound (T.good _) T.pos T.le ht.pos ht.lo ht.hi hh he F
    (Ne.symm (by simpa using hne))

private lemma both_factor (hx : T.Input W s a b) {F : Type} [Field F] [Finite F]
    (j : Fin T.n) (e : Word K W.p 1 →+* F)
    (hH : 0 ≤ H) (M) (hp : (T.ignition W a h).pool M)
    (hw : Warm M H (T.clean W 1 a b)) :
    both T W j (e ∘ digits W.p 1 (a j)) (e ∘ digits W.p 1 (b j)) H h M := by
  have ha := (hx.anchor j).map (e ∘ red K W.p 1)
  have hb := (hx.drive j).map (e ∘ red K W.p 1)
  have hE := boost_nonneg T.large hH T.m
  have g := (hx.path (M:=M) 1 j hE).map e
  have f := chain_path (T.good j) T.le hE ha.uses hb.uses (ha.typed _ M) (hb.typed _ M)
  have hy := f.compare (T.good _) T.le hE g
    (by erw [Template.chain,line_zero,sub_self]; exact Warm.zero)
    (by erw [sub_self]; exact Warm.zero) le_rfl
  rw [trail_boost T.large] at hy
  constructor
  · have hj : Warm M (T.start h) (digits W.p 1 (a j)) :=
      (Deal.pool_sum ..).mp hp j (Finset.mem_univ _)
    exact hj.map e
  · have hw' : Warm M H (e ∘ T.line W 1 a b j T.m) := (hx.extract hH hw j).map e
    simpa only [sub_add_cancel] using! hy.add hw'

private lemma recovered (T : Rail X) (ht : Temp X W H) (hh : 0 ≤ h) (he : h ≤ H) :
    chi W.δ (H-h) - 3 * X⁻¹ ^ 100 * H ≤
    (∑ j, ω.real (T.C j)) * gain X W H h := by
  have b : chi W.δ (H-h) ≤ 2*H := calc
    _ ≤ chi W.δ H := chi.mono W.nonneg (sub_nonneg.mpr he) (sub_le_self _ hh)
    _ ≤ 2*H := by
      rw [chi.mul,mul_comm]
      gcongr
      · exact ht.pos.le
      linarith only [ht.hi]
  have e : 0 ≤ 1 - ∑ j, ω.real (T.C j) := sub_nonneg.mpr T.mass_home.2
  have e' : 1 - ∑ j, ω.real (T.C j) ≤ X⁻¹ ^ 100 := sub_le_comm.mp T.mass_home.1
  have g := mul_le_mul_of_nonneg_left b e
  have f := mul_le_mul_of_nonneg_right e' ht.pos.le
  have k := mul_nonneg e (mul_nonneg (T.large.ip_pos 100).le ht.pos.le)
  unfold gain
  linarith only [g,f,k]

private lemma pay (crt : CRT K W.p) [Fintype crt.I]
    (ht : Temp X W H) (hh : 0 ≤ h) (he : h ≤ H) :
    (T.ignition W a h).budget + credit X W K H h ≤
    ∑ j, ∑ i, val T W j (log (Nat.card (crt.F i))) H h := by
  have e : log (Nat.card (Word K W.p 1)) = ∑ i, log (Nat.card (crt.F i)) := by
    rw [Nat.card_congr crt.equiv.toEquiv,Nat.card_pi,Nat.cast_prod,log_prod]
    intro i _; exact (Nat.cast_pos.mpr Nat.card_pos).ne'
  rw [ignition,Deal.budget_sum]
  simp only [val,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,← e,
    heatTap,tap,Deal.plain]
  apply add_le_add le_rfl
  rw [credit,word_card,pow_one,Nat.cast_pow,log_pow]
  have q : 0 ≤ K.d * W.L := mul_nonneg (Nat.cast_nonneg _) W.L_pos.le
  refine (mul_le_mul_of_nonneg_left (recovered T ht hh he) q).trans_eq ?_
  unfold Web.L
  ring

lemma layer (T : Rail X) (src : Source W K) (hs : s.Infinite)
    {v : ℝ} (rep : Reps K W.p 1 v) :
    ∃ a b : T.Row K, T.Layer W s a b ∧ (∀ j, Fits (a j) v) ∧ (∀ j, Fits (b j) v) := by
  obtain ⟨crt⟩ := src.split
  obtain ⟨v',hv,fv⟩ := rep
  let := Fintype.ofFinite crt.I
  obtain ⟨s',hs',hi,hd⟩ := split_many hs (Fin T.n × crt.I)
  choose x y hx hy hp using fun j i => field T src.full j (crt.F i) (hi (j,i))
  let g := v' ∘ crt.equiv.symm
  let a : T.Row K := fun j w => g (fun i => x j i w)
  let b : T.Row K := fun j w => g (fun i => y j i w)
  have ci : T.Input W s a b :=
    ⟨fun j => ((Beam.combines (T.reg j)).pi _ (fun i => (hx j i).mono (hs' _))).map g,
     fun j => ((Beam.combines (T.sep.region j)).pi _ (fun i => (hy j i).mono (hs' _))).map g⟩
  refine ⟨a,b,⟨ci,?_,?_⟩,fun _ _ => fv _,fun _ _ => fv _⟩
  · intro h i M hm j
    have e : a j = v' ∘ digits W.p 1 (a j) := funext fun _ => (congrArg v' (hv _)).symm
    have hw : Warm M _ (digits W.p 1 (a j)) :=
      (Deal.ask_sum ..).mp hm j (Finset.mem_univ _)
    rw [e]
    exact hw.map v'
  intro H h ht hh he
  let B j i := both T W j (x j i) (y j i) H h
  refine (pay crt ht hh he).trans ?_
  apply le_trans (b := ∑ p : Fin T.n × crt.I, price W.δ (B p.1 p.2))
  · rw [Fintype.sum_prod_type]
    gcongr with j i
    exact hp j i H h ht hh he
  apply price_ge_sum W.nonneg hd _
    ((ignition_good ci.anchor hh).pool.inf (Warm.usesCtx (ci.uses 1)))
  · rintro M hM ⟨j,i⟩
    let e := (Pi.evalRingHom crt.F i).comp crt.equiv.toRingHom
    have eg z : e (red K W.p 1 (g z)) = z i := by
      change crt.equiv (red K W.p 1 (v' (crt.equiv.symm z))) i = _
      rw [hv,crt.equiv.apply_symm_apply]
    have ha : e ∘ digits W.p 1 (a j) = x j i := funext (fun _ => eg _)
    have hb : e ∘ digits W.p 1 (b j) = y j i := funext (fun _ => eg _)
    simpa only [ha,hb] using both_factor ci j e ht.pos.le M hM.1 hM.2
  · rintro ⟨j,i⟩
    exact (Warm.usesCtx (hx j i).uses).inf
      (Warm.usesCtx ((T.get j).uses_chain _ (hx j i).uses (hy j i).uses _))

end Rail
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
