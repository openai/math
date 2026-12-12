module

public import OAI.NumberTheory.Transcendence.Tensor.SensorTwo.Bounds
import OAI.NumberTheory.Transcendence.Arith.Place.Product
import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerStep
import OAI.NumberTheory.Transcendence.Arith.Adelic.Basic

/-!
# Arithmetic propagation for the two-gate sensor

We spend multiplicity to propagate backwards across approximate defeats at various places.
The product formula step itself is shared with the single-gate sensor.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.SensorTwo

open Arith Arith.Emb OAI.NumberTheory.Transcendence.Tensor.Dual Filter
open Real (exp)

namespace Shape

variable {p : Levels} {s : Shape p} {m n : ℕ} {f : s.Probe n}
variable {θ θ' r : ℝ}

/-- Approximate defeat, precision in natural-log units. -/
def Paid {K : Type} [NormedField K] (f : s.Probe n) (θ r P : ℝ)
    (g : Bool → s.Gates K) : Prop :=
  ∃ g' : Bool → s.Gates K, Loss f θ r g' ∧
    ∀ j i a b, ‖g j i a b - g' j i a b‖ ≤ exp (-P)

lemma Paid.map {K L : Type} [NormedField K] [NormedField L] [Infinite K]
    {P : ℝ} {g : Bool → s.Gates K} (h : Paid f θ r P g)
    (φ : K →+* L) (hφ : ∀ x, ‖φ x‖ = ‖x‖) :
    Paid f θ r P (fun j => gmap φ (g j)) := by
  obtain ⟨g', h, hP⟩ := h
  refine ⟨_, h.map φ, fun j i a b => ?_⟩
  simp only [gmap, Matrix.map_apply]
  rw [← map_sub,hφ]
  exact hP j i a b

section

variable {K : Type} [Field K] {g : Bool → s.Gates K}

/-- Placewise bound. -/
structure Envelope (m : ℕ) (g : Bool → s.Gates K) (H : Emb K → ℝ) : Prop where
  light : light H
  base (v) : v.arch (p.A*m*2) ≤ H v
  upper (v) : ∀ j i a b, ‖v.cHom (g j i a b)‖ ≤ exp (H v)

lemma Envelope.map {H : Emb K → ℝ} {L : Type} [Field L] (φ : K →+* L)
    (h : Envelope m g H) :
    Envelope m (fun j => gmap φ (g j)) (H ∘ comap φ) where
  light := h.light.comap φ
  base v := h.base (v.comap φ)
  upper v := h.upper (v.comap φ)

lemma Envelope.factor (hb : s.Bounds m) {H : Emb K → ℝ} (he : Envelope m g H)
    (v : Emb K) (x : K → K) (hx : ∀ a, IsOfFinOrder (x a))
    (i : Bool) (F : s.Factor i K) (hn : F.k ≤ Fintype.card (s.Col i))
    (a : s.Row i) (b : s.Col i) :
    ‖v.cHom ((F.map x).val a b)‖ ≤ exp (H v) := by
  have one (z) : ‖v.cHom (x z)‖ = 1 :=
    (v.cHom.toMonoidHom.isOfFinOrder (hx z)).norm_eq_one
  rw [Factor.val, Matrix.mul_apply, map_sum]
  apply le_trans _ (Real.exp_le_exp.mpr (he.base v))
  rw [show v.arch (p.A*m*2) = v.arch 1 * (p.A*m*2) + 0 by unfold arch; split <;> ring]
  apply (ArchCost.emb v).sum
  · rw [Finset.card_univ,Fintype.card_fin]
    have bound := (Nat.cast_le (α := ℝ)).mpr hn |>.trans (hb.col i)
    rw [Levels.D_pow] at bound
    norm_num at bound
    exact bound.trans (two_rpow_le_exp (by linarith [hb.A_mul]))
  · intro j _
    rw [map_mul, norm_mul]
    change ‖v.cHom (x (F.a a j))‖ * ‖v.cHom (x (F.b j b))‖ ≤ exp 0
    rw [one, one, mul_one, Real.exp_zero]

private lemma pack_paid (v : Emb K) (P : ℝ)
    (hp : Paid f θ r P (fun j => gmap v.cHom (g j)))
    (c : Bool → s.Gates K) (hc : ∀ j, s.Cost r (c j)) (t : Bool → s.Stops K) :
    ∃ z, Vanish f θ z ∧ ∀ a : s.Raw,
      ‖v.cHom (pack (fun j => g j + c j) t a) - z a‖ ≤ exp (-P) := by
  obtain ⟨g', hg, ha⟩ := hp
  refine ⟨_, hg _ (fun j => (hc j).map v.cHom) (tmap v.cHom ∘ t), ?_⟩
  rintro ⟨j, ⟨i,a,b⟩|⟨x,a,b⟩⟩
  · simp only [pack, Pi.add_apply, Matrix.add_apply, gmap,
      Matrix.map_apply, map_add, add_sub_add_right_eq_sub]
    exact ha j i a b
  · simp only [pack, Function.comp_apply, tmap, sub_self, norm_zero]
    exact (Real.exp_pos _).le

/-- Backward transfer, charging the place premiums in total. -/
lemma Loss.step_alg [CharZero K] [Algebra.IsAlgebraic ℚ K] [IsAlgClosed K]
    (hb : s.Bounds m) (hf : ProbeOK m f)
    {H P : Emb K → ℝ}
    (he : Envelope m g H)
    (hP : light P) (hn : ∀ v, 0 ≤ P v)
    (hc : p.A*m*6 + p.R^5*m + 4 + (1 + mean K H) < (θ'-θ)*mean K P)
    (hp : ∀ v : Emb K, 0 < P v → Paid f θ' r (P v) (fun j => gmap v.cHom (g j))) :
    Loss f θ r g := by
  have hcard : Fintype.card s.Raw ≤ exp (p.A*m*6) := by
    refine hb.raw.trans ?_
    rw [Levels.D_pow]
    norm_num
    exact two_rpow_le_exp (by linarith [hb.A_mul])
  have nonneg (v : Emb K) : 0 ≤ v.arch 1 + H v :=
    add_nonneg (v.arch_nonneg zero_le_one)
      ((v.arch_nonneg (by linarith [hb.A_mul] : 0 ≤ p.A*m*2)).trans (he.base v))
  apply Loss.of_map (RingHom.id K)
  apply Loss.of_grid _ (infinite_roots K)
  intro F hk hr t b x hx
  have one (v : Emb K) (a) : ‖v.cHom (x a)‖ ≤ exp (v.arch 1 + H v) :=
    le_trans (v.cHom.toMonoidHom.isOfFinOrder (hx a)).norm_eq_one.le
      (Real.one_le_exp_iff.mpr (nonneg v))
  refine PairVanishes.step (θ' := θ') hf.positive hcard hf.height
    ((light_arch 1).add he.light) hP hn ?_ (fun v _ => one v _) ?_ ?_
  · rintro v ⟨j, ⟨i,a,b⟩ | ⟨i,a,b⟩⟩
    · simp only [pack, Pi.add_apply, Matrix.add_apply, map_add]
      exact (ArchCost.emb v).add (he.upper v j i a b) (he.factor hb v x hx i _ (hk j i) a b)
    · exact one v _
  · rw [mean_add, mean_arch]; exact hc
  intro v hv
  let c j := error (fun i => (F j i).map x)
  let a := pack (fun j => g j + c j) (tmap x ∘ t)
  obtain ⟨z,hz,he⟩ := pack_paid v _ (hp v hv) c
    (fun j => cost_error _ (hr j)) (tmap x ∘ t)
  refine ⟨v.cHom ∘ a - z, fun i =>
    (he i).trans (Real.exp_le_exp.mpr (by linarith [nonneg v])), ?_⟩
  rw [sub_sub_cancel]
  exact fun _ => hz _

lemma Loss.step [NumberField K]
    (hb : s.Bounds m) (hf : ProbeOK m f)
    {H P : Emb K → ℝ}
    (he : Envelope m g H)
    (hP : light P) (hn : ∀ v, 0 ≤ P v)
    (hc : p.A*m*6 + p.R^5*m + 4 + (1 + mean K H) < (θ'-θ)*mean K P)
    (hp : ∀ v : Emb K, 0 < P v → Paid f θ' r (P v) (fun j => gmap v.cHom (g j))) :
    Loss f θ r g := by
  let i := (IsAlgClosed.lift : K →ₐ[ℚ] qbar).toRingHom
  apply Loss.of_map i
  refine Loss.step_alg (θ' := θ') hb hf (he.map i) (hP.comap i) (fun _ => hn _) ?_
    (fun v hv => hp (v.comap i) hv)
  rw [Function.comp_def, mean_comap i he.light, mean_comap i hP]
  exact hc

end

section
open MvPolynomial

variable {E : Type} [Field E]

private lemma height_eval {W degree : ℕ} {ι : Type} (P : MvPolynomial ι E)
    (hd : P.totalDegree ≤ degree)
    (w : Emb E) {h : ℝ} (hn : 0 ≤ h)
    (hh : if w.base = none then
       ∑ t ∈ P.support, w.abv (P.coeff t) ≤ 2^h else
       ∀ t, w.abv (P.coeff t) ≤ 2^h)
    {x : ι → ℤ} (hx : ∀ i, |x i| ≤ W) (hW : 0 < W)
    {L : ℝ} (hL : (W:ℝ)^degree ≤ exp L) :
    ‖eval₂Hom w.cHom (fun i => (x i : completedAt w.base)) P‖ ≤ exp (h + w.arch L) := by
  change ‖eval₂ w.cHom (fun i => (x i : completedAt w.base)) P‖ ≤ _
  rw [eval₂_eq, arch]
  split
  · rename_i hw
    rw [ite_eq_left hw] at hh
    have hc (i) : ‖(x i : completedAt w.base)‖ ≤ W := by
      apply le_trans _ (show |(x i : ℝ)| ≤ W by exact_mod_cast hx i)
      simpa [Int.norm_eq_abs] using norm_zsmul_le (x i) (1 : completedAt w.base)
    rw [Real.exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (hh.trans (two_rpow_le_exp hn)) (Real.exp_pos L).le)
    rw [Finset.sum_mul]
    refine norm_sum_le_of_le _ (fun t ht => ?_)
    rw [norm_mul, norm_cHom, norm_prod]
    apply mul_le_mul_of_nonneg_left _ (w.abv.nonneg _)
    simp only [norm_pow]
    apply le_trans _ ((pow_le_pow_right₀
      (show (1:ℝ) ≤ W by exact_mod_cast hW) ((le_totalDegree ht).trans hd)).trans hL)
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    gcongr; exact hc _
  · rename_i hw
    rw [ite_eq_right hw] at hh
    rw [add_zero]
    have := completedAt.isUltrametricDist hw
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le
      (fun t _ => ?_)
    rw [norm_mul, norm_cHom, norm_prod]
    apply le_trans _ ((hh t).trans (two_rpow_le_exp hn))
    apply mul_le_of_le_one_right (w.abv.nonneg _)
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => ?_)
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one ..)

lemma Envelope.of_family [NumberField E]
    {F : s.Family E} {W degree : ℕ} {H : ℝ}
    (hb : s.Bounds m)
    (hd : F.Degree degree)
    (hh : F.Height m H)
    {x : Bool → F.Param → ℤ} (hx : ∀ j a, |x j a| ≤ W)
    (hW : 0 < W) (hs : (W : ℝ)^degree ≤ p.D m) :
    ∃ Ψ, Envelope m (F.test x) Ψ ∧ 1 + mean E Ψ ≤ H*m + p.A*m*10 := by
  obtain ⟨h,hn,hsum,ht,hv⟩ := hh
  refine ⟨fun w => h w.base + w.arch (p.A*m*2),
    ⟨(light.comp_base hsum).add (light_arch _),
      fun _ => le_add_of_nonneg_left (hn _), ?_⟩, ?_⟩
  · intro w j i a b
    change ‖gmap w.cHom (F.test x j) i a b‖ ≤ _
    rw [F.gmap_test]
    apply height_eval _ (hd i a b) _ (hn _) (hv w i a b) (hx j) hW
    refine (hs.trans (two_rpow_le_exp (by linarith [hb.A_mul] : 0 ≤ p.A*m))).trans ?_
    exact Real.exp_le_exp.mpr (by linarith [hb.A_mul])
  · have eq : mean E (fun w => h w.base) = ∑' v, h v := by
      apply mean_eq_of_hasSum
      simpa [contribution_apply] using hsum.hasSum
    rw [mean_add, mean_arch, eq]
    linarith [hb.A_mul]
end

variable {E : Type} [Field E] [NumberField E]

lemma Loss.step_places (hb : s.Bounds m) (hf : ProbeOK m f)
    {g : Bool → s.Gates E} {H : Emb E → ℝ}
    (he : Envelope m g H)
    {P : ℝ} (hn : 0 ≤ P) {free : Finset (Place E)}
    (hc : p.A*m*6 + p.R^5*m + 4 + (1 + mean E H) <
      (θ'-θ) * ((∑ w ∈ free, w.weight) * P))
    (hp : ∀ w ∈ free, Paid f θ' r P
      (fun j => gmap (algebraMap E w.Completion) (g j))) :
    Loss f θ r g := by
  classical
  let b (w : Place E) := if w ∈ free then P else 0
  have hbfin : Function.HasFiniteSupport b :=
    (Finset.finite_toSet free).subset (fun w h => by
      by_contra hw
      exact h (ite_eq_right hw))
  refine Loss.step (θ' := θ') hb hf he (light_place b hbfin)
    (fun _ => by unfold b; split <;> simp [hn]) ?_ ?_
  · rw [mean_place b hbfin, finsum_eq_sum_of_support_subset _ (s := free)]
    · simp [b, ← Finset.sum_mul]
      exact hc
    · intro w hw
      by_contra h
      change w ∉ free at h
      exact hw (by simp [b,h])
  intro v hv
  have hw : v.place ∈ free := by by_contra h; simp [b,h] at hv
  have h := (hp _ hw).map (v.place.extend v.cHom (by intro x; simp))
    (v.place.norm_extend _ _)
  rw [show b v.place = P from ite_eq_left hw]
  convert h using 1
  ext
  simp [gmap]

/-! ## Consuming one test in the game -/

def Defeated (f : s.Probe n) (θ r : ℝ) (F : s.Family E) : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (σ : E →+* K) (x : Bool → F.Param → K),
    Loss f θ r (fun i => F.specialize σ (x i))

lemma Loss.paid {K : Type} [NormedField K]
    {g g' : Bool → s.Gates K} {r' prec : ℝ}
    (h : Loss f θ (r+r') g') (hg : ∀ i, s.Close r' prec (g i) (g' i))
    (hn : 0 ≤ prec) : Paid f θ r (prec / 2) g := by
  choose c hc he using hg
  refine ⟨_, h.add hc, fun j i a b => (he j i a b).trans ?_⟩
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right log_two_half hn]

omit [NumberField E] in
lemma Move.paid {more : ℝ → s.Family E → Prop} {j : ℕ}
    {K : Type} [NormedField K] [CharZero K] {g : Bool → s.Gates K}
    (hb : s.Bounds m) (hf : ProbeOK m f)
    (ih : ∀ r F, more r F → Defeated f θ r F)
    {prec : ℝ} (hn : 0 ≤ prec)
    (hv : s.Move more j r prec g) :
    Paid f (1 / p.R^2) r (prec/2) g ∨ Paid f θ r (prec * j^2/2) g := by
  obtain ⟨r',_,hr,h|⟨F,σ,hm,h⟩⟩ := hv
  · choose g' hg hc using h
    exact Or.inl (((hf.terminal _ hg).mono hb.NM hr).paid hc hn)
  · choose x k hc using h
    exact Or.inr (((ih _ _ hm σ x).gauge hf.invariant k).paid hc (by positivity))

private lemma half_subset {X : Type} (wt : X → ℝ) (t : Finset X) {d : ℝ}
    (h : d ≤ ∑ w ∈ t, wt w) (P Q : X → Prop) (hor : ∀ w ∈ t, P w ∨ Q w) :
    (∃ u : Finset X, d/2 ≤ ∑ w ∈ u, wt w ∧ ∀ w ∈ u, P w) ∨
    (∃ u : Finset X, d/2 ≤ ∑ w ∈ u, wt w ∧ ∀ w ∈ u, Q w) := by
  classical
  by_cases hP : d/2 ≤ ∑ w ∈ t.filter P, wt w
  · exact Or.inl ⟨_,hP,fun _ hw => (Finset.mem_filter.mp hw).2⟩
  · refine Or.inr ⟨t.filter (fun w => ¬ P w), ?_, fun w hw => ?_⟩
    · linarith [Finset.sum_filter_add_sum_filter_not t P wt]
    obtain ⟨hw, hn⟩ := Finset.mem_filter.mp hw
    exact (hor w hw).resolve_left hn

lemma Stage.defeated {more : ℝ → s.Family E → Prop} {j degree W : ℕ}
    (hb : s.Bounds m) (hf : ProbeOK m f) (hj : 1 ≤ j)
    (hW : 0 < W) (hsize : W ≤ threshold m) (hs : (W:ℝ)^degree ≤ p.D m)
    (hgap : Budget.main p j + 2 * degree / W ≤ Budget.grid p j)
    (ih : ∀ r F, more r F → Defeated f (Budget.main p (j+1)) r F)
    {F : s.Family E}
    (h : s.Stage m degree j more r F) :
    Defeated f (Budget.main p j) r F := by
  suffices ht : ∀ x : Bool → F.Param → ℤ, (∀ i a, |x i a| ≤ W) →
      Loss f (Budget.grid p j) r (F.test x) by
    intro K _ _ σ x
    exact F.interpolate h.1 hW hgap ht σ x
  intro x hx
  obtain ⟨H,d,free,hH,hF,hd,hmass,hm⟩ := h.2 x
    (fun i a => le_trans (by exact_mod_cast hx i a) hsize)
  obtain ⟨Ψ,hΨ,hcost⟩ := Envelope.of_family hb h.1 hF hx hW hs
  let prec := p.R^20 * (1+H) / d * m
  have hp : 0 ≤ prec := by
    have : 0 ≤ H := zero_le_one.trans hH
    unfold prec
    positivity
  let pay θ u (w : Place E) := Paid f θ r (prec*u/2)
    (fun i => gmap (algebraMap E w.Completion) (F.test x i))
  have hor w (hw : w ∈ free) :
      pay (1/p.R^2) 1 w ∨ pay (Budget.main p (j+1)) (j^2) w := by
    simp only [pay, mul_one, F.gmap_test]
    exact Move.paid hb hf ih hp (hm w hw)
  have claim {θ u : ℝ} (hu : 0 ≤ u) (hg : Budget.unit p ≤ (θ-Budget.grid p j) * u)
      (hh : ∃ U : Finset (Place E), d/2 ≤ ∑ w ∈ U, w.weight ∧ ∀ w ∈ U, pay θ u w) :
      Loss f (Budget.grid p j) r (F.test x) := by
    obtain ⟨U,hU,hs⟩ := hh
    have nn : 0 ≤ prec*u/2 := by positivity
    refine Loss.step_places hb hf hΨ nn ?_ hs
    have hθ := pos_of_mul_pos_left ((Budget.pos hb.pValid).trans_le hg) hu
    exact lt_of_le_of_lt (add_le_add le_rfl hcost)
      ((Budget.room hb hg hd hH).trans_le
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU nn) hθ.le))
  rcases half_subset Place.weight free hmass _ _ hor with ht | ht
  · exact claim zero_le_one (by rw [mul_one]; exact Budget.terminal hb.pValid hj) ht
  · exact claim (sq_nonneg _) (Budget.bridge hb.pValid hj) ht

theorem eventually_defeated (p : Levels) (hp : p.Valid) (degree depth j : ℕ) (hj : 1 ≤ j) :
    ∀ᶠ m in atTop, ∀ (s : Shape p), s.Bounds m →
      ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (f : s.Probe n), ProbeOK m f →
      ∀ (r : ℝ) (F : s.Family E),
        s.Tree m degree depth j r F → Defeated f (Budget.main p j) r F := by
  induction depth generalizing j with
  | zero => simp [Tree]
  | succ d ih =>
    filter_upwards [Budget.boxes hp hj degree, ih (j+1) (by omega)] with
      m boxes ih s hb E _ _ n f hf r F htree
    obtain ⟨W,hW,hsize,hs,hgap⟩ := boxes
    rw [Tree] at htree
    exact htree.defeated hb hf hj hW hsize hs hgap (ih s hb E n f hf)

end Shape

open Shape

/-- Conclusion given the tensor input. -/
public theorem finish (hcore : ∀ {p : Levels} {s : Shape p} {m : ℕ}, s.Bounds m → s.Core m) :
    SensorPrinciple := by
  intro p hp degree depth
  filter_upwards [eventually_defeated p hp degree depth 1 le_rfl, eventually_bounds hp] with
    m h hb s hs E _ _ r F hg htree
  specialize hb s hs
  obtain ⟨σ,x,c,t,hc,hgood⟩ := hg
  obtain ⟨n,f,hf,ne⟩ := hcore hb (pack (fun i => F.specialize σ (x i) + c i) t) hgood
  have v := h s hb E n f hf r F htree σ x c hc t
  rw [Budget.first] at v
  exact ne (v 0 0 (by simp))

end OAI.NumberTheory.Transcendence.Tensor.SensorTwo
