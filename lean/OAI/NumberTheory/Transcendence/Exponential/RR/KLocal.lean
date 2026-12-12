module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KPush
public import OAI.NumberTheory.Transcendence.Exponential.RR.KSmart
public import OAI.NumberTheory.Transcendence.Curves.Taylor.WindowKit
import OAI.NumberTheory.Transcendence.Curves.Taylor.Change
import OAI.NumberTheory.Transcendence.Curves.RCost.SplitMap
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Budget

/-!
# Packet bounds
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open PowerSeries Real Arith

variable {k : Type} [Field k] [NumberField k] [Algebra k qbar]
local notation "ι" => algebraMap k qbar

/-- Finding a cheap extension. -/
lemma cheap {f : Emb qbar → ℝ} {B : ℝ} (h : Emb.Budget f B) (w : Emb k) :
    ∃ v : Emb qbar, v.comap ι = w ∧ f v ≤ B * Module.finrank ℚ k + 1 := by
  classical
  by_contra! bad
  obtain ⟨p,σ⟩ := w
  let c := B * Module.finrank ℚ k + 1
  have c0 : 0 ≤ c := add_nonneg (mul_nonneg h.cost_nonneg (Nat.cast_nonneg _)) zero_le_one
  let g (x : Emb k) := if x = ⟨p,σ⟩ then c else 0
  have b : Emb.Budget (fun v => g (v.comap ι)) B := h.of_le
    (fun v => by unfold g; split <;> simp [c0])
    (fun v => by unfold g; split; exact (bad v ‹_›).le; exact h.nonneg v)
  have le := (Emb.contribution_le_mean p b.light b.nonneg).trans b.mean_le
  rw [Emb.contribution_comap,Emb.contribution_apply,Emb.localMean_eq_expect,
    Fintype.expect_eq_sum_div_card] at le
  simp [g] at le

  rw [NumberField.Embeddings.card, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at le
  linarith

variable {L : Line k} {Y : Cover L}
local notation "A" => Y.tensor qbar
local notation "u" => Y.tensorChange qbar

structure At (a b : k) (x : Y) (w : Emb k) (e : ℝ) : Prop where
  spectral : Y.spectral w.hom x ≤ exp e
  jets (c) (hc : c ∈ ({a,b} : Set k)) (y : Y.Fiber w.hom (w.hom c)) (i : ℕ) :
    ‖coeff i (Y.taylor y.val x)‖ ≤ exp (((i : ℝ) + 1) * e)

variable {a b : k} {x : Y} {e : ℝ}

omit [NumberField k] [Algebra k qbar] in
lemma At.mono {w e'} (h : At a b x w e) (le : e ≤ e') :
    At a b x w e' :=
  ⟨h.spectral.trans (by gcongr), fun c hc y i => (h.jets c hc y i).trans (by gcongr)⟩

omit [NumberField k] in
lemma At.jet {v : Emb qbar} (h : At a b x (v.comap ι) e) (c) (hc : c ∈ ({a,b} : Set k))
    (y : Sheets Y c) (i : ℕ) :
    v.abv (coeff i (Y.taylor y.val x)) ≤ exp (((i : ℝ) + 1) * e) := by
  simpa only [Cover.coeff_taylor] using! h.jets c hc (Y.pushFiber v.hom y) i

lemma spectral {Ω : Type} [NormedField Ω] (v : qbar →+* Ω) (hx : x ∈ Y.reg) :
    (A).spectral v (u x) = Y.spectral (v.comp ι) x := by
  refine le_antisymm (Cover.spectral_le (Y.spectral_nonneg ..) fun p hp => ?_)
    (Cover.spectral_le ((A).spectral_nonneg ..) fun p hp => ?_)
  · exact Cover.le_spectral hx ((u).pt v p) (by simpa)
  · obtain ⟨q,rfl⟩ := ((u).pt v).surjective p
    exact Cover.le_spectral ((u).reg_iff.mpr hx) q (by simpa using hp)

variable {n : ℕ}
lemma estimate (hx : x ∈ Y.W n)
    {v : Emb qbar} {s : ℝ} (hs : 0 ≤ s)
    (win : ∀ c ∈ ({a,b} : Set k), (A).Window (ι c) v s)
    (he : 0 ≤ e)
    (jet : ∀ (y : Sheets Y a) (i : ℕ), i < n + 1 →
      v.abv (coeff i (Y.taylor y.val x)) ≤ exp e) :
    At a b x (v.comap ι) (2 * (n+1 : ℝ) * s + e) := by
  have pole := (u).W_iff.mpr hx
  have bound : (A).spectral v.hom (u x) ≤ exp (((n:ℝ)+1)*s) * exp e := by
    refine (win a (by simp)).bound pole (exp_pos _).le ?_
    rintro ⟨p,i⟩
    change v.abv (coeff i ((A).taylor p.val (u x))) ≤ _
    rw [(u).taylor_map]
    exact jet ((u).fiber _ _ p) i i.isLt
  rw [← exp_add] at bound
  constructor
  · rw [spectral _ hx.1] at bound
    exact bound.trans (exp_le_exp.mpr (by nlinarith))
  intro c hc y i
  obtain ⟨z,rfl⟩ := (Y.bijective_pushFiber («ι» := ι) (x := ι c) v.hom).surjective y
  obtain ⟨p,rfl⟩ := ((u).fiber (.id _) _).surjective z
  have h := (win c hc).coeff_le pole p i
  rw [(u).taylor_map,Cover.coeff_taylor] at h
  rw [Cover.coeff_taylor]
  refine (h.trans (mul_le_mul_of_nonneg_left bound (exp_pos _).le)).trans ?_
  rw [← exp_add,exp_le_exp]
  have : 0 ≤ i * ((2*(n:ℝ)+1)*s+e) := by positivity
  linarith only [this]

variable {p : ℕ} [Fact p.Prime]

lemma unit_norm {g : ℕ} (h : ¬ p ∣ g) : ‖(g : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] _), norm_algebraMap, norm_one, mul_one,
    Padic.norm_natCast_eq_one_iff]
  exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr h

public lemma disk [Cover.DiskKit] (pos : Y.deg ≠ 0)
    (hc : Cohesive A) (hr : Rich A 1)
    (v : qbar →+* ℂ_[p]) (hp : ¬ p ∣ Y.deg)
    (x y : qbar) (hy : ‖v y - v x‖ < 1)
    (hd : ∀ z, ‖z - v x‖ < 1 → L.d.eval₂ (v.comp ι) z ≠ 0) :
    Y.DiskConnected ι v x y := by
  have reg := (hc.regular hr (by rwa [(u).deg])).change
    (.ofEquiv ((u).compare (Y.change ι)))
  exact Cover.DiskKit.connected reg.1 reg (by simpa using unit_norm hp) hy hd

variable [Cover.SpectralKit]

omit [Algebra k qbar] in
lemma spectral_completed {B : ℝ} (h : ∀ w : Emb k, Y.spectral w.hom x ≤ B)
    (hx : x ∈ Y.reg) (v : k →+* ℂ_[p]) :
    Y.spectral v x ≤ B := by
  let w := Emb.ofCompleted (some ⟨p,Fact.out⟩) v
  have := closureAt.isUltrametricDist (p := w.base) (by nofun)
  refine ((Cover.SpectralKit.finite Y v).congr (Cover.SpectralKit.finite Y w.hom)
    (fun x => ?_) hx).trans_le (h w)
  have eq : w.cHom = v := Emb.cHom_ofCompleted ..
  exact (congrArg norm (DFunLike.congr_fun eq.symm x)).trans (Emb.norm_cHom ..)

lemma controlled (hx : x ∈ Y.W (twist L))
    (pos : Y.deg ≠ 0) (hc : Cohesive A)
    {cost : Emb qbar → ℝ} (h : ∀ v, At a b x (v.comap ι) (cost v))
    {B : ℝ} (hb : ∀ w, At a b x w B) :
    Controlled Y a b B cost x := by
  refine ⟨hx,?_,fun v => (h v).jet,?_⟩
  · intro σ y
    exact ((Cover.SpectralKit.complex ..).growth hx y).trans
      (mul_le_mul_of_nonneg_right (hb ⟨none,σ⟩).spectral (by positivity))
  intro p hp' v hr hp c hl hd y i
  have spec : (A).spectral v (u x) ≤ exp B := by
    rw [spectral _ hx.1]
    exact spectral_completed (fun w => (hb w).spectral) hx.1 _
  have reg := hc.regular hr (by rwa [(u).deg])
  have disk := Cover.SpectralKit.diskFinite A v (reg.1.budget reg)
    (c := v (ι c)) zero_lt_one (fun z hz => by simpa only [Line.map, Polynomial.eval₂_map] using hd z hz)
  rw [(u).deg,unit_norm hp,one_pow,one_mul] at disk
  obtain ⟨q,hq⟩ := ((u).fiber v _).surjective (Y.pushFiber v y)
  have est := disk.cauchy (exp_pos B).le (x := u x) (fun y hy =>
    (Cover.le_spectral ((u).reg_iff.mpr hx.1) y (by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy.le hl))).trans spec) q i
  rw [one_pow,mul_one,(u).taylor_map,Cover.coeff_taylor] at est
  have ept : (u).pt v q.val = (Y.pushFiber v y).val := congrArg Subtype.val hq
  rw [ept] at est
  rw [Cover.coeff_taylor]
  exact est

section Series
omit [Cover.SpectralKit]

lemma conv {I : Type} [Fintype I] {p q : I → PowerSeries qbar}
    {v : Emb qbar} (he : 0 ≤ e) (ha : v.arch 1 ≤ e)
    (count : v.arch (log (Fintype.card I)) ≤ e)
    (hp : ∀ i j, v.abv (coeff j (p i)) ≤ exp (((j : ℝ)+1)*e))
    (hq : ∀ i j, v.abv (coeff j (q i)) ≤ exp (((j : ℝ)+1)*e))
    (m : ℕ) :
    v.abv (coeff m (∑ i, p i * q i)) ≤ exp (((m:ℝ)+1)*(4*e)) := by
  rw [map_sum]
  refine (v.abv_sum_le (a := (2*m+2)*e) ?_).trans (exp_le_exp.mpr (by
    rw [Finset.card_univ]; nlinarith))
  intro i _
  rw [coeff_mul]
  refine (v.abv_sum_le (a := (m+2)*e) ?_).trans ?_
  · rintro ⟨j,l⟩ h
    obtain rfl : j + l = m := by simpa using h
    rw [Nat.cast_add]
    exact (v.abv_mul_le (hp i j) (hq i l)).trans (exp_le_exp.mpr (by linarith))
  · rw [Finset.Nat.card_antidiagonal,Nat.cast_add,Nat.cast_one,exp_le_exp]
    have le := log_le_sub_one_of_pos (show (0:ℝ) < m+1 by positivity)
    unfold Emb.arch at *
    by_cases h : v.base = none <;> simp only [h,↓reduceIte] at ha ⊢ <;> nlinarith


lemma inverse {p : PowerSeries qbar} {v : Emb qbar} (he : 0 ≤ e) (ha : v.arch 1 ≤ e)
    (one : constantCoeff p = 1)
    (hp : ∀ j, v.abv (coeff j p) ≤ exp (((j : ℝ)+1)*(4*e))) (m : ℕ) :
    v.abv (coeff m p⁻¹) ≤ exp (m * (10*e)) := by
  induction m using Nat.strong_induction_on with | h m ih =>
  rw [coeff_inv, one, inv_one]
  split
  · simp [*]
  rw [neg_one_mul,AbsoluteValue.map_neg, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]
  simp only [Prod.swap_prod_mk,lt_self_iff_false,↓reduceIte,add_zero]
  suffices ∀ r ≤ m, v.abv (∑ j ∈ Finset.range r,
      if j < m then coeff (m-j) p * coeff j p⁻¹ else 0) ≤
      exp ((8*m+2*r)*e) by
    exact (this _ le_rfl).trans (exp_le_exp.mpr (by linarith))
  intro r hr
  induction r with
  | zero => simpa using (exp_pos _).le
  | succ r rec =>
    rw [Finset.sum_range_succ,ite_eq_left (show r < m from hr)]
    refine (v.abv_add_le (rec (by omega))
      ((v.abv_mul_le (hp _) (ih r hr)).trans ?_)).trans ?_
    · rw [Nat.cast_sub (by omega),exp_le_exp]
      nlinarith [show (r:ℝ)+1 ≤ m by exact_mod_cast hr]
    · have le : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
      rw [Nat.cast_succ,exp_le_exp]
      linarith [v.arch_mono le]
end Series

variable {H R B : ℝ}

structure Factor (a b : k) (f : Emb qbar → ℝ) (x : Y) : Prop where
  pole : x ∈ Y.W (twist L)
  est : ∀ v, At a b x (v.comap ι) (f v)

lemma pack (pos : Y.deg ≠ 0) (hc : Cohesive A)
    (sheets : ∀ c ∈ ({a,b} : Set k), Nonempty (Sheets Y c))
    (d : Seed Y)
    (normed : d.D.eval a = 1) (diag : Diagonal d.f d.g d.D)
    (count : log (Fintype.card d.I) ≤ R) (hr : 0 ≤ R) (hr' : R ≤ H)
    {f : Emb qbar → ℝ} (hf : Emb.Budget f H)
    (arch : ∀ v : Emb qbar, v.arch (R+1) ≤ f v)
    (left : ∀ i, Factor a b f (d.f i)) (right : ∀ i, Factor a b f (d.g i))
    (high : 10 * (H * Module.finrank ℚ k + 1) ≤ B) :
    ∃ p : Packet Y a b B, p.seed = d := by
  set C := H * Module.finrank ℚ k + 1
  have hc' : H + 1 ≤ C := add_le_add_left (le_mul_of_one_le_right hf.cost_nonneg
    (by exact_mod_cast Module.finrank_pos)) _
  let g v := min (f v) C
  have hg : Emb.Budget g H := hf.of_le
    (fun v => le_min (hf.nonneg v) (by linarith)) fun _ => min_le_left ..
  have all {x : Y} (h : Factor a b f x) (w : Emb k) : At a b x w C := by
    obtain ⟨v,rfl,le⟩ := cheap hf w
    exact (h.est v).mono le
  have atg {x : Y} (h : Factor a b f x) (v) : At a b x (v.comap ι) (g v) := by
    rcases min_choice (f v) C with eq|eq <;> unfold g <;> rw [eq]
    · exact h.est v
    · exact all h _
  have ctrl {x : Y} (h : Factor a b f x) :
      Controlled Y a b B (fun v => 10 * g v) x :=
    controlled h.pole pos hc
      (fun v => (atg h v).mono (by linarith [hg.nonneg v]))
      (fun w => (all h w).mono (by linarith))
  have a1 (v : Emb qbar) {r} (le : r ≤ R + 1) : v.arch r ≤ g v := by
    refine le_min ((v.arch_mono le).trans (arch v)) ?_
    unfold Emb.arch
    split <;> linarith
  have sc (v : Emb qbar) (c) (h : c ∈ ({a,b} : Set k)) (i : ℕ) :
      v.abv (coeff i (scal c d.D)) ≤ exp (((i : ℝ)+1)*(4*g v)) := by
    obtain ⟨p⟩ := sheets c h
    have eq := diag.series p p
    rw [ite_eq_left rfl] at eq
    rw [← eq]
    exact conv (hg.nonneg v) (a1 v (by linarith)) (a1 v (by linarith))
      (fun j => (atg (left j) v).jet c h p)
      (fun j => (atg (right j) v).jet c h p) i
  refine ⟨{ d with
    count := (log_le_iff_le_exp (by positivity)).mp (by linarith)
    normed := normed
    diagonal := fun _ _ => diag.eval
    series := fun _ => diag.series
    cost := fun v => 10 * g v
    budget := (hg.mul (by norm_num)).mono (by linarith)
    bound := fun v => (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)).trans high
    left := fun i => ctrl (left i)
    right := fun i => ctrl (right i)
    scalar := ?_
    inverse := ?_ },rfl⟩
  · intro v c h i
    exact (sc v c h i).trans (exp_le_exp.mpr (by nlinarith [hg.nonneg v]))
  · intro v i
    refine (inverse (hg.nonneg v) (a1 v (by linarith)) (by simp [normed])
      (sc v a (by simp)) i).trans (exp_le_exp.mpr (by linarith [hg.nonneg v]))

@[expose] public def Draft.seed (d : Draft Y) (a : k) : Seed Y :=
  { d with
    f := fun i => (d.D.eval a)⁻¹ • d.f i
    D := Polynomial.C (d.D.eval a)⁻¹ * d.D }

@[expose] public def price (k : Type) [Field k] [NumberField k] (n : ℕ) (R W : ℝ) : ℝ :=
  10 * ((2 * (n+1) * W + (3*R + (R+1))) * Module.finrank ℚ k + 1)

public lemma packet (pos : Y.deg ≠ 0) (hc : Cohesive A)
    (sheets : ∀ c ∈ ({a,b} : Set k), Nonempty (Sheets Y c))
    {d : Draft Y} (h : Sound a n d R)
    (hr : 0 ≤ R) (le : n ≤ twist L)
    {s : Emb qbar → ℝ} {W : ℝ} (hs : Emb.Budget s W)
    (win : ∀ c ∈ ({a,b} : Set k), ∀ v, (A).Window (ι c) v (s v))
    (high : price k n R W ≤ B) :
    ∃ p : Packet Y a b B, p.seed = d.seed a := by
  let m (_ : Unit) := ι (d.D.eval a)⁻¹
  let t (v : Emb qbar) := v.logsAff m
  have ht : Emb.Budget t (3*R) := (Emb.budget_logsAff (Set.finite_range m)).mono (by
    change height (ι _) ≤ _
    rw [map_inv₀,height_inv]
    obtain ⟨p⟩ := sheets a (by simp)
    exact (Emb.budget_arch (by positivity)).height_le (fun v => by simpa using h.center p v))
  have arch := Emb.budget_arch (K := qbar) (show 0 ≤ R+1 by positivity)
  have learch (v : Emb qbar) : Gauge.arch v R ≤ v.arch (R+1) := by
    rw [Gauge.arch_emb]
    exact v.arch_mono (by linarith)
  refine pack pos hc sheets _ ?_ (Diagonal.divide h.diagonal _) h.count hr ?_
    ((hs.mul (by positivity)).add (ht.add arch)) ?_ ?_ ?_ high
  · simp [Draft.seed,h.ne]
  · exact le_add_of_nonneg_of_le (mul_nonneg (by positivity) hs.cost_nonneg) (by linarith)
  · exact fun v => le_add_of_nonneg_of_le (mul_nonneg (by positivity) (hs.nonneg v))
      (le_add_of_nonneg_left (ht.nonneg v))
  · intro i
    have pole := (Y.W n).smul_mem (d.D.eval a)⁻¹ (h.left i).1
    refine ⟨Y.W_mono (by exact_mod_cast le) pole,fun v =>
      estimate pole (hs.nonneg v) (fun c hc => win c hc v)
        ((ht.add arch).nonneg v) ?_⟩
    intro y j hj
    rw [Cover.taylor_smul,map_smul,smul_eq_mul]
    exact v.abv_mul_le (v.abv_le_exp_logsAff (Set.finite_range m) ())
      (((h.left i).2 y j hj v).trans (exp_le_exp.mpr (learch v)))
  · intro i
    have pole := (h.right i).1
    refine ⟨Y.W_mono (by exact_mod_cast le) pole,fun v =>
      estimate pole (hs.nonneg v) (fun c hc => win c hc v)
        ((ht.add arch).nonneg v) ?_⟩
    intro y j hj
    exact ((h.right i).2 y j hj v).trans (exp_le_exp.mpr
      (le_add_of_nonneg_of_le (ht.nonneg v) (learch v)))

end OAI.NumberTheory.Transcendence.Exponential.RR.K
