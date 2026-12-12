module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Semantics
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Spec
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Compact
public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
import OAI.NumberTheory.Transcendence.Tensor.Flat.Barrier
import OAI.NumberTheory.Transcendence.Tensor.Dual.Multiplicity
import OAI.NumberTheory.Transcendence.Tensor.Dual.Separation
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval
import OAI.NumberTheory.Transcendence.Tensor.Dual.Symmetric

/-!
# Ordinary-flat tensor separator

Parallel to `Dual.Multiplicity`, but for ordinary flat prices
and with targets made of shared labels of any arity.

The critical inputs are the barrier with wire catalyst, via
upgrades, and compactness of price profiles.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Profile _root_.OAI.NumberTheory.Transcendence.Tensor.Dual
open scoped Classical

variable {t : Target} {W : Wires Plane} {B g d θ : ℝ} {n j : ℕ}

def cheapSpan (t : Target) (W : Wires Plane) (g : ℝ) (n : ℕ) :
    Submodule ℂ ((Fin n → t.Index) → ℂ) :=
  Submodule.span ℂ {f | IsSymmetric f ∧
    t.resource.Fair W n (t.cost - 7 * g / 16) f}

/-- Approximate flatness on the required tests, with defect. -/
def Test (t : Target) (W : Wires Plane) (g p : ℝ) : Prop :=
  ∀ v : Profile, v.Good → ∀ f, FTP t.layout f p →
    v.ρ t.layout f ≤ 2 ^ (p + g / 16 + v.defect W)

structure Calibrated (t : Target) (W : Wires Plane) (B g d : ℝ) : Prop where
  overhead (v : Profile) : v.Good → v.overhead t.support ≤ 4 + v.defect W
  cheap : Test t W g (t.cost - g)
  medium : Test t W g (t.cost + d)
  expensive : Test t W g (t.cost + 3 * B)


lemma calibrate (hw : width t.support ≤ 3) (hg : 0 < g) (B d : ℝ) :
    ∃ W, Calibrated t W B g d := by
  have e (p) : ∀ᶠ i in scanU, Test t (probe i) g p :=
    probe_uniform t.layout p (by positivity)
  have f : FTP (sh t.support Bool) (shared _ _ ℂ) 3 :=
    ftp_iff.mpr fun v hv => by
      rw [v.sh_eq_exp, bits_bool, mul_one, hv.overhead]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw
  obtain ⟨i, hi, hc, hm, he⟩ := ((probe_ftp f (by norm_num : (0:ℝ)<1)).and
    ((e (t.cost - g)).and ((e (t.cost + d)).and (e (t.cost + 3 * B))))).exists
  refine ⟨probe i, fun v hv => ?_, hc, hm, he⟩
  have h := hi v hv
  rwa [v.sh_eq_exp, bits_bool, mul_one, Real.rpow_le_rpow_left_iff (by norm_num : (1:ℝ)<2),
    show (3:ℝ) + 1=4 by norm_num] at h

/-! ### Split powers -/

lemma split (hw : Calibrated t W B g d) (hg : 0 < g) (hg' : g ≤ 1)
    (hgd : g ≤ d) (hθ : 0 ≤ θ) (hr : 2 * d*θ + 400*√θ ≤ g / 2)
    (hj : (j:ℝ) ≤ θ*n) (hjn : j ≤ n)
    {a b} (ha : FTP t.layout a (t.cost - g)) (hb : FTP t.layout b (t.cost + d)) :
    splitPower n j a b ∈ cheapSpan t W g n := by
  refine Submodule.subset_span ⟨fun e i => splitPower_perm _ _ _ _ i e, ?_⟩
  intro v hv

  let F := (Finset.univ (α := Fin n)).powersetCard j
  let word (s : Finset (Fin n)) (i : Fin n) := if i ∈ s then b else a
  have eq : splitPower n j a b = ∑ s : F, tpi (word s) := by
    rw [← Finset.sum_subtype F (p := (· ∈ F)) (fun _ => Iff.rfl) (fun s => tpi (word s))]
    funext x
    simp only [F, splitPower_sum_ite, Finset.sum_apply, tpi_apply, word, ite_apply]
  let p := t.cost - g + g / 16 + v.defect W
  have hc (s : F) : v.ρ (t.layout.pow n) (tpi (word s)) ≤ 2 ^ (n * p + j * (2 * d)) := by
    have sum : n * p + j * (2 * d) = ∑ i, (p + if i ∈ s.val then 2 * d else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem]
      simp [(Finset.mem_powersetCard.mp s.property).2]
    calc
      _ = ∏ i, v.ρ t.layout (word s i) := v.prod _ _
      _ ≤ _ := by
        rw [sum, Real.rpow_sum_of_pos (by norm_num : (0:ℝ)<2)]
        refine Finset.prod_le_prod₀ (fun _ _ => v.nonneg ..) fun i _ => ?_
        unfold word
        split
        · exact (hw.medium v hv _ hb).trans (Real.rpow_le_rpow_of_exponent_le
            (by norm_num) (by unfold p; linarith only [hgd]))
        · rw [add_zero]
          exact hw.cheap v hv _ ha
  rw [eq]
  refine (v.bound_sum ((t.layout.supp_pow n).trans t.supp) hc).trans
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)

  have bitsF : bits (↥F) ≤ 4*√θ*n := by
    simpa [bits_eq, F] using logb_choose_le hθ hj hjn
  have hd := hg.le.trans hgd
  have hn := Nat.cast_nonneg (α := ℝ) n
  have hsmall : 4*√θ*n ≤ n := mul_le_of_le_one_left hn
    (by linarith only [hr, hg', mul_nonneg hd hθ])
  unfold p
  linarith only [bitsF, mul_le_mul_of_nonneg_right (hw.overhead v hv) (bits_nonneg (↥F)),
    mul_le_mul_of_nonneg_left (bitsF.trans hsmall) (hv.defect_nn W),
    mul_le_mul_of_nonneg_right hr hn, mul_le_mul_of_nonneg_right hj hd,
    mul_nonneg (Real.sqrt_nonneg θ) hn]

/-! ### Mesh obstruction -/

lemma fair_low (span : SpanLaw t.layout (g / 16) n)
    {f} (hf : f ∈ cheapSpan t W g n) :
    t.resource.Fair W n (t.cost - g / 4 - g / 8) f := by
  intro v hv
  rw [show t.cost - g / 4 - g / 8 + 2 * v.defect W =
    t.cost - 7 * g / 16 + 2 * v.defect W + g / 16 by ring]
  exact span v hv _ _ (fun _ h => h.1) (fun _ h => h.2 v hv) _ hf

lemma fair_high (span : SpanLaw t.layout (g / 16) n)
    (hw : Calibrated t W B g d) (hwid : width t.support ≤ 3) (hI : bits t.Index ≤ B)
    {f : (Fin n → t.Index) → ℂ} (hf : IsSymmetric f) :
    t.resource.Fair W n (t.cost + (3 * B + g / 4) - g / 8) f := by
  intro v hv
  rw [show t.cost + (3 * B + g / 4) - g / 8 + 2 * v.defect W =
    t.cost + 3 * B + g / 16 + 2 * v.defect W + g / 16 by ring]
  refine span v hv _ _ ?_ ?_ f hf.mem_span_tpow
  · rintro _ ⟨x, rfl⟩
    exact isSymmetric_tpow x n
  · rintro _ ⟨x, rfl⟩
    rw [v.pow, Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
    refine pow_le_pow_left₀ (v.nonneg ..)
      ((hw.expensive v hv x (t.ftp_any hwid hI x)).trans ?_) _
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith only [hv.defect_nn W])

-- Same observation as Dual.Multiplicity
lemma symmetric_round {I : Type} {a : (Fin n → I) → ℂ} (d : (Fin n → I) → ℤ)
    (hs : IsSymmetric a) (hc : ∀ i, ‖a i - d i‖ < 1 / 2) :
    IsSymmetric (fun i => (d i : ℂ)) := by
  intro σ i
  have h := norm_sub_le_norm_sub_add_norm_sub (d (i ∘ σ) : ℂ) (a i) (d i)

  rw [← Int.cast_sub, Complex.norm_intCast, norm_sub_rev _ (a i)] at h
  have hi := hc (i ∘ σ)
  rw [hs] at hi
  have hlt : |d (i ∘ σ) - d i| < 1 := by
    exact_mod_cast h.trans_lt (show _ < (1:ℝ) from by linarith only [hi, hc i])
  rw [abs_lt] at hlt
  exact congrArg _ (by omega : d (i ∘ σ) = d i)

lemma card_le {X : Type} [Fintype X] [Nonempty X] {q : ℝ} (h : bits X ≤ q) :
    (Nat.card X : ℝ) ≤ (2:ℝ) ^ q := by
  rw [Nat.card_eq_fintype_card]
  exact (bits_le_iff ..).mp h

lemma far [TPComplete] [BlockObstruction] {u v : ℕ}
    (hw : Calibrated t W B g d) (hwid : width t.support ≤ 3)
    (hI : bits t.Index ≤ B) (hB : 1000 ≤ B) (hg : 0 < g)
    (hgap : u * (3 * B + g / 4) < v * (g / 4)) :
    ∀ᶠ n : ℕ in atTop,
      ¬ ∃ z d' : (Fin n → t.Index) → ℤ, (fun x => ↑(z x)) ∈ cheapSpan t W g n ∧
        ∀ x, |((tpow t.Y n x : ℤ) : ℝ) - (z x : ℝ) / (2 ^ (u * n):ℤ) -
          ((2 ^ (v * n):ℤ):ℝ)* d' x| ≤ (2:ℝ) ^ (-2 * (20 * B) * n) := by
  have bp : 0 < B := by linarith only [hB]
  filter_upwards [eventually_ge_atTop 1, eventually_span t.layout (show 0 < g / 16 by positivity),
    Reso.barrier W t.ready (by positivity) (by positivity) (by positivity : 0 < g / 8) hgap]
    with n hn span no
  rintro ⟨z, d', hz, he⟩
  let Z := ((2:ℂ) ^ (u * n))⁻¹ • fun x => (z x : ℂ)
  let d₀ (x) := 2 ^ (v * n) * d' x
  let D (x) : ℂ := d₀ x

  have herr (x) : ‖tpow t.val n x - Z x - D x‖ ≤ (2:ℝ) ^ (-2 * (20 * B) * n) := by
    have h := he x
    rw [← Real.norm_eq_abs, ← Complex.norm_real] at h
    simpa [tpow, Target.val, Z, D, d₀, div_eq_inv_mul] using h
  have hZ : Z ∈ cheapSpan t W g n := Submodule.smul_mem _ _ hz
  have hs : IsSymmetric (tpow t.val n - Z) := by
    change tpow t.val n - Z ∈ symmetricSpace _ _ _
    refine (symmetricSpace t.Index ℂ n).sub_mem (isSymmetric_tpow t.val n) ?_
    exact span_le_symmetricSpace (fun _ h => h.1) hZ
  have hD : IsSymmetric D := by
    refine symmetric_round d₀ hs (fun x => (herr x).trans_lt ?_)
    rw [one_div, ← Real.rpow_neg_one]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    linarith only [hB, mul_le_mul_of_nonneg_left hn1 bp.le]

  refine no Z D (fair_low span hZ) (fair_high span hw hwid hI hD) ?_ ?_ ?_
  · exact fun x => ⟨z x, by rw [zpow_neg, zpow_natCast];rfl⟩
  · exact fun x => ⟨d' x, by rw [← Nat.cast_mul, zpow_natCast]; simp [D, d₀]⟩

  change ∑ x, ‖tpow t.val n x - Z x - D x‖ ≤ _
  refine (Finset.sum_le_sum (fun x _ => herr x)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (word_card (card_le hI) n) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right (by linarith only [hI, hB]) (Nat.cast_nonneg _))


lemma poly (hB : 1000 ≤ B) (hg : B⁻¹ ≤ g) :
    10 ^ 6 * (20 * B) * (3 * B) / g ≤ B ^ 20 := by
  have hb : 0 < B := by linarith
  have h : g⁻¹ ≤ B := (inv_le_comm₀ ((inv_pos.mpr hb).trans_le hg) hb).mpr hg
  rw [div_eq_mul_inv]
  calc
    _ ≤ 10 ^ 6 * (20 * B) * (3 * B) * B := by gcongr
    _ = 60000000 * B ^ 3 := by ring
    _ ≤ B ^ 3 * B ^ 3 := by
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hB 3)
    _ ≤ _ := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) (by decide)

/-! ### Assembly -/

public theorem Laws.assemblyStep [Arith.TransferLaws] [TPComplete] [BlockObstruction] :
    Laws := by
  obtain ⟨_, hex⟩ := exists_tight
  constructor
  · exact ⟨hex.test⟩
  · intro v _ _ _ L _ hn hp
    exact le_antisymm ((ofTest v).le_one hp) ((ofTest v).one_le L hn)
  · intro v S hs
    have hv := tight_ofTest v
    rw [← hv.overhead]
    refine ⟨hv.pos hs, ?_⟩
    intro X _ _ L hL I _ t ht
    exact (ofTest v).direct ht (Finset.card_pos.mp (by omega)) hL (hv.pos hs)
  · exact fun t v => t.price (tight_ofTest v)
  · exact fun t => t.cost_nn hex

  · intro X _ _ L T p h c v
    exact ((ofTest v).smul_le L T c).trans (h v)
  · exact fun t hw => ftp_add hw t.supp
  · exact fun t => t.ftp_any
  intro t hw B d g θ hB hI hi hg' hd _ hθ _ hr
  have hg : 0 < g := (inv_pos.mpr (by linarith only [hB])).trans_le hi
  have h20 : 100 ≤ 20 * B := by linarith only [hB]
  have hI' : bits t.Index ≤ 20 * B := by linarith only [hI, hB]
  obtain ⟨W, hW⟩ := calibrate hw hg B d
  obtain ⟨u, v, hgap, hu, hv⟩ := exists_parameters h20 hg
    (show g ≤ 3 * B by linarith only [hg', hB])
  filter_upwards [eventually_gt_atTop 0, far hW hw hI hB hg hgap] with n hn hfar
  obtain ⟨hmesh, herr⟩ := mesh_numeric h20 (card_le hI') hu hn
  obtain ⟨f, hf, hne, hann⟩ := mesh_separate (cheapSpan t W g n) (tpow t.Y n) _ (2 ^ (v * n))
    (by positivity) (by positivity) _ _ (by positivity) hmesh
    (by
      rintro ⟨z, d', hz, he⟩
      exact hfar ⟨z, d', hz, fun i => (he i).trans herr⟩)
  refine ⟨f, ?_, ?_, ?_⟩

  · intro i
    refine (hf i).trans ?_
    rw [Int.cast_pow, Int.cast_ofNat, ← Real.rpow_natCast, Nat.cast_mul,
      ← Real.rpow_add (by norm_num : (0:ℝ)<2), ← add_mul]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (hv.trans (poly hB hi)) (Nat.cast_nonneg _))
  · simpa [splitDot_zero, dotProduct] using hne
  intro a b ha hb
  refine PairVanishes.of_le_degree (fun j hj hjn => ?_)
  rw [splitDot_sum]
  refine hann _ (isIntegral_splitPower ha.integral hb.integral j) ?_ ?_
  · intro σ i
    rw [map_splitPower]
    refine (norm_splitPower_le_bits (ha.house σ) (hb.house σ) j i).trans ?_
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right (by linarith only [hB]) (Nat.cast_nonneg _))
  · intro σ
    rw [show σ ∘ splitPower n j a b = splitPower n j (σ ∘ a) (σ ∘ b) from
      funext (map_splitPower σ _ _ _ _)]
    exact split hW hg hg' (hg'.trans hd) hθ hr hj hjn (ha.cheap σ) (hb.cheap σ)

/-! ### Further price dictionary -/

open SensorTwo Topology

namespace Presentation

variable {X Y : Type} {L : Layout Plane X} {M : Layout Plane Y} {s : Finset Plane}

lemma exists_pres [Finite X] [Nonempty X] (h : L.supp ⊆ s) :
    Nonempty (Presentation L s) :=
  ⟨{ leg := fun i => L.Leg i
     finite := fun i => Finite.of_surjective _ (L.coord_surjective i)
     sub := h
     e := L.legEquivOn s h
     test := fun i x y => (L.coord_eq_iff i x y).symm }⟩

lemma simple [Nonempty X] (a : Presentation L s) (hs : s.Nonempty) (T : X → ℂ) :
    L.Pure T ↔ ∃ f : ∀ i, a.leg i → ℂ, ∀ x, T x = ∏ i, f i (a.e x i) := by
  constructor
  · intro h
    obtain ⟨g, hg, hT⟩ := h.factor_nonempty s hs a.sub
    let d := a.e (Classical.arbitrary X)
    refine ⟨fun i z => g i (a.e.symm (Function.update d i z)), fun x => ?_⟩
    rw [hT, Finset.prod_subtype s (p := (· ∈ s)) (fun _ => Iff.rfl)]
    exact Finset.prod_congr rfl fun i _ => hg i _ _ ((a.test i ..).mpr (by simp))
  · rintro ⟨f, h⟩
    rw [funext h]
    exact Layout.pure_prod (fun i _ => Layout.At.pure (s := i.val)
      (fun x y r => congrArg (f i) ((a.test i x y).mp r)))

def pair (a : Presentation L s) (b : Presentation M s) :
    Presentation (L.prod M) s where
  leg i := a.leg i × b.leg i
  finite i := by have := a.finite i; have := b.finite i; infer_instance
  sub := (L.supp_prod M).trans (Set.union_subset a.sub b.sub)

  e := (Equiv.prodCongr a.e b.e).trans (Equiv.arrowProdEquivProdArrow ..).symm
  test i x y :=
    (and_congr (a.test i x.1 y.1) (b.test i x.2 y.2)).trans (by simp)

lemma restrict [Fintype X] [Nonempty X] [Nonempty Y]
    (a : Presentation L s) (b : Presentation M s) (hs : s.Nonempty)
    (T : X → ℂ) (U : Y → ℂ) :
    L.Res T M U ↔ ∃ f : ∀ i, a.leg i → b.leg i → ℂ,
      ∀ y, U y = ∑ x, T x * ∏ i, f i (a.e x i) (b.e y i) := by
  simp only [Layout.res_iff, (a.pair b).simple hs]
  constructor
  · rintro ⟨k, ⟨f, hf⟩, e⟩
    rw [funext hf] at e
    exact ⟨fun i x y => f i (x, y), e⟩
  · rintro ⟨f, hf⟩
    exact ⟨_, ⟨fun i p => f i p.1 p.2, fun _ => rfl⟩, hf⟩

lemma pad_zero {T : X → ℂ} {e : X ↪ Y} {y : Y} (hy : y ∉ Set.range e) :
    padded e T y = 0 := Function.extend_apply' _ _ y hy

lemma pad_mem {T : X → ℂ} {e : X ↪ Y} {y : Y} (h : padded e T y ≠ 0) :
    y ∈ Set.range e := by contrapose! h; exact pad_zero h

lemma pad_price [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (v : FlatTest) (e : X ↪ Y) (he : L.Local M e) (T : X → ℂ) :
    v.ρ M (padded e T) = v.ρ L T := by
  let := Fintype.ofFinite X
  have hp (x) : padded e T (e x) = T x := e.injective.extend_apply ..
  refine le_antisymm (v.mono ?_) ((ofTest v).pull he (fun x => (hp x).symm))
  rw [Layout.res_iff]
  refine ⟨_, Layout.pure_eq (he.comp (L.local_fst M)) (L.local_snd M), fun y => ?_⟩
  by_cases hy : y ∈ Set.range e
  · obtain ⟨x, rfl⟩ := hy
    simp [hp]
  · rw [pad_zero hy]
    exact (Finset.sum_eq_zero (fun x _ => by simp [show e x ≠ y from fun h => hy ⟨x, h⟩])).symm

lemma maximum [Laws] [Finite X] [Nonempty X] (L : Layout Plane X) (T : X → ℂ) :
    ∃ v : FlatTest, ∀ w : FlatTest, w.ρ L T ≤ v.ρ L T := by
  let R := Set.range (fun w : FlatTest => w.ρ L T)
  have := Laws.flat_exists
  have : Nonempty R := (Set.range_nonempty _).to_subtype
  let u := Ultrafilter.of (atTop (α := R))
  choose w hw using fun i : R => i.property

  obtain ⟨v, _, lim⟩ := Profile.compact u (fun i => ofTest (w i))
    (fun h => .of_forall fun i => (tight_ofTest (w i)).good.tp h)
  have hv : v.Tight := by
    intro a b
    have h := tendsto_nhds_unique (lim (Layout.wire a b Bool) (wire Bool ℂ))
      (tendsto_const_nhds.congr' (.of_forall fun i => ((w i).bit a b).symm))
    rw [v.wire_eq, bits_bool, mul_one] at h
    exact (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1:ℝ)<2)).injective h
  refine ⟨hv.test, fun z => ge_of_tendsto (lim L T) ?_⟩
  let low : R := ⟨_, z, rfl⟩
  exact (eventually_ge_atTop low).filter_mono (Ultrafilter.of_le _) |>.mono
    (fun i hi => (show _ ≤ i.val from hi).trans (hw i).symm.le)

end Presentation

public theorem Semantics.assemblyStep [Laws] : Semantics where
  support L := L.finite_supp
  present _ _ := Presentation.exists_pres
  simple := fun hs => fun a => a.simple hs
  restrict := fun hs => fun a b => a.restrict b hs
  pos := fun v => fun L _ h => zero_lt_one.trans_le ((ofTest v).one_le L h)
  mul v := (ofTest v).mul
  padded_eq := fun v => fun _ _ => Presentation.pad_price v
  maximum := Presentation.maximum
  heterogeneous v s hs _ _ _ _ _ _ _ _ L M hM T e he hd := by
    rw [(Laws.direct v s hs).2 hM]
    · exact Finset.sum_congr rfl fun i _ => by rw [Presentation.pad_price v _ (he i)]
    · intro a ha i j x y r hx hy
      obtain ⟨_, rfl⟩ := Presentation.pad_mem hx
      obtain ⟨_, rfl⟩ := Presentation.pad_mem hy
      exact hd a ha i j _ _ r

end OAI.NumberTheory.Transcendence.Tensor.Flat
