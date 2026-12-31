module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Interp.Cartridge.Load
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Have
public import OAI.ArithmeticGeometry.Langlands.RedBounds
import OAI.NumberTheory.Langlands.GaloisReciprocity.Bar
import OAI.NumberTheory.Langlands.PNT.Operations
import OAI.NumberTheory.Langlands.FrobeniusLabel
import OAI.Analysis.Langlands.Energy.Control

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Interp

/-!
# Cartridge supply

Use an artin backdrop at each reduction. All good primes of the input
are good at this stage. Use the global cofinite prime estimate once
(not a per-level choice of threshold). Energy for the approximation term
uses level-independent bounds for uncoloured bands. Separately,
pixel energy is controlled at polynomial cost in the level.
-/

open GaloisReciprocity Tiles Rim FundamentalCurve LieQuotient

namespace Arsenal

open Analysis.Langlands ArithmeticGeometry.Langlands

def district (K : Sky) : District K where
  H := ⊤
  normal := by infer_instance
  clopen := isClopen_univ
  factor := 1
  ge := le_rfl
  le := by norm_num
  prob := by simp

noncomputable def pix {K : Sky} {H : GField} (π : K.G →ₜ* H.G) (X : Shape K) :
    Pixel X where
  pane := (Set.univ : Set H.G)
  fin := Fintype.ofFinite _
  shape i := grain .low π X i.val
  partition := by
    let := Fintype.ofFinite (Set.univ : Set H.G)
    exact partition_of_labels (.of_forall fun _ _ => trivial)


section Energy

open Angular Energy Real

private theorem pieceGrain {K : Sky} {H : GField} (pr : K.G →ₜ* H.G) (X : Shape K)
    {t w a : ℝ} (ha : 0 ≤ a) (h : Piece (fun z => pr z.2) ∅ t w a X.thick)
    (i : H.G) :
    Piece (fun z => pr z.2) ∅ t w a (grain .low pr X i).thick := by
  constructor
  · constructor
    · intro z
      rw [thick_grain]
      split
      · exact h.band.1 z
      · exact ha
    · intro z hz
      apply h.band.2 z
      rwa [thick_grain, ite_eq_left (grain_label hz)] at hz
  · intro z v e h₁ h₂ h₃ h₄
    have ee : label .low pr z = label .low pr v := e
    rw [thick_grain, thick_grain, ee]
    split
    · exact h.step z v e h₁ h₂ h₃ h₄
    · left; rfl

private theorem pixels {K : Sky} {H : GField} (pr : K.G →ₜ* H.G)
    {m : ℕ} {d C k : ℝ} (hd : 0 ≤ d)
    (hm : MeshBudget K.energy (fun z => pr z.2) (d*m) C)
    (hk : 4*C*(d+1) ≤ k) (s : Side) {b : Band} (h : b.Good) :
    let p := pix pr (b.shape (district K) s)
    (∀ i, (p.shape i).Regular) ∧
      ∑ i, (p.shape i).energy ≤ k * ((m+1)/b.w)^2 * b.vol s := by
  intro p
  let r := Ribbon.home (district K)
  have ha := (r.peak_pos h s).le
  have pieces (i : p.pane) :
      Piece (fun z => pr z.2) ∅ b.t b.w (r.peak s b) (p.shape i).thick :=
    pieceGrain pr (r.slot s b) ha (r.piece h s (by simp [r,Ribbon.home,district])) i.val
  refine ⟨fun i => ⟨hm.jordan (pieces i) h.w_one, hm.finite (pieces i) h.w_one⟩, ?_⟩
  have hw := h.wp
  have hn : 1 ≤ b.w⁻¹ := (one_le_inv₀ hw).mpr h.w_one
  have hlo : exp (-b.w⁻¹) ≤ b.w := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) hw]
    linarith [add_one_le_exp b.w⁻¹]
  refine (hm.pay ha pieces ?disj h.w_one hn (by simp; positivity) hlo).trans ?_
  case disj =>
    intro i j ne z hi
    by_contra hj
    change (grain .low pr _ i.val).thick z ≠ 0 at hi
    change (grain .low pr _ j.val).thick z ≠ 0 at hj
    exact ne (Subtype.ext ((grain_label hi).symm.trans (grain_label hj)))
  have hv := h.vol_pos s
  have hc := hm.C_nonneg
  calc
    _ = C * (d * m + b.w⁻¹) * (exp b.t * r.peak s b ^ 2 * b.w) := by ring
    _ ≤ C * ((d+1) * (m+1)^2 * b.w⁻¹) * (4 * (b.vol s / b.w)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hc) (r.peak_le h s)
        (by positivity) (by positivity)
      rw [add_mul, add_mul]
      apply add_le_add
      · nth_rw 1 [← mul_one (d * _)]
        gcongr
        nlinarith
      · rw [one_mul]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))
    _ = (4*C*(d+1)) * ((m+1)/b.w)^2 * b.vol s := by ring
    _ ≤ _ := by gcongr

end Energy

private theorem labels (H : GField) (p : Nat.Primes)
    (hu : (FinPlace.ratEquiv.symm p).Unram H) :
    ∃ w : FinPlace H, w.p = p ∧ w.arFrob ℚ = H.proj (fr p) := by
  have h : LField.of (ClosureHom.id ℚ) ≤ H.toLField := by
    unfold LField.of
    refine LField.ofEmb_le (algebraMap ℚ H) fun x => ?_
    exact RingHom.congr_fun (show H.toLField.emb.comp _ = _ from Subsingleton.elim _ _) x
  obtain ⟨w,hw,e⟩ := (FinPlace.frobenius_label_iff h (FinPlace.ratEquiv.symm p)
    (by simpa using hu) (H.proj (fr p))).mpr ⟨1, by simp [fr,FinPlace.aFrob]⟩
  exact ⟨w, by simpa only [FinPlace.p_restrict, FinPlace.p_ratEquiv_symm]
      using congrArg FinPlace.p hw, by simpa using e⟩

theorem unram_bot (v : FinPlace ℚ) : v.Unram (⊥ : GField) := by
  let := trivial_G
  intro w _
  rw [← w.card_inertia ℚ]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

variable [PeriodRings] {ℓ : ℕ} [Fact ℓ.Prime] (X : Input ℓ)

def car {m : ℕ} {K S} (F : Surface K S) (C : Climate S) (t : ℝ)
    (π : K.G →ₜ* (X.ρ.level m).G) : Cartridge X m where
  L := ⟨K,district K,S,F,t⟩
  C := C
  proj := π.toMonoidHom
  pix _ _ := pix π _
  label _ _ i := i.val

theorem unram_level [RedBounds] (m : ℕ) {p} (hp : p ∈ X.good) :
    (FinPlace.ratEquiv.symm p).Unram (X.ρ.level m) := by
  rw [← bot_sup_eq (a := X.ρ.level m)]
  exact RedBounds.unram_sup_level X.ρ X.geom.isContinuous
    ⊥ _ m (unram_bot _) (X.good_place hp).2

theorem laws [PNT.SharpPrimeTheorem] (band : Band.Theorem) :
    ∃ t : ℝ, ∀ {K : Sky} {S} (F : Surface K S),
      F.Sound → (∀ p, K.good p ↔ p ∈ X.good) →
      Band.Law t (district K) F := by
  have h : PNT.HasSharpPNT PNT.primes (X.good.indicator (fun _ => (1 : ℝ))) 1 :=
    PNT.HasPrimeLaw.congr_cofinite PNT.SharpPrimeTheorem.sharp
      (by filter_upwards [X.cofinite] with p hp; exact Set.indicator_of_mem hp _)
  obtain ⟨B, -, hB⟩ := PNT.hasSharpPNT_iff.mp h
  obtain ⟨t, ht⟩ := band B
  refine ⟨t, fun F hs hg => ht _ F ?_ hs⟩
  simp [Band.PrimeLaw, district, hg]
  exact hB

private theorem rd [RedBounds] :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ m : ℕ, 0 < m → PNT.logRD (X.ρ.level m) ≤ d*m := by
  obtain ⟨c,h⟩ := RedBounds.logRD_sup_level X.ρ X.geom.isContinuous
    X.geom.finitelyRamified ⊥
  refine ⟨max 0 c, le_max_left .., fun m hm => ?_⟩
  rw [← bot_sup_eq (a := X.ρ.level m)]
  exact (h m hm).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))

theorem stage [HaveScene] [RedBounds]
    {B : Base} [B.Valid] (T : Tower B) [T.Valid] {eng : ℝ}
    (he : StageBudget (⊥ : LieQuotient T.K) eng) (m : ℕ) :
    ∃ (c : Backdrop T) (π : c.sky.G →ₜ* (X.ρ.level m).G),
      c.Valid ∧ Function.Surjective π ∧
      (∀ x, π (c.q.proj x) = GalCompact.artin T.K (X.ρ.level m) x) ∧
      Energy.MeshBudget c.sky.energy (fun z => π z.2) (PNT.logRD (X.ρ.level m)) eng ∧
      (∀ p, c.sky.good p ↔ p ∈ X.good) ∧
      ∀ p ∈ X.good, IsConj ((X.ρ.level m).proj (fr p)) (π (c.sky.frob p)) := by
  let c := Backdrop.artin T (X.ρ.level m) (· ∈ X.good)
  have : c.Genuine := by
    refine Backdrop.artin_genuine _ _ _ X.cofinite (fun p hp => ?_)
    rw [notMem_ramPrimes]
    rintro w rfl
    exact unram_level X m hp w (FinPlace.restrict_rat w)
  have h : artin T.K (X.ρ.level m) ≤ c.q := le_refl _
  have mb := (he.artin c bot_le _ h).budget (Energy.Control.const ())
  rw [zero_add] at mb
  refine ⟨c, toArtin h, inferInstance, toArtin_surjective h, toArtin_proj h,
    mb.coarsen (fun _ _ => congrArg Prod.snd), fun _ => Iff.rfl, ?_⟩
  intro p hp
  obtain ⟨w,rfl,e⟩ := labels _ p (unram_level X m hp)
  rw [← e]
  exact (c.isConj_arFrob h w hp).symm

theorem armed [HaveScene] [RedBounds] [PNT.SharpPrimeTheorem]
    (band : Band.Theorem)
    (bakery : Bakery) :
    Armed := by
  obtain ⟨u,hu⟩ := bakery
  let := hu.base
  let := hu.tower
  intro ℓ _ X Q hQ
  obtain ⟨eng,he⟩ := stageBudget (⊥ : LieQuotient u.T.K)
  obtain ⟨cost,hc,hr⟩ := hu.rim X.ρ X.geom X.eff ⊥
  obtain ⟨t,ht⟩ := laws X band
  obtain ⟨d,hd,hrd⟩ := rd X
  let k₀ := max (max 1 (4*cost*(4+Q) + 8*eng)) (max Cartridge.tailCost t)
  let k := max k₀ (4*eng*(d+1))
  have hk : 1 ≤ k := le_sup_of_le_left (le_sup_of_le_left le_sup_left)
  refine ⟨k,2,hk, fun m hm => ?_⟩
  obtain ⟨c,π,hv,hπ,ha,mb,hg,hf⟩ := stage X u.T he m
  obtain ⟨s⟩ := hu.shoot c
  have ld : (car X s.F u.C t π).Load cost eng π := {
    eq := rfl
    works := ⟨s.sound, s.sampling, ht s.F s.sound hg⟩
    climate := hu.climate
    surj := hπ
    all := rfl
    good := hg
    frob := hf _
    label := fun _ _ _ _ hz => (grain_label (s := .low) hz).symm
    mesh := he.const c
    rim := hr c s π ha
  }
  have hk₀ : k₀ ≤ k := le_max_left ..
  obtain ⟨⟨-,hpk⟩,htk,hlk⟩ := (show
      (1 ≤ k ∧ 4*cost*(4+Q) + 8*eng ≤ k) ∧ Cartridge.tailCost ≤ k ∧ t ≤ k
    from by simpa only [k₀,max_le_iff] using hk₀)
  refine ⟨_, ld.valid hm hc.le (zero_le_one.trans hQ) hk hpk htk hlk ?_⟩
  intro a b hb
  exact pixels π hd (mb.mono (hrd m hm) le_rfl) (le_max_right ..) a hb

end Arsenal
end OAI.NumberTheory.Langlands.WeightMonodromy.Interp
