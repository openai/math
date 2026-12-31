module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk.Spell
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Safe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.API
public import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Link from wand readings to spells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk

open ArithmeticGeometry.Langlands

open EN Lab Passive ArithmeticIntersections.Meters Digit WeightMonodromy.Lift

variable {p : Nat.Primes} {K : GField} {G : Geo finiteKit}
    {Z : Type} [Lattice Z] [Ranked Z] [BT Z] [MetricSpace Z]

def speed (E : ALab finiteKit) :=
  (Real.sqrt (Real.log (Nat.card E)))⁻¹

lemma speed_nonneg (E : ALab finiteKit) : 0 ≤ speed E :=
  inv_nonneg.mpr (Real.sqrt_nonneg _)

def melody (S : PhysicalModel p G) (ℓ m : ℕ) (T : ℝ)
    (D E : ALab finiteKit) (t : ℝ) : State G (D.prod E).lab :=
  sensor S ℓ m T D ⊗ₑ anchor G E.lab (speed E * t)

structure Receiver (S : PhysicalModel p G)
    (ℓ m : ℕ) (T : ℝ) (D E : ALab finiteKit) (a : K.G → D →+ E)
    (J : Ink p Z) (o : Z) (r : K.G → ℝ → Z)
    (f : State G (D.prod E).lab → Z) : Prop where
  valid : S.Valid 1
  iso : Isometry f
  base : f (melody S ℓ m T D E 0) = o
  earlier : Earlier o (f ∘ melody S ℓ m T D E)
  ray i : Earlier o (r i)
  literal i {t} : 0 ≤ t → r i t =
    f (push (shear (A := D.lab) E ⟨a i⁻¹,trivial⟩).symm (melody S ℓ m T D E t))
  away : p.val ≠ ℓ → ∀ i, ∀ {t : ℝ}, 0 ≤ t → speed E * t ≤ T →
    r i t = f (melody S ℓ m T D E t)
  teeth {V} : p.val = ℓ → Drawing (D.prod E) V →
    (∃ d, ∀ z, ‖z‖ < 1 →
      dist (melody S ℓ m T D E 0) (S.read (D.prod E) (V z)) = d) →
      Teeth J o (fun z => f (S.read (D.prod E) (V z)))

variable {S : PhysicalModel p G}
    {ℓ m : ℕ} {T L : ℝ} {D E : ALab finiteKit} {a : K.G → D →+ E}
    {J : Ink p Z} {o : Z} {r : K.G → ℝ → Z} {f : State G (D.prod E).lab → Z}

lemma Receiver.awayShade (h : Receiver S ℓ m T D E a J o r f) (hJ : InkOK J)
    {C : Crown p K.G} (hs : SheetLight C) (hne : p.val ≠ ℓ)
    (hL : 0 < L) {c : ℝ}
    (hb : budget ℓ c p K * L * logPrime p * speed E ≤ T) :
    ∃ d, Shade C J o r L d := by
  apply shade_early hL h.earlier h.ray hJ hs.light (b := budget ℓ c p K * logPrime p)
  · rw [budget,ite_eq_right hne,slack,← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (logPrime_pos _)
  intro i s hs hs'
  apply h.away hne i hs
  apply (mul_le_mul_of_nonneg_left hs' (speed_nonneg E)).trans
  exact le_trans (le_of_eq (by ring)) hb

variable [CAT0 Z]

lemma Receiver.wandShade [SensorAPI] (h : Receiver S p m T D E a J o r f)
    (hT : 0 < T) (hL : 0 < L)
    (hD : Killed (p.val ^ m) D) (hE : Killed (p.val ^ m) E)
    {C : Crown p K.G} {u i M} (hi : Indexed C u i M) {ι : Type} [Finite ι]
    {A : inertia p → ι → ℤ_[p]} {w c}
    (hlift : CanLift A w c) (hmark : Marked A M m)
    (F : (ι → ZMod (p.val ^ m)) →+ (D →+ E))
    (hF : ∀ σ, F (fun k => PadicInt.toZModPow m (A σ k)) = a (address u i σ)⁻¹)
    (hb : cost p w c * L * logPrime p * speed E ≤ T) :
    ∃ d, Shade C J o r L d := by
  let t₀ := speed E * (L * logPrime p)
  have hp := logPrime_pos p
  have sp := speed_nonneg E
  have h0 : 0 ≤ t₀ := mul_nonneg sp (by positivity)
  have hc : cost p w c * t₀ ≤ T := le_trans (le_of_eq (by unfold t₀; ring)) hb
  have speedBound {t b : ℝ} (ht : t ≤ L * (logPrime p * b)) : speed E * t ≤ t₀ * b :=
    ((mul_le_mul_of_nonneg_left ht sp).trans_eq (by unfold t₀; ring))
  apply shade_spell hL h.earlier h.ray hi hlift hmark
  intro k H N ch Y hY
  obtain ⟨V,hV,wave⟩ := SensorAPI.wand hT h0 hc ch Y
    (fun z hz => hY.small _ (by rwa [Tilt.norm_sharp]))
    (fun z hz => hY.depth _ (by rwa [Tilt.norm_sharp]))
    F hD hE
  have hw := wave S h.valid
  let v z t := S.read (D.prod E) (V (speed E*t) z)
  have base z (hz : ‖z‖ < 1) : v z 0 = melody S p m T D E 0 :=
    hw.low hz.le (mul_nonneg sp le_rfl) (speedBound (by positivity))
  have dist_eq z (hz : ‖z‖ < 1) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
      dist (v z s) (v z t) = |s-t| * (speed E * √(rate G E.lab)) := by
    unfold v
    rw [hw.dist hz.le (mul_nonneg sp hs) (mul_nonneg sp ht),
      ←mul_sub, abs_mul, abs_of_nonneg sp]
    ring
  refine ⟨fun z => f ∘ v z, ?_, ?_, ?_, ?_⟩
  · intro t ht
    apply h.teeth rfl (hV (speed E*t) (mul_nonneg sp ht))
    refine ⟨|0-t| * (speed E * √(rate G E.lab)),fun z hz => ?_⟩
    rw [← base z hz]
    exact dist_eq z hz le_rfl ht
  · intro z hz s t hs ht
    have ray : IsGeoRay (f ∘ v z) :=
      .of_dist _ (fun _ _ hs ht => (h.iso.dist_eq ..).trans (dist_eq z hz hs ht))
    rw [← h.base,← base z hz]
    exact ray.interp_zero hs.le ht
  · intro z t hz ht he
    exact congrArg f (hw.low hz.le (mul_nonneg sp ht) (speedBound he))
  · intro z hz x j hj hj' hj'' hd σ hn t ht he
    have e := hw.high hz.le hj hj' hj'' hd σ hn (mul_nonneg sp ht) (speedBound he)
    rw [hF σ] at e
    rw [h.literal _ ht]
    exact congrArg f e

lemma Receiver.shade [SensorAPI] [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
    (h : Receiver S ℓ m T D E a J o r f) (hJ : InkOK J)
    {C : Crown p K.G} (hs : SheetLight C) {ρ : ZpMatRep ℓ (AbsGal ℚ) ι} {w c : ℕ}
    (hlift : ∀ u : ClosureHom ℚ ℚ_[ℓ],
      MatrixCanLift (fun g : inertia ℓ => ρ (u.galMap g)) w c)
    (safe : Safe ρ (max 1 (cost ℓ w c)) p K m T L D E a) :
    ∃ d, Shade C J o r L d := by
  have hb : budget ℓ (max 1 (cost ℓ w c)) p K * L * logPrime p * speed E ≤ T := by
    simpa only [speed,div_eq_mul_inv] using safe.bound
  by_cases hp : p.val = ℓ
  case neg => exact h.awayShade hJ hs hp safe.L_pos hb
  subst ℓ
  obtain ⟨u,i,M,hi⟩ := hs.based
  obtain ⟨μ,hμ⟩ := safe.coeff rfl
  obtain ⟨τ,hτ⟩ := K.surjective_proj i⁻¹
  let entries (k : ι × ι) := Matrix.entryLinearMap ℤ_[p] ℤ_[p] k.1 k.2
  let rows : ((ι × ι) → ZMod (p.val ^ m)) →+ Matrix ι ι (ZMod (p.val ^ m)) :=
    ⟨⟨fun z => Matrix.of fun i j => z (i,j), rfl⟩,fun _ _ => rfl⟩
  let e : ((ι × ι) → ZMod (p.val ^ m)) →+ Matrix ι ι (ZMod (p.val ^ m)) :=
    ⟨⟨fun z => rows z * ρ.red m τ,by rw [map_zero,zero_mul]⟩,fun _ _ => by
      simp only [map_add,add_mul]⟩
  refine h.wandShade safe.T_pos safe.L_pos safe.killD safe.killE hi
    (hlift u _ entries) ?_ (μ.comp e) ?_ ?_
  · intro σ σ' he k
    have e := hi.eq_of_addr σ σ' he
    rw [address,address,inv_inj,mul_left_inj] at e
    exact congrArg (fun v => v k.1 k.2) (safe.carries rfl e)
  · intro σ
    change μ (ρ.red m (u.galMap σ) * ρ.red m τ) = _
    rw [←map_mul,←hμ,map_mul,hτ,address,inv_inv]
  · rw [budget,ite_eq_left rfl] at hb
    apply le_trans _ hb
    have hh := logPrime_pos p
    have hL := safe.L_pos
    have sp := speed_nonneg E
    gcongr
    exact le_max_right ..

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Disk
