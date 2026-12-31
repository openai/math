module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stage
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Settings
public import OAI.NumberTheory.Langlands.PNT.PNTSharpChebotarev
import OAI.NumberTheory.Langlands.PNT.Over
import OAI.NumberTheory.Langlands.PNT.Sharp.SharpWindows
import OAI.NumberTheory.Langlands.Lifts

/-!
# Weather via sharp Chebotarev

Sum over places of the measured field `P`, applying tests to
the chosen Frobenius in the label field `K`, projected to a
field `L ≤ K`. Regular label sets are pulled back from a subfield;
the PNT is used only there, avoiding losses proportional to `L.d`.

The chosen places and Frobenius elements present no difficulties:
sharp Chebotarev pays for bad primes of our choosing and for any
lack of control at ramified primes of that subfield.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Restr PNT Real GField

variable {K L F P : GField}


open _root_.NumberField in
private lemma log_rd (F : GField) : log (rootDiscr F) = logRD F := by
  unfold logRD
  have : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  rw [rootDiscr_def, Int.cast_abs, log_rpow this, div_eq_inv_mul]

private lemma regular_lifts {S : Finset L.G} {R} (h : RegularSet L R S) :
    ∃ F, ∃ f : F ≤ L, (F.d : ℝ) ≤ R ∧ ∃ T, S = lifts f T := by
  classical
  obtain ⟨F,f,hF,h⟩ := h
  refine ⟨F,f,hF,S.image (res f),?_⟩
  ext g
  rw [mem_lifts, Finset.mem_image]
  constructor
  · exact fun hg => ⟨_,hg,rfl⟩
  · rintro ⟨g', hg', hres⟩
    exact (h _ _ hres).mp hg'

/-- Given a preferred Frobenius at K (small enough to track in restriction
diagrams), simply restrict further to the counting field. -/
private def sty (r : Request K P) (le : L ≤ K) (v : FinPlace P) : L.G :=
  res le ((v.restrict (incl r.le)).arFrob ℚ)

private lemma labels (r : Request K P) (bad) (le : L ≤ K) :
    OverLabels ((incl r.le).comp (incl le)) bad {v | v.p ∉ bad} (sty r le) := by
  intro v hv hu
  refine ⟨hv,?_⟩
  rw [FinPlace.restrict_comp]
  exact (OverLabels.project (incl le) (res le) (incl_res le)
    (v.restrict (incl r.le)) (Finset.notMem_empty _) (by rwa [FinPlace.p_restrict])).2


/-- The star sends the Frobenius to the label tested for membership. -/
private def castLabel {G} [Group G] (rev : Bool) (g : G) : Equiv.Perm G :=
  if rev then (Equiv.inv G).trans (Equiv.mulRight g) else Equiv.mulRight g

private lemma castLabel_res (le : L ≤ K) (rev) (g x : K.G) :
    res le (castLabel rev g x) = castLabel rev (res le g) (res le x) := by
  cases rev <;> simp [castLabel]

open Classical in
private def starWeight (r : Request K P) (bad : Finset Nat.Primes)
    (le : L ≤ K) (rev : Bool) (S : Finset L.G) (g : L.G)
    (v : FinPlace P) : ℝ :=
  if v.p ∉ bad ∧ castLabel rev g (sty r le v) ∈ S then
    v.toPlace.weight else 0

private lemma sharpLift [SharpChebotarev]
    (r : Request K P) (bad) (le : L ≤ K) (f : F ≤ L)
    (rev) (T : Finset F.G) (g : L.G) :
    Sharp (overPrimes P) (starWeight r bad le rev (lifts f T) g)
      ((lifts f T).card / (Nat.card L.G : ℝ)) (chebCost F bad * T.card) := by
  classical
  let e := castLabel rev (res f g)
  let φ : F.G → ℝ := fun x => if e x ∈ T then 1 else 0
  have hcnt : ∑ x, φ x = (T.card : ℝ) := by
    unfold φ
    rw [Equiv.sum_comp e (fun y => if y ∈ T then (1 : ℝ) else 0)]
    simp


  have hn : ∑ x, ‖φ x‖ = (T.card : ℝ) := by
    rw [← hcnt]
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact Real.norm_of_nonneg (by unfold φ; split <;> simp)
  have hm : (Module.finrank ℚ F : ℝ)⁻¹ • (T.card : ℝ) =
      (lifts f T).card / (Nat.card L.G : ℝ) := by
    rw [smul_eq_mul, ← div_eq_inv_mul, L.card_G]
    change (T.card : ℝ) / F.d = _
    rw [div_eq_div_iff
      (by exact_mod_cast F.d_pos.ne') (by exact_mod_cast L.d_pos.ne')]
    exact_mod_cast (card_lifts f T).symm
  have hw : starWeight r bad le rev (lifts f T) g =
      testWeight {v | v.p ∉ bad} (sty r (f.trans le)) φ := by
    ext v
    simp [starWeight, testWeight, sty, castLabel_res, φ, e, ← ite_and]
  have h := (labels r bad (f.trans le)).sharp_test φ
  rw [hcnt, hn, hm, ← hw] at h
  exact h

private lemma sharpReg [SharpChebotarev] (r : Request K P) (bad) (le : L ≤ K)
    {R : ℝ} (hR : 10 ≤ R) (hc : chebC ≤ R)
    (hd : log (NumberField.rootDiscr L) ≤ R) (hb : (bad.card : ℝ) ≤ R)
    (rev) {S} (hs : RegularSet L R S) (g) :
    Sharp (overPrimes P) (starWeight r bad le rev S g)
      (S.card / (Nat.card L.G : ℝ)) (R ^ 4) := by
  obtain ⟨F,f,hF,T,rfl⟩ := regular_lifts hs
  refine (sharpLift r bad le f rev T g).mono ?_
  rw [log_rd] at hd
  have hf : logRD F ≤ R := (DiscBound.mono (incl f)).trans hd
  have h0 : 0 ≤ R := by linarith
  have hh : 1 + logRD F + bad.card ≤ R ^ 2 := by nlinarith
  have hh0 : 0 ≤ 1 + logRD F + bad.card := by
    have := logRD_nonneg F
    positivity
  have ht : (T.card : ℝ) ≤ R := by
    rw [← F.card_G, Nat.card_eq_fintype_card] at hF
    exact (Nat.cast_le.mpr T.card_le_univ).trans hF
  calc
    _ ≤ R * R ^ 2 * R := by unfold chebCost; gcongr
    _ = _ := by ring


/-- Matching sums over all places above a prime requires the place list
to include that prime. This is the only reason for a log cutoff. -/
private lemma fan_sum (r : Request K P) (bad) (s : Scale) (le : L ≤ K)
    (hall : ∀ p : Nat.Primes, log p.val ≤ 2 * s.R → p ∈ r.primes)
    {J : Set ℝ} (hJ : ∀ x ∈ J, x ≤ 2 * s.R)
    (rev S g) (f : ℝ → ℝ) :
    let Q := route r bad s (res le)
    (∑ v ∈ Q.fan rev S J g, Q.n v * f (Q.logP v)) =
      ∑ v ∈ (overPrimes P).window J,
        f ((overPrimes P).L v) * starWeight r bad le rev S g v := by
  classical
  intro Q
  have hbd : BddAbove J := ⟨_,fun x hx => hJ x hx⟩
  let W := ((overPrimes P).window J).filter fun v =>
    v.p ∉ bad ∧ castLabel rev g (sty r le v) ∈ S
  have hv (v : r.V) : v ∈ Q.fan rev S J g ↔ v.val ∈ W := by
    have hcast : (if rev then (Q.frob v).symm g else Q.frob v g) =
        castLabel rev g (sty r le v.val) := by cases rev <;> rfl
    simp only [W, Route.fan, Finset.mem_filter, Finset.mem_univ, true_and, hcast,
      Size.mem_window _ hbd]
    exact ⟨fun ⟨⟨a,_⟩,b,c⟩ => ⟨b,a,c⟩, fun ⟨b,a,c⟩ => ⟨⟨a,hJ _ b⟩,b,c⟩⟩

  have hp (v) (hvW : v ∈ W) : v ∈ r.places := by
    rw [Request.mem_places]
    exact hall _ (hJ _ ((Size.mem_window _ hbd).mp (Finset.mem_filter.mp hvW).1))
  calc
    _ = ∑ v ∈ W, f ((overPrimes P).L v) * v.toPlace.weight :=
      Finset.sum_bij (fun a _ => a.val)
        (fun _ => (hv _).mp) (fun _ _ _ _ => Subtype.ext)
        (fun v hvW => ⟨⟨v,hp v hvW⟩, (hv _).mpr hvW, rfl⟩)
        (fun _ _ => mul_comm ..)
    _ = _ := by simp [W, starWeight, Finset.sum_filter]

private lemma inflate {R c t} (hR : 10 ≤ R) (hc : c ≤ 158)
    (ht : 0 ≤ t) (ht' : t ≤ 2 * R) (x : ℝ) :
    c * R ^ 4 * exp x * (1+t)^2 ≤ R ^ 20 * exp x := by
  have hR0 : 1 ≤ R := by linarith
  have hc' : c ≤ R ^ 3 :=
    calc
      c ≤ 10 ^ 3 := hc.trans (by norm_num)
      _ ≤ _ := by gcongr
  have : 1 + t ≤ R ^ 2 := by nlinarith
  calc
    _ ≤ R ^ 3 * R ^ 4 * exp x * (R ^ 2)^2 := by gcongr
    _ = R ^ 11 * exp x := by ring
    _ ≤ _ := by gcongr; norm_num

public theorem weather_route [SharpChebotarev]
    (r : Request K P) (bad : Finset Nat.Primes) (s : Scale) (le : L ≤ K)
    (hR : 10 ≤ s.R) (hc : chebC ≤ s.R)
    (hd : log (NumberField.rootDiscr L) ≤ s.R) (hb : (bad.card : ℝ) ≤ s.R)
    (hall : ∀ p : Nat.Primes, log p.val ≤ 2 * s.R → p ∈ r.primes) :
    Weather (route r bad s (res le)) (RegularSet L s.R) := by
  intro rev S hs a b ha hab hb' J hl hu g
  have hw : Window a b J := ⟨hab,hl,hu⟩
  have hJ : ∀ x ∈ J, x ≤ 2 * s.R := fun _ hx => (hu hx).2.trans hb'

  have h := sharpReg r bad le hR hc hd hb rev hs g
  constructor
  · rw [fan_sum r bad s le hall hJ rev S g (fun x => x * exp (-x))]
    simp only [exp_neg, Size.exp_L, ← div_eq_mul_inv]
    exact (h.mass hw ha).trans (inflate hR le_rfl ha (hab.trans hb') _)
  · rw [fan_sum r bad s le hall hJ rev S g (fun x => x)]
    exact (h.total hw ha).trans (inflate hR (by norm_num) (ha.trans hab) hb' _)

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
