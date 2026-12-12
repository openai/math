
module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Displacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.EntropyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Region
import OAI.NumberTheory.Transcendence.Schanuel.Compression.BlockCode
import OAI.NumberTheory.Transcendence.Schanuel.GridAction.Boundary

/-!
# Thermal displacement estimate

For *Arithmetic estimates* §E.

Main bound `mask`: on a capped X state, with independent auxiliary
given by heating up a statistic f, any permutation has cost at most

`4 * T * √ H((ΔX, new f) | f)`.

See **Thermal estimates**. T is temperature width; entropy under
uniform labels as usual here.

For instance the auxiliary can be some cold and some hot wires.
Taking no auxiliary at all gives the main estimate for Lemma E.3,
in one line from here.

We also include *conditional* entropy helpers here, in particular
for a small probability of failure.

Ideas as well as some proofs here in large part builds on earlier
work (see top of file); in particular this is a variant on the earlier
Tall masking bound (radix, conditioning on hot statistic), which
used a binary arena and always conditioned on a constant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

variable [Digit]
variable {Ω X Y B M R S : Type} [Alphabet Ω]

/-! ## Rare failures and conditional entropy -/

open OAI.NumberTheory.Transcendence.MixedTate.Interpolation

/-- Conditional entropy (message m given key k). -/
def due (k : Ω → R) (m : Ω → S) : ℝ :=
  (unif Ω).CE m k

theorem due_eq (k : Ω → R) (m : Ω → S) :
    due k m = shannon (fun a => (k a, m a)) - shannon k := by
  exact congrArg (· - shannon k) (Law.H_pair_comm (unif Ω) m k)

theorem due_nonneg {k : Ω → R} {m : Ω → S} : 0 ≤ due k m :=
  Law.CE_nonneg ..

theorem due_le (k : Ω → R) (m : Ω → S) : due k m ≤ shannon m :=
  Law.CE_le_H ..

theorem due_anti {k : Ω → R} {w : Ω → X} (h : Refines k w) (m : Ω → S) :
    due k m ≤ due w m :=
  Law.CE_anti h.reads

theorem due_mono {k : Ω → R} {m : Ω → S} {packet : Ω → M}
    (h : ∀ a b, k a = k b → packet a = packet b → m a = m b) :
    due k m ≤ due k packet :=
  Law.CE_mono' fun a _ b _ he => h a b (congrArg Prod.snd he) (congrArg Prod.fst he)

theorem due_via {k : Ω → R} {m : Ω → S} (packet : Ω → M)
    (h : ∀ a b, k a = k b → packet a = packet b → m a = m b) :
    due k m ≤ shannon packet :=
  (due_mono h).trans (due_le ..)

@[simp] theorem due_const (c : R) (m : Ω → S) :
    due (fun _ => c) m = shannon m :=
  Law.CE_const_right ..

theorem due_equiv [Alphabet X] (e : Ω ≃ X) (k : X → R) (m : X → S) :
    due (fun a => k (e a)) (fun a => m (e a)) = due k m := by
  rw [due_eq, due_eq k m, shannon_equiv e (fun a => (k a, m a)), shannon_equiv]

theorem due_fst (X : Type) [Alphabet X] (k : Ω → R) (m : Ω → S) :
    due (fun a : Ω × X => k a.1) (fun a => m a.1) = due k m := by
  rw [due_eq, due_eq k m, shannon_comp_fst _ (fun a => (k a, m a)), shannon_comp_fst]

theorem due_pair (k : Ω → R) (m : Ω → S) (n : Ω → Y) :
    due k (fun a => (m a, n a)) =
      due (fun a => (n a, k a)) m + due k n :=
  Law.CE_pair ..

section
omit [Digit]

/-- Low-probability exceptional contribution. w is number of nats. -/
def mist (p w : ℝ) : ℝ := √p * (2 + w)

@[gcongr] theorem mist_mono {p p' w w' : ℝ} (hw : 0 ≤ w) (h : p ≤ p') (g : w ≤ w') :
    mist p w ≤ mist p' w' := by unfold mist; gcongr

open Real in
theorem binEntropy_le {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    binEntropy p ≤ 2 * √p := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  have h := self_sub_one_le_mul_log (sqrt_nonneg p)
  rw [log_sqrt hp] at h
  linear_combination 2*√p*h + self_sub_one_le_mul_log (sub_nonneg.mpr hp')
    + (log p - 2)*(sq_sqrt hp) + hp

theorem mist_charge {p w : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hw : 0 ≤ w) :
    p * w + Real.binEntropy p ≤ mist p w := by
  unfold mist
  linear_combination binEntropy_le hp hp' + w * Real.le_sqrt_of_sq_le
    (show p^2 ≤ p from pow_le_of_le_one hp hp' (by decide))

end

theorem bit (q : Ω → Bool) :
    shannon q = Real.binEntropy ((unif Ω).prob (fun a => q a = true)) := by
  rw [shannon, Law.H, OAI.NumberTheory.Transcendence.Schanuel.GridAction.ent_bool, Law.weight_map]

/-- Cost of an occasional extra message. Cf.
Entropic.P.Copies (`CE_le_freq`); here counting the bit
more finely, for vanishing-small total cost. -/
theorem sparse [Finite M] (q : Ω → Bool) (m : Ω → M)
    (h : ∀ a b, q a = false → q b = false → m a = m b)
    (p : ℝ) (hp : (unif Ω).prob (fun a => q a = true) ≤ p) :
    shannon (fun a => (m a, q a)) ≤ mist p (width M) := by
  classical
  let := Fintype.ofFinite M
  let := Nonempty.map m inferInstance
  rw [show shannon (fun a => (m a, q a)) = due q m + shannon q
    from Law.H_pair .., bit]
  have hw := width_nonneg M
  refine le_trans ?_ ((mist_charge (Law.prob_nonneg ..) (Law.prob_le_one ..) hw).trans
    (mist_mono hw hp le_rfl))
  refine add_le_add ?_ le_rfl
  rw [Law.prob_eq, ← Law.avg_mul_const]
  apply Law.CE_le_avg
  intro a ha
  split
  · refine ⟨Finset.univ, ?_, by simp⟩
    rw [Finset.card_univ, one_mul, width, Nat.card_eq_fintype_card,
      Real.exp_log (by positivity)]
  · rename_i he
    refine ⟨{m a}, by simp, fun b _ e => Finset.mem_singleton.mpr ?_⟩
    have hz := Bool.eq_false_iff.mpr he
    exact h b a (e.trans hz) hz

/-- Encoding through an occasional message. -/
theorem due_mist {k : Ω → R} {m : Ω → S} {p : ℝ} [Finite M]
    (packet : Ω → M) (issue : Ω → Prop) (hp : (unif Ω).prob issue ≤ p)
    (good : ∀ a b, k a = k b → ¬ issue a → ¬ issue b → m a = m b)
    (bad : ∀ a b, k a = k b → issue a → issue b → packet a = packet b → m a = m b) :
    due k m ≤ mist p (width M) := by
  classical
  let pay a := if issue a then packet a else packet (Classical.arbitrary _)
  refine (due_via _ ?_).trans (sparse (fun a => decide (issue a)) pay ?_ _ ?_)
  · intro a b h ab
    obtain ⟨e,f⟩ := Prod.mk.inj ab
    simp only [decide_eq_decide] at f
    by_cases i : issue a
    · exact bad a b h i (f.mp i) (by simpa [pay, i, f.mp i] using e)
    · exact good a b h i (mt f.mpr i)
  · intro a b ha hb
    simp only [decide_eq_false_iff_not] at ha hb
    simp [pay, ha, hb]
  · simpa using hp

/-! ## Thermal estimates -/

variable {A : Arena}
open OAI.NumberTheory.Transcendence.Schanuel.CAT Equiv Hush
open scoped NNReal

theorem flow_compare [Reading] {f : Ω → X} {g : Ω → Y} (h : Refines f g)
    (x : A Ω) (s : ℝ≥0) :
    dist ((A.readRay f).flow s x) ((A.readRay g).flow s x) ≤
      s * √(shannon f - shannon g) := by
  let r := A.readRay f
  let t := A.readRay g
  have i := entropy_refines_lip h (t.flow s x) (r.flow s x)
  simp only [entropy_eq_bus] at i
  change r.bus _ - t.bus _ ≤ r.bus _ - t.bus _ + _ at i
  rw [Ray.bus_flow, Ray.bus_flow, dist_comm] at i
  have e := r.evi s x (t.flow s x)
  have d := t.evi s x (r.flow s x)
  rw [Ray.dist_flow] at e d
  rw [dist_comm] at d
  change dist (r.flow s x) (t.flow s x) ≤ _
  rcases (dist_nonneg (x := r.flow s x) (y := t.flow s x)).eq_or_lt with z|z
  · rw [← z]; positivity
  · apply le_of_mul_le_mul_left _ z
    linear_combination e/2 + d/2 + (s:ℝ)*i

theorem flow_general [Reading] (f : Ω → X) (g : Ω → Y)
    (x : A Ω) (s : ℝ≥0) :
    dist ((A.readRay f).flow s x) ((A.readRay g).flow s x) ≤
      s * √(shannon (fun a => (f a, g a)) - shannon f) +
      s * √(shannon (fun a => (f a, g a)) - shannon g) := by
  refine (dist_triangle _ ((A.readRay (fun a => (f a, g a))).flow s x) _).trans ?_
  rw [dist_comm]
  exact add_le_add (flow_compare .fst ..) (flow_compare .snd ..)

theorem flow_cost [Reading] {x : A Ω} {p : Perm Ω} (hp : Free x p)
    (f : Ω → R) (s : ℝ≥0) :
    toll ((A.readRay f).flow s x) p ≤ 2 * s * √(due f (f ∘ p)) := by
  have e : (A.readRay f).flow s x = run p ((A.readRay (f ∘ p)).flow s x) := by
    conv_lhs => rw [A.ray_run p f]; arg 3; rw [← hp.eq]
    rw [Ray.flow_map]; rfl
  unfold toll
  nth_rw 2 [e]
  rw [dist_run]
  refine (flow_general f (fun a => f (p a)) x s).trans_eq ?_
  rw [due_eq, shannon_equiv p f]
  rw [mul_assoc, two_mul]
  rfl

def fresh (A : Arena) (t : Therm) (f : Ω → R) : A Ω :=
  (A.readRay f).flow (NNReal.mk t.width t.width_nonneg) (A.anchor Ω t.l)

theorem fresh_const (t : Therm) (c : R) :
    fresh A t (fun _ : Ω => c) = A.anchor Ω t.l :=
  flow_const ..

theorem fresh_id (t : Therm) :
    fresh A t (@id Ω) = A.anchor Ω t.u := by
  rw [fresh, flow_id, shift_anchor, NNReal.coe_mk, Therm.width, add_sub_cancel]

theorem fresh_prod [Alphabet X] (t : Therm) (f : Ω → R) (g : X → S) :
    fresh A t (Prod.map f g) = fresh A t f ⊠ fresh A t g := by
  rw [fresh, ray_prod, anchor_prod, Ray.flow_pack]
  rfl

/-! ### Exposure -/

variable [Alphabet X] [Alphabet B]

def Keyed (l : ℝ) (x : A X) : Prop :=
  ∀ {Y : Type} [Alphabet Y] (f : X → Perm Y), Free (x ⊠ A.anchor Y l) (byKey f)

namespace Keyed

omit [Alphabet X] in
theorem frozen {l : ℝ} {x : A X} (hx : Keyed l x)
    (p : Perm (X × B)) (fix : ∀ a, (p a).1 = a.1) :
    Free (x ⊠ A.anchor B l) p := by
  obtain ⟨f,rfl⟩ := OAI.NumberTheory.Transcendence.Schanuel.Compression.fiberwise p fix
  exact hx f

/-- Cost of acting only on the auxiliary wire. -/
theorem guarded [Reading] (t : Therm) {x : A X}
    (hx : Keyed t.l x) (p : Perm (X × B)) (fix : ∀ a, (p a).1 = a.1) (f : B → R) :
    toll (x ⊠ fresh A t f) p ≤
      2 * t.width * √(due (fun a => f a.2) (fun a => f (p a).2)) := by
  have h := flow_cost (frozen hx p fix) (fun a => f a.2) (NNReal.mk t.width t.width_nonneg)
  rw [ray_right, Ray.flow_pack, flow_const] at h
  exact h

theorem expose [Reading] (t : Therm) {x : A X}
    (hx : Keyed t.l x) (f : B → R) {v : A Ω}
    (e : Ω ≃ X × B) (hv : run e v = x ⊠ fresh A t f)
    (p : Perm Ω) (fix : ∀ a, (e (p a)).1 = (e a).1) :
    toll v p ≤ 2 * t.width * √(due (fun a => f (e a).2) (fun a => f (e (p a)).2)) := by
  let q := e.symm.trans (p.trans e)
  have c (a) : e (p a) = q (e a) := by simp [q]
  rw [toll_via hv c]
  refine (guarded t hx q ?_ f).trans_eq ?_
  · intro a; obtain ⟨b,rfl⟩ := e.surjective a; rw [← c, fix]
  · rw [← due_equiv e]; simp only [← c]

/-! ### Mask inequality -/

variable [Reading] [AddCommGroup X]

/-- Masked displacement estimate. -/
theorem mask (t : Therm) {x : A X} (hx : Keyed t.l x) (hu : Upper t.u x) (f : B → R)
    {v : A Ω} (e : Ω ≃ X × B) (hv : run e v = x ⊠ fresh A t f)
    (p : Perm Ω) :
    toll v p ≤ 4 * t.width * √(due (fun a => f (e a).2)
      (fun a => ((e (p a)).1 - (e a).1, f (e (p a)).2))) := by
  let δ a := (e (p a)).1 - (e a).1
  let key a := f (e a).2
  let msg a := (δ a, key (p a))
  let r := p.prodShear (fun a => Equiv.addRight (δ a))
  let q := byKey (fun a => Equiv.addRight (δ a))
  -- Extend by a hot copy of X.
  let hot := A.anchor X t.u
  let d := prodAssoc X B X
  let d₀ := e.prodCongr (Equiv.refl X)
  have h₀ : run d₀ (v ⊠ hot) = (x ⊠ fresh A t f) ⊠ hot := by
    rw [run_prod, hv, show run (Equiv.refl X) hot = hot from run_id _]
  let turn := (prodComm (X × B) X).trans (prodAssoc ..).symm
  let m := turn.trans (((shear id).prodCongr (Equiv.refl B)).trans turn.symm)
  have cheap : Free ((x ⊠ fresh A t f) ⊠ hot) m := by
    have g : Free (hot ⊠ x) (shear id) := hu id
    have h : run turn ((x ⊠ fresh A t f) ⊠ hot) = (hot ⊠ x) ⊠ fresh A t f := by
      state_circuit
      exact Equiv.ext fun _ => rfl
    exact (g.pad _).via h (fun _ => rfl)
  let obs := Prod.map f (@id X)
  have hd : run d ((x ⊠ fresh A t f) ⊠ hot) = x ⊠ fresh A t obs := by
    dsimp only [obs]
    rw [fresh_prod, fresh_id]
    exact run_assoc ..
  -- In original coordinates q fixes X. In masked coordinates r fixes X.
  have bq := expose t hx obs (d₀.trans d)
    (v := v ⊠ hot) (by rw [run_trans, h₀, hd]) q (fun _ => rfl)
  have br := expose t hx obs (d₀.trans (m.trans d))
    (v := v ⊠ hot) (by rw [run_trans, h₀, run_trans, cheap.eq, hd]) r (fun a => by
      change (e (p a.1)).1 - (a.2 + ((e (p a.1)).1 - (e a.1).1)) = (e a.1).1 - a.2
      abel)
  have eqn : p.prodCongr (Equiv.refl X) = q.symm.trans r := by
    refine Equiv.ext fun a => ?_
    obtain ⟨b,rfl⟩ := q.surjective a
    rw [trans_apply, symm_apply_apply]
    rfl
  rw [← toll_pad _ p hot, eqn]
  refine (toll_trans ..).trans ?_
  rw [toll_symm]
  let pay := 2 * t.width * √(due key msg)
  suffices toll (v ⊠ hot) q ≤ pay ∧ toll (v ⊠ hot) r ≤ pay by
    refine (add_le_add this.left this.right).trans_eq ?_
    dsimp only [pay, key, msg, δ]
    ring
  -- In both global exposures, the message predicts the new hot statistic
  -- given the old.
  let big (a : Ω × X) := (key a.1, a.2)
  have pay_msg (new : Ω × X → R × X)
      (h : ∀ a b, big a = big b → msg a.1 = msg b.1 → new a = new b) :
      2 * t.width * √(due big new) ≤ pay := by
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by have := t.width_nonneg; positivity)
    rw [← due_fst X key msg]
    refine (due_mono (k := big) (m := new) (packet := fun a => msg a.1) h).trans ?_
    apply due_anti
    intro a b g
    exact (Prod.mk.inj g).1
  constructor
  · refine bq.trans (pay_msg (fun a => (key a.1, a.2 + δ a.1)) ?_)
    intro a b hi hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hi
    rw [h₁, h₂, (Prod.mk.inj hm).1]
  · refine br.trans (pay_msg (fun a => (key (p a.1), a.2 + δ a.1)) ?_)
    intro a b hi hm
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj hm
    rw [h₁, h₂, (Prod.mk.inj hi).2]

theorem mask_cold (t : Therm) {x : A X} (hx : Keyed t.l x) (hu : Upper t.u x)
    {v : A Ω} (e : Ω ≃ X × B) (hv : run e v = x ⊠ A.anchor B t.l)
    (p : Perm Ω) :
    toll v p ≤ 4 * t.width * √(shannon (fun a => (e (p a)).1 - (e a).1)) := by
  refine (mask t hx hu (fun _ => ()) e (by rw [hv, fresh_const]) p).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by have := t.width_nonneg; positivity)
  exact due_via _ (fun a b _ h => Prod.ext h rfl)

end Keyed

/-! Specializations afforded by FlagInterpolation: we needn't assume all
controls, the lower cap already suffices. -/

omit [Alphabet X] in
theorem keyed [A.FlagInterpolation] {l : ℝ} {x : A X} (hx : Lower l x) :
    Keyed l x :=
  fun f => hx.controls f

omit [Alphabet X] in
theorem frozen [A.FlagInterpolation] {l : ℝ} {x : A X} (hx : Lower l x)
    (p : Perm (X × B)) (fix : ∀ a, (p a).1 = a.1) :
    Free (x ⊠ A.anchor B l) p :=
  Keyed.frozen (keyed hx) p fix

theorem guarded [Reading] [A.FlagInterpolation] (t : Therm) {x : A X}
    (hx : Lower t.l x) (p : Perm (X × B)) (fix : ∀ a, (p a).1 = a.1) (f : B → R) :
    toll (x ⊠ fresh A t f) p ≤
      2 * t.width * √(due (fun a => f a.2) (fun a => f (p a).2)) :=
  Keyed.guarded t (keyed hx) p fix f

theorem expose [Reading] [A.FlagInterpolation] (t : Therm) {x : A X}
    (hx : Lower t.l x) (f : B → R) {v : A Ω}
    (e : Ω ≃ X × B) (hv : run e v = x ⊠ fresh A t f)
    (p : Perm Ω) (fix : ∀ a, (e (p a)).1 = (e a).1) :
    toll v p ≤ 2 * t.width * √(due (fun a => f (e a).2) (fun a => f (e (p a)).2)) :=
  Keyed.expose t (keyed hx) f e hv p fix

variable [Reading] [A.FlagInterpolation] [AddCommGroup X]

theorem mask (t : Therm) {x : A X} (hx : Caps t.l t.u x) (f : B → R)
    {v : A Ω} (e : Ω ≃ X × B) (hv : run e v = x ⊠ fresh A t f)
    (p : Perm Ω) :
    toll v p ≤ 4 * t.width * √(due (fun a => f (e a).2)
      (fun a => ((e (p a)).1 - (e a).1, f (e (p a)).2))) :=
  Keyed.mask t (keyed hx.lower) hx.upper f e hv p

theorem mask_cold (t : Therm) {x : A X} (hx : Caps t.l t.u x)
    {v : A Ω} (e : Ω ≃ X × B) (hv : run e v = x ⊠ A.anchor B t.l)
    (p : Perm Ω) :
    toll v p ≤ 4 * t.width * √(shannon (fun a => (e (p a)).1 - (e a).1)) :=
  Keyed.mask_cold t (keyed hx.lower) hx.upper e hv p

theorem mask_one (t : Therm) {x : A X} (hx : Caps t.l t.u x) (p : Perm X) :
    toll x p ≤ 4 * t.width * √(shannon (fun a => p a - a)) := by
  refine mask_cold (B := Unit) t hx (prodPUnit _).symm ?_ p
  rw [Subsingleton.elim (A.anchor Unit t.l) (vac (X := A.S))]
  state_circuit
  exact Equiv.ext fun _ => rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalShift
