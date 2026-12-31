module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Motion
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jets.Projection
import OAI.NumberTheory.Langlands.LabLens.Cursor

/-!
# Taking motion to thick tiles

Strategy:

* A projection from a narrow enough port can be realized, with spectator,
  as a gate, because the residue arrow has a retraction.
* A family of port readers produced in finite actions therefore yields
  an airborne family on a sufficiently large tile.
* The projection reads the kite family by the candidate criterion.

Thus it suffices to produce **finite** motion in admissible actions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN

namespace Feed

open Lab ALab

variable {K : LabelKit} {A B : ALab K} {G : Geo K} {N : Nulls K}

/-- Injecting on rows can be done with a gate after padding. -/
lemma swing [EmErrorTheorem] [Control G] [Split G] (r : RatesOK G N)
    (f : Approx N B A) (p : Approx N A B)
    (h : Small N A.lab A.lab (fun a => f (p a) - a)) :
    ∃ e : Gate (A.prod B).lab (A.prod B).lab, ∀ x : Em G A, 0 ≤ x →
      push e (x.state ⊗ₑ 0) = 0 ⊗ₑ (val r f x).state := by
  -- On (a,b), send to (a,b-pa), then (a + f(b-pa), b-pa).
  -- First component approximates f(b).
  let t := shear B (-p).toMap
  let e := t.trans ((Gate.swap ..).trans ((shear A f.toMap).trans (Gate.swap ..)))
  have c : Small N (A.prod B).lab A.lab (fun v => f v.2 - (e v).1) := by
    have l := (IsMap.snd ..).comp t.toMap.isMap
    refine ((f.err_add l (p.isMap.comp (.fst ..))).add A (h.pre (.fst ..))).congr ?_
    rintro ⟨a,b⟩
    change f (b + -p a + p a) - (f (b + -p a) + f (p a)) + (f (p a) - a)
      = f b - (a + f (b + -p a))
    simp only [add_assoc,neg_add_cancel,add_zero]; abel
  refine ⟨e.symm, fun x hx => ?_⟩
  let y := val r f x
  let z := Em.pair (0 : Em G A) y
  have hz : 0 ≤ z := (Em.pair_zero ..).ge.trans (Em.pair_mono le_rfl (nonneg ..))
  suffices push e z.state = (x.pair 0).state by
    change push _ (x.pair 0).state = z.state
    rw [← this, push_symm_push]
  refine saturated ((Em.pair_zero ..).ge.trans (Em.pair_mono hx le_rfl)) ?_ ?_
  · rw [Emits, emit_push_iff, Em.emit_pair_iff]
    constructor
    · have g := Emit.trans_approx r (Em.pair_snd (0 : Em G A) y) (emits ..)
      exact ((EmErrorTheorem.errors r).congr _ _ z.capped x.capped c).mp g
    · rw [← Em.c_zero]
      exact nonneg_low hz B _
  rw [dist_push_zero]
  have l : dist y 0 ^ 2 ≤ dist x 0 ^ 2 := by simpa using dist_sq_le r f x 0
  change dist (Em.pair 0 y) 0 ^ 2 ≤ _
  rw [← Em.pair_zero, Em.dist_pair_sq, Em.dist_pair_sq]
  simpa using l

end Feed

namespace Jets

open Thick ArithmeticGeometry.Langlands.Adic Sight Filter
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {d : Drift p} {q : d.Trial}
    {K : GField} {a : Nat.Primes}
    [EngineRoom]
    {gs : ℕ → Geo finiteKit} {G : Geo kit} [Control G] [Split G] [Gauge G]

lemma send_swing {A B : plan.rows} (f : Mor A B) (g : Mor B A) (r : f ≫ₐ g = aid _) :
    ∃ e : Lab.Gate ((plan.label A).prod (plan.label B)).lab ((plan.label A).prod (plan.label B)).lab,
      ∀ x : Em G (plan.label A), 0 ≤ x →
        push e (x.state ⊗ₑ 0) = 0 ⊗ₑ (send f x).state := by
  apply Feed.swing tuned _ (plan.repr g)
  refine plan.dual_eq.mp (show plan.dual A A ((plan.repr f).comp (plan.repr g)) = plan.dual A A (.id _ _) from ?_)
  rw [plan.dual_comp, plan.dual_repr, plan.dual_repr, plan.dual_id, r]

omit [EngineRoom] in
private lemma push_good {Ω : Type} {H : Submodule ℝ (Ω → ℝ)} {g : Geo finiteKit}
    {A B : Lab finiteKit} (m : A.Map B) (j : JAction g H) {x}
    (h : j.good x) : j.good (fun s => pushIf m (x s)) := by
  by_cases e : Function.Bijective m
  · simp only [pushIf, dite_eq_left e]
    exact j.push _ h
  · simp only [pushIf, dite_eq_right e]
    exact j.zero _

lemma airborne {L : GeoLimit gs G} {adm : ∀ i, Admissibility p (gs i)} {ρ : Gp p → K.G}
    {D : ℝ}
    {y : q.Ω → State G (tile K a D).label.lab}
    (b : Port K) (bw : b.width ≤ D)
    (w : ∀ i, q.Ω → State (gs i) (b.seq i).lab)
    (rep : ∀ s, ∃ x : Em G b.label, 0 ≤ x ∧
      L.RepAt b.rep.addCursor.cursor (fun i => w i s) x.state ∧
      y s = (send (residue K a D b) x).state)
    (capt : ∀ i (u v : q.U), ρ (q.gt u) = ρ (q.gt v) →
      w i (.inr (.inl u)) = w i (.inr (.inl v)))
    (outer : ∀ i u, w i (.inr (.inr u)) = 0)
    (good : ∀ᶠ i in U.f, ∀ j, adm i d q j → j.good (w i)) :
    Nonempty (Projection.Airborne L adm ρ q y) := by
  let c := (tile K a D).rep.addCursor.cursor
  obtain ⟨_,e⟩ := residue_retraction K a D b (le_max_of_le_left bw)
  obtain ⟨g,hg⟩ := send_swing (G := G) _ _ e
  obtain ⟨m,hm⟩ := (b.rep.addCursor.cursor.prod c).exists_map (family.lens.base _) g.toMap
  refine ⟨b,fun i s => pushIf (m i) (w i s ⊗ₑ 0), ?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨x,nn,r,h⟩ := rep s
    erw [h, ← hg x nn]
    exact (r.tens (L.zeroAt c)).pushIfAt _ g _ hm
  · intro i u v h; rw [capt i u v h]
  · intro i u
    erw [outer, pushIf]
    split <;> simp
  · refine good.mono fun i h j hj => ?_
    exact push_good _ j (j.tens (h j hj) (j.zero _))
open NumberField

/-- Jensen goodness of finite echoes (on any common presentation). -/
def Smooth {Ω R : Type} [AddCommGroup R] {g : Geo finiteKit} {H : Submodule ℝ (Ω → ℝ)}
    (j : JAction g H) (x : Ω → Echo g R) : Prop :=
  ∀ ⦃B : Type⦄ [AddCommGroup B] [Finite B] (f : R →+ B), (∀ s, (x s).Fits f) →
    j.good (fun s => ((x s).view f).state)

def flight {g : Geo finiteKit} (S : Slots g K)
    (q : d.Trial) (ρ : Gp p → K.G) (m : Marker K.G) (r : ℕ) (t u : ℝ) :
    q.Ω → Echo g (𝓞 K) :=
  Sum.elim (fun _ => S.ramp (m.shift (offC q) (ρ q.gc)).band Set.univ r u)
    (Sum.elim
      (fun x => S.ramp (m.shift (offT q) (ρ (q.gt x))).band Set.univ r t)
      (fun _ => ⊥))

structure Glide {g : Geo finiteKit} (D : Jets g p) (adm : Admissibility p g) : Prop where
  build : Built .base D
  smooth {K : GField} (σ : K →+* Cp p) (ρ : Gp p → K.G) (hr : ∀ g x, σ (ρ g x) = g • σ x)
    {d : Drift p} (q : d.Trial) (h : Clear q K.G) (j : JAction g q.J.h) (a : adm d q j)
    (m : Marker K.G) (r : ℕ) (hr' : 0 < r)
    (t u : ℝ) (ht : 0 < t) (hu : u = q.η * t)
    (term : 50 * t ≤ r * Real.exp (m.left - offT q) * q.contact)
    (center : 50 * u ≤ r * Real.exp (m.left - offC q) * q.contact) :
    Smooth j (flight (D.slots K σ) q ρ m r t u)

variable [∀ j, Control (gs j)] [∀ j, Split (gs j)]
    {L : GeoLimit gs G} {C : Projection G K a}
    {S : ∀ j, Slots (gs j) K} {σ : K →+* Cp p} {phase : PhaseData K.G}

def basePad (K : GField) (p : ℕ) [Fact p.Prime] (D : ℝ) :=
  tile K ⟨p,Fact.out⟩ D

attribute [local instance] Echo.sound EngineRoom.finite

private lemma cast_kite
    (g : ∀ᶠ j in U.f, (S j).Geometry σ) (h : C.Testing L S phase)
    (m : Marker K.G) {t} (ht : 0 < t) :
    let P := ribbon S m.band m.order t
    ∀ᶠ D in atTop, P.On (basePad K p D) ∧ C.kite D m t = P.out L a D := by
  intro P
  have lp : 0 < Real.log p := pos_log_prime ⟨_,Fact.out⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (m.band.span / Real.log p)
  let e := Real.log p * Real.exp m.band.left
  have ep : 0 < e := by unfold e; positivity
  filter_upwards [eventually_ge_atTop (phase.cost (m.band.profile m.order)),
    eventually_ge_atTop (((n : ℝ) * m.order + t/e) * Real.log p)] with D fit le
  have on : P.On (basePad K p D) := by
    refine ⟨g.mono (fun j k => ?_), _, ribbon_bound g ht.le⟩
    have f : t * N j ≤ ((steps (t/e) j : ℝ)+1) * e := by
      rw [← div_le_iff₀ ep, ← div_mul_eq_mul_div]
      exact (lt_steps_add_one _ j).le
    unfold e at f; rw [← mul_assoc] at f
    refine ((k.box_fits _ (steps m.order j) ((div_le_iff₀ lp).mp hn.le) f).down
      (k.ramp_le_box _ _ _ (mul_nonneg ht.le (N_pos j).le))).digit_up
        (le_trans ?_ (steps_mono ((le_div_iff₀ lp).mpr le) j))
    apply Nat.le_floor
    push_cast
    rw [add_mul,mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (steps_le m.order_pos.le j) (by positivity))
      (steps_le (by positivity) j)
  exact ⟨on, (h.candidate _ _ _ _ m.order_pos ht fit).unique
    (ribbon_candidate g m.order_pos ht ⟨on.isSafe,on.loss_eq_zero _ _ _ (tile_width ..).le⟩)⟩

private lemma fly {adm : ∀ i, Admissibility p (gs i)}
    (g : ∀ᶠ j in U.f, (S j).Geometry σ) (h : C.Testing L S phase)
    {ρ : Gp p → K.G} {w v n : ℝ} (hw : 0 < n*w) (hv : 0 < n*v) (m : Marker K.G)
    (good : ∀ᶠ i in U.f, ∀ j, adm i d q j →
      Smooth j (flight (S i) q ρ m (steps m.order i) (n*w*N i) (n*v*N i))) :
    ∀ᶠ D in atTop, Nonempty (Projection.Airborne L adm ρ q (C.kiteFamily ρ q w v n m D)) := by
  let c := m.shift (offC q) (ρ q.gc)
  let t := m.shift (offT q)
  let P (r : Marker K.G) := ribbon S r.band r.order
  let z i := flight (S i) q ρ m (steps m.order i) (n*w*N i) (n*v*N i)
  filter_upwards [eventually_ge_atTop 0, cast_kite g h c hv,
    eventually_all.mpr (fun x => cast_kite g h (t x) hw)] with D hd vc vt
  let b := basePad K p D
  let f i := (b.red i).toAddMonoidHom
  let y i s := ((z i s).view (f i)).state
  have e i x : y i (.inr (.inr x)) = 0 := by
    change (Echo.view ⊥ _).state = _
    rw [(Echo.rep_bot (p := f i) (b.surjective_red i)).details.view_eq, Em.c_zero]; rfl
  refine airborne b ((tile_width ..).le.trans (max_le le_rfl hd)) y ?_ ?_ e ?_
  · rintro (_| (x|x))
    · exact ⟨_, vc.1.nonneg L, (vc.1.rep L).state,
        congrArg Em.state (vc.2.trans (vc.1.out ..))⟩
    · have r := vt (ρ (q.gt x))
      exact ⟨_, r.1.nonneg L, (r.1.rep L).state,
        congrArg Em.state (r.2.trans (r.1.out ..))⟩
    · refine ⟨0, le_rfl, (L.zeroAt _).congr (Eventually.of_forall fun i => (e i x).symm), ?_⟩
      erw [send, Feed.zero]; rfl
  · intro i x x' l
    exact congrArg (fun g => ((P (t g) (n*w) i).view (f i)).state) l
  · filter_upwards [good,vc.1.fits,eventually_all.mpr (fun x => (vt x).1.fits)]
      with i g c t j h
    apply g j h (f i)
    rintro (_| (x|x))
    · exact c
    · exact t _
    · exact (Echo.rep_bot (b.surjective_red _)).fits
variable {ds : ∀ i, Jets (gs i) p}

omit [Gauge G] in
theorem travel {adm : ∀ i, Admissibility p (gs i)}
    (eng : ∀ᶠ i in U.f, Glide (ds i) (adm i))
    (h : C.Testing L (series ds K σ) phase)
    (ρ : Gp p → K.G) (hr : ∀ g x, σ (ρ g x) = g • σ x) :
    C.Travels L adm ρ := by
  have k := eng.mono (fun _ a => a.build)
  have := gauge L k
  intro d q clear w v n hw hv hn e m mobile
  refine fly (k.mono (fun _ a => a.geometry σ)) h (by positivity) (by positivity) m ?_
  filter_upwards [eng, (tendsto_steps_atTop m.order_pos).eventually (eventually_ge_atTop 1)]
    with i g s j a
  have p := N_pos i
  have b := q.contact_pos
  have l : m.order * N i ≤ 2 * steps m.order i := by
    have : (1:ℝ) ≤ steps m.order i := by exact_mod_cast s
    linarith [lt_steps_add_one m.order i]
  have f (u x) (h : 100 * n * u ≤ m.order * Real.exp x * q.contact) :
      50 * (n*u*N i) ≤ steps m.order i * Real.exp x * q.contact := by
    linarith only [mul_le_mul_of_nonneg_right h p.le,
      mul_le_mul_of_nonneg_right l (show 0 ≤ Real.exp x * q.contact by positivity)]
  refine g.smooth σ ρ hr q clear j a _ _ s _ _ (by positivity) ?_
    (f _ _ mobile.term) (f _ _ mobile.center)
  have : 0 < (q.denom : ℝ) := by exact_mod_cast q.denom_pos
  rw [e, Drift.Trial.η]
  field_simp

end Jets
end OAI.NumberTheory.Langlands.WeightMonodromy
