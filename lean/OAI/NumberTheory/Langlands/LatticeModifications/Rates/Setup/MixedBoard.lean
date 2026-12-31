module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Setup.PrismBoard
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Rehearsals pay the mixed prism
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

namespace Setup
open Lab EN Real Compression Bays

variable {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {s : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c} {t : Tuner} {G : Geo K}

variable {q : Setup A t h s}

abbrev lvl (q : Setup A t h s) (b : q.R.Packet) (i : q.R.Row b) := q.level ⟨b,i⟩

lemma flow {B : q.R.Brush} (h : Reel.Flow q.level B) (b) :
    Mixer.Flow (q.lvl b) (B b) := ⟨h.diagonal b,h.step⟩

structure Mill (q : Setup A t h s) where
  router (b : q.R.Packet) : Mixer.Router (q.R.Ax h b) t s (q.R.Row b)
  works (b) : Mixer.Works (q.lvl b) (router b)

lemma mill (hs : Preflight h t s) (hq : q.Fits) : Nonempty (Mill q) := by
  choose g hg using fun b =>
    hs.mixer (q.R.summand b) _ (hq.size.card_row b) (q.lvl b)
      (fun i => hq.size.level_bound ⟨b,i⟩)
  exact ⟨g,hg⟩

def Mill.wire (m : Mill q) (B : q.R.Brush) (F : q.R.Swatch h) : q.Circuit :=
  fun b => m.router b (B b) (F b)

lemma Mill.routed (m : Mill q) {B : q.R.Brush} (hb : Reel.Flow q.level B)
    (F : q.R.Swatch h) (b) :
    Mixer.Routed (B b) (m.wire B F b) :=
  (m.works b).routed (flow hb b) _

abbrev BankRays (q : Setup A t h s) (G : Geo K) := ∀ i, Echo G (q.bank i)

def line (Q : Choir A G p) (x : q.R.Paint h p) (D : ℝ) : q.Voices G :=
  fun j => played (Q.model _) (q.msg j) (x j).T.Λ (x j).T.M D

namespace Screen

variable [GenericKit.{0}] [VelocityKit.{0}]
  {Q : Choir A G p} (hs : q.Screen Q)
  {a : Arcade q.m (cap s)} {T : q.R.Film h p} {x : q.R.Paint h p}

include hs

section
variable [ShellAPI] [SpliceAPI] (ht : Reel.Reasonable T (body s))
         (hx : x.Valid s (depth s a.u) T)
include ht hx

private lemma slot_error (j) :
    let D := depth s a.u
    dist ((q.band.note Q j (T j)).point D) (line Q x D j) ≤
      5*(Ink.zoom s).soot*D*√(q.R.rate j.1) := by
  intro D
  have hd : 0 ≤ D := by unfold D depth; positivity
  have tune := hs.strong.inTune hs.valid ht j
  have eq := ((hs.valid.player (q.R.rate j.1)).moves (hs.strong.ripe j).valid).see_eq
    (ht j).1.step (hx j).sane.step hd (hx j).see
  have error := tune.error (q.R.rate j.1) hd
  rw [eq] at error
  exact error

private lemma echo_error {y : q.BankRays G}
    (hy : ∀ i, Mimes q.m s a.u (y i) (q.echo Q T i)) :
    let D := depth s a.u
    √(workerClock q.m) * dist ((signal q.bank y).point D) (pool (store (line Q x D)))
      ≤ D / cap s ^ 50 := by
  intro D
  have hd : 0 < D := by unfold D depth; positivity
  let v : q.Voices G := fun j => (q.band.note Q j (T j)).point D
  have e : workerClock q.m * dist (pool (store v)) (pool (store (line Q x D)))^2 ≤
      cap s * (5*(Ink.zoom s).soot*D)^2 := by
    rw [store_dist,Finset.mul_sum]
    refine hs.sum_wt (sq_nonneg _) (fun j => ?_)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
      (hs.slot_error ht hx j) 2) (workerClock_pos q.m).le).trans_eq ?_
    rw [mul_pow (_*_*_),sq_sqrt (q.R.rate j.1).prop.le,Reel.wt_eq]
    ring
  let z := (signal q.bank y).point D
  have g : workerClock q.m * dist z (pool (store v))^2 ≤
      (cap s + 1) * (D / pot s 0.003)^2 := by
    change workerClock q.m * dist (pool (fun i => (y i).point D)) _ ^ 2 ≤ _
    rw [pool_dist,Finset.mul_sum]
    have hh (i) : workerClock q.m * dist ((y i).point D) (store v i)^2 ≤
        (D / pot s 0.003)^2 := by
      rw [← sq_sqrt (workerClock_pos q.m).le,← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (hy i) 2
    refine (Finset.sum_le_sum fun i _ => hh i).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_option,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (add_le_add_left hs.fits.size.colors _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left
    (dist_triangle z (pool (store v)) _) (sqrt_nonneg _)).trans ?_
  have gap : 1000 * s^(0.001 : ℝ) ≤ s^(0.003 : ℝ) := by growth [hs.pre.big]
  have hs₀ : (Ink.zoom s).soot ≤ (cap s ^ 100)⁻¹ := by
    have : 100 * s^(0.001 : ℝ) ≤ (Ink.zoom s).lg^2 := by growth [hs.pre.big,Ink.zoom_lg hs.pre.big.1]
    growth unfold [Micro.soot,pot,cap] [this,hs.pre.big]
  have hs₁ : cap s ^ 100 ≤ pot s 0.003 := by growth unfold [cap,pot] [hs.pre.big,gap]
  let d := dist z (pool (store v))
  let d' := dist (pool (store v)) (pool (store (line Q x D)))
  change _ * d'^2 ≤ _ at e
  change _ * d^2 ≤ _ at g
  change _ * (d+d') ≤ _
  growth [hs₀,hs₁,e,g,a.riches,workerClock_pos q.m,hd,Micro.soot_pos (Ink.zoom s),
    show 0 ≤ d from dist_nonneg,show 0 ≤ d' from dist_nonneg]

private lemma response_error {y : q.BankRays G}
    (hy : ∀ i, Mimes q.m s a.u (y i) (q.echo Q T i))
    {v : State G q.work}
    (hv : √(workerClock q.m)*dist 0 v ≤ a.u*cap s ^ 10) :
    let D := depth s a.u
    |(signal q.bank y).due q.m 0 v -
      workerClock q.m * response (pool (store (line Q x D))) D 0 v| ≤ a.tick/2 := by
  intro D
  have hd : 0 < D := by unfold D depth; positivity
  erw [Echo.due,← mul_sub,abs_mul,abs_of_pos (workerClock_pos q.m)]
  refine (mul_le_mul_of_nonneg_left (beta_near_response _ _ _ _ hd)
    (workerClock_pos q.m).le).trans ?_
  rw [RayBeam.dir_ray _ hd.le]
  let d := dist ((signal q.bank y).point D) (pool (store (line Q x D)))
  have h : √(workerClock q.m)*d ≤ D / cap s ^ 50 := hs.echo_error ht hx hy
  have hp : cap s ^ 100 ≤ pot s 0.010 := by
    have : 100 * s^(0.001 : ℝ) ≤ s^(0.010 : ℝ) := by growth [hs.pre.big]
    growth unfold [cap,pot] [hs.pre.big,this]
  let e := dist 0 v
  change _ * e ≤ _ at hv
  change _ * (e*d/D + e^2/_) ≤ _
  growth unfold [Arcade.tick] [show D = pot s 0.010 * a.u from rfl, hp,h,hv,
    show 0 ≤ e from dist_nonneg,show 0 ≤ d from dist_nonneg,workerClock_pos q.m,a.riches,a.pos]

end

variable [ThermalNaturalAPI]
    {B E : q.R.Brush} {F F' : q.R.Swatch h} (m : Mill q)
    (hx : x.Valid s (depth s a.u) T)
    (fb : Reel.Flow q.level B) (fe : Reel.Flow q.level E)
    (early : x.Ready s B F) (late : x.Ready s E F')
    {z : q.R.Temp} (hz : a.Temps z)

private def charge (_Q : Choir A G p) (x : q.R.Paint h p) (E : q.R.Brush) (z : q.R.Temp)
    (b : q.R.Packet) :=
  q.R.rate b * (Sheet.bill (p:=p) (ι:=q.R.Ax h b) (x.packet b) (E b) (fun j => z ⟨b,j⟩) +
    ∑ j, z ⟨b,j⟩ * q.cal G ⟨b,j⟩)

omit hs in
private lemma billing (Q : Choir A G p) (x : q.R.Paint h p) (E : q.R.Brush) (z : q.R.Temp) :
    x.bill q.m E z + q.salary G z = workerClock q.m * (∑ b, charge Q x E z b) := by
  change _ + (∑ j, _) = _
  rw [Reel.Paint.bill,Fintype.sum_sigma,← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Reel.wt_eq,charge,← Finset.mul_sum]
  ring

include fb fe early late

private lemma packet (b) {u : ℝ} (hu : 0 < u)
    (hx : ∀ j : q.R.Row b, ∃ T₀, (x ⟨b,j⟩).Valid s (depth s u) T₀)
    (hz : ∀ j, z ⟨b,j⟩ ∈ Set.Icc 0 (cap s ^ 6*u)) :
    let D := depth s u
    |response (send (line Q x D) b) D 0
      (before (m.wire B F) (before (m.wire E F') (send (q.temp G z))) b)
      - charge Q x (E*B) z b| ≤ q.R.rate b * u * (pot s 0.003)⁻¹ := by
  have h := (m.works b).fee (hs.valid.player (q.R.rate b)) hu _ hz (x.packet b) hx
    (flow fb b) (flow fe b) (early b) (late b)
  dsimp only [Mixer.Baseline] at h
  rw [(hs.valid.sameConstants _ 1).cLen_eq] at h
  intro D
  rw [response,before,before]
  rw [← dist_push (m.wire B F b), push_zero, ← dist_push (m.wire B F b) (push _ _),push_push_symm]
  rw [← dist_push (m.wire E F' b), push_zero, ← dist_push (m.wire E F' b) (push _ _),push_push_symm]
  exact h

include hx hz

private lemma packet_fee (b) :
    let D := depth s a.u
    |response (send (line Q x D) b) D 0
      (before (m.wire B F) (before (m.wire E F') (send (q.temp G z))) b)
      - charge Q x (E*B) z b| ≤ ∑ _j : q.R.Row b, q.R.rate b * (a.u * (pot s 0.003)⁻¹) := by
  intro D
  cases isEmpty_or_nonempty (q.R.Row b) with
  | inr ne =>
    refine (hs.packet m fb fe early late b a.pos
      (fun j => ⟨_,hx _⟩) (fun j => ⟨hz.1 _,by rw [mul_comm]; exact hz.2 _⟩)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]
    apply le_mul_of_one_le_left (mul_nonneg (q.R.rate b).prop.le (by positivity))
    exact_mod_cast Fintype.card_pos
  | inl em =>
    have eq : send (q.temp G z) b = 0 := by
      unfold send
      exact Eq.trans (congrArg _ (Subsingleton.elim _ _)) (tensPi_zero _)
    rw [before,before,eq,push_zero,push_zero,response_same]
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_eq_zero,zero_smul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h := hs.packet (z:=z) m fb fe early late b (u:=ε*pot s 0.003/q.R.rate b)
      (div_pos (by positivity) (q.R.rate b).prop) (fun j => isEmptyElim j) (fun j => isEmptyElim j)
    dsimp only at h
    rw [before,before,eq,push_zero,push_zero,response_same] at h
    refine h.trans_eq ?_
    rw [zero_add]
    have := (q.R.rate b).prop
    field_simp

private lemma mixed (d : Backdrop G (m.wire B F)) :
    let D := depth s a.u
    |workerClock q.m * response (pool (store (line Q x D))) D 0 (d.view (m.wire E F') z) -
      (x.bill q.m (E*B) z + q.salary G z)| ≤ a.tick/2 := by
  intro D
  rw [billing Q, ← mul_sub,abs_mul,abs_of_pos (workerClock_pos q.m),response,
    ← d.direct, ← d.zero,Backdrop.view,d.dist_sq,d.dist_sq,← Finset.sum_sub_distrib,
    Finset.sum_div, ← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun b _ => hs.packet_fee m hx fb fe early late hz b))
      (workerClock_pos q.m).le).trans ?_
  rw [← Fintype.sum_sigma',Finset.mul_sum]
  simp only [← mul_assoc, ← Reel.wt_eq]
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  change q.R.total q.m * _ * _ ≤ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    hs.fits.size.total a.pos.le) (by positivity)).trans ?_
  have gap : 100 * s^(0.001 : ℝ) ≤ s^(0.003 : ℝ) := by growth [hs.pre.big]
  growth unfold [Arcade.tick,cap,pot] [hs.pre.big,a.pos,gap]

variable [ShellAPI] [SpliceAPI]

lemma priced (d : Backdrop G (m.wire B F))
    (ht : Reel.Reasonable T (body s)) {y : q.BankRays G}
    (hy : ∀ i, Mimes q.m s a.u (y i) (q.echo Q T i)) :
    |(signal q.bank y).due q.m 0 (d.view (m.wire E F') z) -
      (x.bill q.m (E*B) z + q.salary G z)| ≤ a.tick :=
  (abs_sub_le ..).trans ((add_le_add
    (hs.response_error ht hx hy (hs.cool d (m.wire E F') a z hz))
    (hs.mixed m hx fb fe early late hz d)).trans_eq (add_halves _))

end Screen
end Setup
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
