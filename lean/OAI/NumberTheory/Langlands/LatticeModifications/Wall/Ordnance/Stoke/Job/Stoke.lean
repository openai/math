module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Kit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Baste.Run.Press

/-!
# Stoking the press

Inner kit step: fixer chooses parameters meeting the inequalities.
At a label mask the keeper supplies keys. Use their well prices
as guards over a canvas run. At every hit these are already forcing
their maximum price unless the label took us out. Lost weight
is bounded with the broader (unclipped) key fee and a domination
test which does not depend on slopes or labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

open AG Farm Insertion Filter

namespace Stoke

variable {R : Roster} {S : Shape R} {A : Ordnance S} {X : A.Rig}
  {I : Type} [Fintype I] [LinearOrder I] [Nonempty I]

structure Job (X : A.Rig) (I : Type) [Fintype I] [LinearOrder I] [Nonempty I] where
  p : Album A
  r : Riff X
  U : r.Labels
  w : Bean X.Fingers Unit I
  L : X.Chord
  d : X.Notes
  M : X.Chord
  H : X.Chord
  ε : ℝ
  τ : ℝ
  a : ℝ
  u : ℝ
  b : Baste I

namespace Job
variable (j : Job X I)

def net := j.L - X.farm.cl j.d
def fee := j.a / j.r.slope
def day := j.r.slope * j.τ

structure Ready : Prop where
  paid : PaidCrop j.p
  piano : A.Klavier
  works : j.r.Works j.p j.w (fun _ => j.M) j.H
  windows : j.r.WellRead j.U
  nonneg (x : X.Fingers) : 0 ≤ x.eval j.d
  duration : 0 < j.τ
  time : Till.Cash j.τ
  cover : j.r.J - j.day • j.M ∈ X.farm.special.gd.weak
  small : j.r.waste j.p j.U ≤ j.day^S.dim * j.ε
  slope : 0 < j.a
  value : Till.Cash j.a
  pay : j.net - j.fee • j.H ∈ X.farm.special.gd.weak
  spare (t : ℝ) : 0 ≤ t → t ≤ j.b.c.d * j.b.c.σ →
    j.net - t • j.M ∈ X.farm.special.gd.weak
  unit : 0 < j.u
  cash : Till.Cash j.u
  short : j.τ*j.u ≤ j.r.bound
  size : j.b.c.d = S.dim
  snug : j.b.Snug j.w j.u (j.a*j.τ)
  deep : j.b.Reaches j.w j.u (j.r.boost * j.day)

def Output : Prop :=
  ∃ (Y : A.Rig) (e : X.Arrow Y) (g : Y.Notes) (f : Y.farm.Print j.b.knot),
    Ticket j.r j.p j.U j.w j.L j.d j.a (j.τ*j.u) j.u ((j.p.crop X).gross j.M - j.ε) e g f

variable {Y : A.Rig}

def run (k : j.r.Keys Y) : j.b.Run X.Fingers Y.Fingers where
  w := j.w
  π := k.a.drop
  u := j.u
  cap := j.fee • k.turn j.u (j.τ * j.u)
  ρ := j.a * j.τ

namespace Ready
variable {j} (h : j.Ready)
include h

lemma light : 0 < j.day := mul_pos h.works.slope h.duration
lemma mint : Till.Cash j.day := h.works.slopeCash.mul h.time

lemma fee_pos : 0 < j.fee := div_pos h.slope h.works.slope

lemma fee_cancel : j.fee * j.r.slope = j.a := div_mul_cancel₀ _ h.works.slope.ne'

lemma max : j.fee * j.day = j.a * j.τ := by rw [day,← mul_assoc,h.fee_cancel]

lemma duration_price : j.r.slope * (j.τ*j.u) / j.u = j.day := by
  rw [← mul_assoc,mul_div_cancel_right₀ _ h.unit.ne']; rfl

variable {k : j.r.Keys Y}
  (keys : Riff.Keys.Play j.p k j.U j.w (fun _ => j.M) j.H)
include keys

lemma charge {y} (hit : j.b.Hit j.w j.u (k.a.drop y)) : j.day * j.u ≤ k.full y := by
  obtain ⟨n,hn,hh⟩ := h.deep _ hit
  rw [mul_assoc] at hh
  exact (mul_le_mul_iff_right₀ h.works.boost).mp (hh.trans (keys.broad y n hn))

lemma cap_cases {y} (hit : j.b.Hit j.w j.u (k.a.drop y)) :
    (j.run k).cap y = j.a*j.τ ∨ ((j.run k).cap y = 0 ∧ k.Lost y) := by
  change j.fee * min (k.good y / j.u) _ = _ ∨ (j.fee * min (k.good y / j.u) _ = 0 ∧ k.good y < _)
  rw [h.duration_price]
  have high := h.charge keys hit
  rcases keys.cut y with ok | bad
  · left; rw [ok,min_eq_right ((le_div_iff₀ h.unit).mpr high),h.max]
  · right; rw [bad,zero_div,min_eq_left h.light.le,mul_zero]
    exact ⟨rfl,(mul_pos h.light h.unit).trans_le high⟩

lemma turn (y : Y.Fingers) : k.turn j.u (j.τ*j.u) y ∈ Set.Icc 0 j.day :=
  ⟨keys.turn_nonneg h.works h.unit (mul_pos h.duration h.unit).le y,
    (min_le_right _ _).trans_eq h.duration_price⟩

lemma cap_range (y : Y.Fingers) : (j.run k).cap y ∈ Set.Icc 0 (j.a*j.τ) :=
  ⟨mul_nonneg h.fee_pos.le (h.turn keys y).1,
    (mul_le_mul_of_nonneg_left (h.turn keys y).2 h.fee_pos.le).trans_eq h.max⟩

lemma good : (j.run k).Good (Y.till j.u) (k.chord j.M) (k.chord j.net) where
  snug := h.snug
  nonneg y := (h.cap_range keys y).1
  pawns _ hit pos := (h.cap_cases keys hit).resolve_right (fun he => pos.ne' he.1)
  till := h.piano.good Y h.unit h.cash
  money := rfl
  etched := keys.etch h.unit h.cash
  gold := by
    have turn := keys.gold h.works h.piano h.unit h.cash (h.time.mul h.cash)
    have cf : Till.Cash j.fee := h.value.div h.works.slopeCash
    refine (turn.smul cf h.fee_pos.le).enlarge ?_
    rw [← map_smul, ← map_sub]
    exact k.chord_weak h.pay
  dom t ht ht' := by
    have high := k.chord_weak (u := j.u) (h.spare t ht ht')
    rw [map_sub,map_smul] at high
    exact high

lemma loss :
    ∀ᶠ i in (Y.till j.u).filter,
      (j.run k).Loss (Y.till j.u) (k.chord j.M) i (j.p.crop i.val) j.ε := by
  have g := h.good keys
  have conserve := k.chord_weak (u := j.u) h.cover
  rw [map_sub,map_smul] at conserve
  have budget := keys.ration h.unit h.cash g.bill Till.Cash.one.neg
    (fun y => (g.bill_bounds y).1) h.light.le h.mint conserve
  filter_upwards [budget] with i lim s hs
  apply (mul_le_mul_iff_right₀ (pow_pos h.light S.dim)).mp
  refine le_trans ?_ h.small
  refine lim s (fun n hn => ?_)
  obtain ⟨hit,miss⟩ := hs n hn
  intro y
  refine ⟨((h.cap_cases keys hit).resolve_left miss).2, le_trans ?_ (h.charge keys hit)⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right h.light.le (by linarith [(g.bill_bounds y).2])) h.unit.le

lemma welled {i : Y.Above}
    (s : (j.run k).Scale (Y.till j.u) (k.chord j.M) (k.chord j.net) i)
    (echo : j.r.Echo j.p j.U (j.τ*j.u) ((Y.till j.u).fee i (k.turn j.u (j.τ*j.u)))) :
    ∃ g : i.val.Notes, Welled j.r j.p j.U (j.τ*j.u) g ∧
      (Y.till j.u).fee i (j.run k).cap = j.a • g ∧
      ∀ z, z ∈ ((j.run k).printAt (Y.till j.u) i).hall → z.eval g = j.τ*j.u := by
  obtain ⟨d,hd,hf⟩ := echo
  let g := ∑ n, d n
  have e : (Y.till j.u).fee i (j.run k).cap = j.a • g := by
    change (Y.till j.u).fee i (j.fee • _) = _
    rw [map_smul,hf,smul_smul,h.fee_cancel]
  have read (z : i.val.Fingers) :
      j.a * z.eval g = j.u * (j.run k).cap ((Y.till j.u).look i z) := by
    rw [← smul_eq_mul, ← map_smul, ← e]
    exact s.cap z
  have amount : j.a * (j.τ * j.u) = j.u * (j.a * j.τ) := by ring
  refine ⟨g,⟨⟨mul_pos h.duration h.unit,h.time.mul h.cash,h.short⟩,
    ⟨d,hd,rfl⟩,?_⟩,e,?_⟩
  · intro z
    obtain ⟨lo,hi⟩ := h.cap_range keys ((Y.till j.u).look i z)
    constructor <;> apply (mul_le_mul_iff_right₀ h.slope).mp
    · rw [read,mul_zero]
      exact mul_nonneg h.unit.le lo
    · rw [read,amount]
      exact mul_le_mul_of_nonneg_left hi h.unit.le
  · intro z hz
    apply mul_left_cancel₀ h.slope.ne'
    rw [amount,read,s.opens hz]
    rfl

lemma deliver : j.Output := by
  let D := Y.till j.u
  have many : D.filter.NeBot := h.piano.many
  have echoes := keys.echo h.unit h.cash (mul_pos h.duration h.unit) h.short (h.time.mul h.cash)
  obtain ⟨i,s,l,v⟩ := ((h.good keys).scale.and ((h.loss keys).and echoes)).exists
  obtain ⟨g,wg,eg,hit⟩ := h.welled keys s v
  let e := k.openArrow i
  let d := e.transplant.fee j.d
  let f := (j.run k).printAt D i
  have nn (z : i.val.Fingers) : 0 ≤ z.eval d := by
    unfold d
    rw [e.eval_drop]
    exact h.nonneg _
  have net : e.chime j.L = i.val.farm.cl d + k.chord j.net i := by
    have dc : i.val.farm.cl d = e.chime (X.farm.cl j.d) := (h.piano.ok e).cl j.d
    rw [dc,k.chord_apply]
    change _ = _ + e.chime (j.L - _)
    rw [map_sub,add_sub_cancel]
  have gain := s.award (h.paid.detailed _) (by rw [h.paid.dim,h.size]) l
  have gross : (j.p.crop i.val).gross (k.chord j.M i) = (j.p.crop X).gross j.M := by
    rw [k.chord_apply,h.paid.gross]
  refine ⟨i.val,e,g,f.augment d,?_⟩
  refine ⟨?_,?_,⟨?_,?_⟩,wg,?_,?_⟩
  · rw [net,← eg]
    exact s.valid.augment nn
  · rw [net,← gross]
    exact gain.augment d
  · intro b z hz
    rw [Print.region_augment] at hz
    exact (s.active hz).1
  · intro b z hz
    rw [Print.hall_augment] at hz
    change z.eval (d + f.top) - z.eval (d + (f.tip b).apex) = _
    rw [map_add,map_add,add_sub_add_left_eq_sub]
    exact s.share b hz
  · rw [Print.hall_augment]
    exact hit
  · intro z
    rw [Print.top_augment,map_add]
    exact add_le_add_right (s.max z) _

omit keys in
lemma output : j.Output := by
  have : Nonempty A.Rig := ⟨X⟩
  have := h.piano.directed
  obtain ⟨Y,k,hk⟩ := (h.works.keys h.windows).exists
  exact h.deliver hk

end Ready
end Job
end Stoke

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
