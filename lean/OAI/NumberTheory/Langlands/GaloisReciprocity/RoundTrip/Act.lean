module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip.Meter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LockIn
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.EmitterBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpSat

/-!
# Common stage of a probe performance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
open ArithmeticIntersections Packet Fwd Filter
open scoped Topology Ac
variable {L : ℝ} {t : Terrain} {f : Fixture L} {v : Venue f} {D : Desk t}


structure Act (v : Venue f) (D : Desk t) where
  b : Broadcast v D
  X : t.Frame L
  q : Probe L
  fast : Swift t q
  horizon : Horizon t.good

namespace Act
variable (s : Act v D) {a g : Mat}

abbrev w := dial s.X
abbrev Y := s.fast.frame
abbrev μ := s.X.val.mass
abbrev depth := s.q.depth s.X
abbrev samples := s.q.samples t.good s.X
abbrev sum := s.q.total t.good s.X

abbrev redraw (B : t.Frame L) (i : Probe.Index) (p) :=
  s.b.red B s.w p 0 (s.depth i p)

abbrev cell (i : Probe.Index) (p) := s.redraw (s.Y i) i p

abbrev boardPP (i : Probe.Index) : PP Mat := PP.pi fun p => (s.cell i p).toPP

abbrev Row (a : Mat) := ∀ i, (s.boardPP i).pred a

def mid (i : Probe.Index) (p : Nat.Primes) : t.Frame L :=
  ⟨⟨shifted p (-1) (s.Y i).val.band, s.X.val.age, s.X.val.pos⟩, by
    change (shifted _ _ _).len < _
    simpa [shifted] using (s.Y i).property⟩


abbrev cellObj (B : t.Frame L) (i : Probe.Index) (p : Nat.Primes) (a : Mat) :=
  v.B.P.reduce p 0 (s.depth i p) ((s.b.T.array a).S B s.w).obj

def mic (i : Probe.Index) (p : Nat.Primes) (a : Mat) :
    Mor (s.cellObj (s.Y i) i p a) (s.cellObj s.X i p a) :=
  (s.b.T.array a).cross p (s.mid i p) (s.Y i) s.w 0 (s.depth i p) ≫ₐ
    (s.b.T.array a).resR p s.X (s.mid i p) s.w 0 (s.depth i p)

def floor (x : D.F.pred a) : s.Row a :=
  fun i p => (s.mic i p a).pull (s.b.wave s.X s.w p 0 (s.depth i p) x)

def roof (x : D.F.pred a) : s.Row a :=
  fun i p => s.b.wave (s.Y i) s.w p 0 (s.depth i p) x

def volume (r : s.Row a) (i : Probe.Index) : ℝ :=
  s.sum i fun p => rk (r i p)

def noise (B : Probe.Index → t.Frame L) (u : Mor a g) (x : D.F.pred a)
    (y : D.F.pred g) (i : Probe.Index) : ℝ :=
  s.sum i fun p => s.b.noise (B i) s.w p 0 (s.depth i p) u x y

def Quiet (B : Probe.Index → t.Frame L) : Prop :=
  ∀ {a g} (u : Mor a g) x y, Tendsto (s.noise B u x y) s.q.flt (𝓝 0)

def Loud : Prop :=
  ∀ {a} (x : D.F.pred a), Tendsto (s.volume (s.floor x)) s.q.flt (𝓝 (rk x * s.μ))

def Ready := s.Loud ∧ s.Quiet (fun _ => s.X) ∧ s.Quiet s.Y

structure Live (i : Probe.Index) : Prop where
  age : (s.Y i).val.age < s.X.val.age
  mass : (s.Y i).val.mass < s.w

lemma live : ∀ᶠ i in s.q.flt, s.Live i := by
  filter_upwards [s.fast.age.eventually (gt_mem_nhds s.X.val.pos),
    s.fast.mass.eventually (gt_mem_nhds (dial_pos s.X))] with i a m
  exact ⟨a,m⟩

lemma mono (i) {x y} (h : ∀ p ∈ s.samples i, x p ≤ y p) : s.sum i x ≤ s.sum i y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum h) (s.q.beta_pos _).le

lemma congr (i) {x y} (h : ∀ p ∈ s.samples i, x p = y p) : s.sum i x = s.sum i y :=
  (s.mono i (fun p hp => (h p hp).le)).antisymm (s.mono i (fun p hp => (h p hp).ge))

lemma sum_zero (i) : s.sum i (fun _ => 0) = 0 := by simp [sum,Probe.total]

lemma add (i) (x y) :
    s.sum i (fun p => x p + y p) = s.sum i x + s.sum i y := by
  simp [sum,Probe.total,Finset.sum_add_distrib,add_div]

lemma sub (i) (x y) :
    s.sum i (fun p => x p - y p) = s.sum i x - s.sum i y := by
  simp [sum,Probe.total,Finset.sum_sub_distrib,sub_div]

lemma mul (i) (x) (c : ℝ) :
    s.sum i (fun p => x p * c) = s.sum i x * c := by
  simp [sum,Probe.total, ← Finset.sum_mul]; ring

lemma mid_le {i p} (hp : p ∈ s.samples i) : s.mid i p ≤ s.X :=
  ⟨Probe.sample_band hp, le_rfl⟩

variable {s} {i : Probe.Index}

lemma Live.pos (h : s.Live i) (p) : 0 < s.depth i p := Probe.depth_pos h.age p

lemma Live.cross (h : s.Live i) {p} (hp : p ∈ s.samples i) :
    Cross p 1 (s.mid i p).val (s.Y i).val 0 (s.depth i p) := by
  have lens := s.fast.lens_of_sample h.age hp
  refine ⟨?_, h.age, lens.pos.le, ?_⟩
  · simp [mid,shifted]
    ext <;> simp [FBand.shift]
  · rw [sub_zero]
    refine lens.le.trans (le_of_eq ?_)
    dsimp [aperture,crossDepth,mid,Y,Swift.frame,Terrain.shortFrame]
    rw [min_comm]; ring

lemma Live.ev (h : s.Live i) {p} (hp : p ∈ s.samples i)
    (valid : (s.b.T.array a).Valid) :
    s.mic i p a ≫ₐ (s.b.T.array a).evR p s.X s.w 0 (s.depth i p)
      = (s.b.T.array a).evR p (s.Y i) s.w 0 (s.depth i p) := by
  have pu := (dial_pos s.X).le
  rw [mic,Mor.seq_assoc, valid.res_evR p (s.mid_le hp) pu]
  exact valid.cross_ev (h.cross hp) pu

variable (s)

/-- Cell unit scale and total unit scale. -/
def scale (i : Probe.Index) (p : Nat.Primes) : ℝ := s.depth i p * (s.Y i).val.mass
def gain (i : Probe.Index) := s.sum i (s.scale i)

lemma scale_weights (i) (x : Nat.Primes → ℝ) :
    s.sum i (fun p => s.scale i p * x p) =
    ∑ p ∈ s.samples i, s.q.sampleWeight s.X i p * x p := by
  unfold sum Probe.total scale Probe.sampleWeight Probe.beta
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  change s.depth i p * (s.q.high i).mass * x p / _ = s.depth i p / _ * x p
  field_simp [(Probe.scale_pos i).ne', (s.q.high i).mass_pos.ne']

lemma gain_lim : Tendsto s.gain s.q.flt (𝓝 s.μ) := by
  refine (s.fast.sample_mass s.horizon s.X).congr fun i => ?_
  simpa only [mul_one] using! (s.scale_weights i (fun _ => 1)).symm

lemma meter_eq (live : s.Live i) (valid : (s.b.T.array a).Valid) (x y : D.F.pred a) :
    meter s.b s.fast s.X s.w x y i =
      s.volume (fun j => s.floor x j ⊓ s.roof y j) i := by
  refine s.congr i ?_
  intro p hp
  let u := s.depth i p
  let P := v.B.P
  let T := s.b.T.array a
  let lo := T.evR p s.X s.w 0 u
  let hi := T.evR p (s.Y i) s.w 0 u
  let X := s.b.wave s.X s.w p 0 u x
  let Y := s.roof y i p
  have := valid.places.spec (p := p) trivial
  have el : P.sp p 0 u (T.T s.w) (stamp s.b s.X s.w x) = lo.push X :=
    ((v.B.P.spec p).push_sp_sat _ _ _ _ (valid.ev_sat (lt_dial s.X)) _).symm
  have eh : P.sp p 0 u (T.T s.w) (stamp s.b (s.Y i) s.w y) = hi.push Y :=
    ((v.B.P.spec p).push_sp_sat _ _ _ _ (valid.ev_sat live.mass) _).symm
  change rk (P.sp p 0 u (T.T s.w) (stamp s.b (s.Y i) s.w y) ⊓
    P.sp p 0 u (T.T s.w) (stamp s.b s.X s.w x)) = rk ((s.mic i p a).pull X ⊓ Y)
  have e : hi.pull (lo.push X) = (s.mic i p a).pull X := by
    rw [show hi = _ from (live.ev hp valid).symm, Mor.seq_pull]
    erw [(valid.evR_monic p (lt_dial s.X) ..).pull_push]
  erw [eh, el, ← Mor.push_inf_pull, e, inf_comm]
  exact Arith.deg_push_of_monic _ (valid.evR_monic p live.mass ..) _

end Act

end OAI.NumberTheory.Langlands.GaloisReciprocity.RoundTrip
