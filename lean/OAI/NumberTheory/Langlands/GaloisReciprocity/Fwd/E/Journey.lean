module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Charts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.VisitFacts
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy

/-!
# Fixed-prime journeys

On any visit with pitch-aligned addresses, the exact low/high row dictionary
at all fixed pitches; also approximate dictionary hits at remote pitches.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {f : Farm P U} {y : f.State} {p : Nat.Primes} {v : Visit y}

lemma Farm.reach (f : Farm P U) (j : ℤ) : f.Reach (fun _ => j) := by
  filter_upwards [f.lim_m.eventually (eventually_ge_atTop (max 1 j.natAbs))] with i hi
  have h := (le_max_right _ _).trans hi
  have k := (le_max_left _ _).trans hi
  unfold Station.reach
  exact le_trans (show |j| ≤ (f i).m by simpa using Int.ofNat_le.mpr h)
    (le_self_pow₀ (by exact_mod_cast k) (by decide))

abbrev basePitch {n : ℕ} (t : Fin n) : ℤ := 0 + t.val

namespace Visit.Route

variable (r : v.Route)

/-- Aligned orbit data for a pane. -/
structure Map (p : Nat.Primes) (z : v.cal.Pane) where
  x : ℝ
  β : P.G (f z.1).m
  φ : P.G (f z.1).m

instance (p : Nat.Primes) (z : v.cal.Pane) : Nonempty (Map p z) := ⟨⟨0,1,1⟩⟩

def Fits {z : v.cal.Pane} (m : Map p z) : Prop :=
  IsConj (P.step (f z.1).m p) m.φ ∧
    ∀ j : ℤ, (f z.1).reach j →
      Packet.mesh (f z.1).m (Packet.shift m.x p j) ((f z.1).stamp (r.pitch z.1 z.2 j)) ∧
      (f z.1).code (r.pitch z.1 z.2 j) = m.β * m.φ ^ j

def map (p : Nat.Primes) (z : v.cal.Pane) : Map p z :=
  Classical.epsilon (fun m => r.Fits m)

/-- Uniform hypotheses used for the dictionary expansions. -/
structure Post (p : Nat.Primes) (z : v.cal.Pane) : Prop where
  map : r.Fits (r.map p z)
  reach : ∀ t : P.Idx p, (f z.1).reach (basePitch t)
  modest : ∀ c, P.Coeff (f z.1).m 1 c → (v.date z.1).Modest c
  ready : P.Ready (f z.1).m
  cross : ∀ j, P.Cross (f z.1).m p j
  express : P.Express (f z.1).m p

lemma post (hp : p ∈ P.sig.good) (h : r.Tracks p) :
    ∀ᶠ z in v.cal.all, r.Post p z := by
  have reach : ∀ᶠ i in U.f, ∀ t : P.Idx p, (f i).reach (basePitch t) :=
    Filter.eventually_all.mpr (fun _ => f.reach _)
  rw [v.eventually_all]
  filter_upwards [h, reach, v.modest, f.ready,
    f.lim_m.eventually (P.valid.dictionary hp)] with i hi hr m a d pane
  refine ⟨Classical.epsilon_spec ?_, hr, m, a, d.1, d.2⟩
  obtain ⟨x, β, φ, hφ, hfit⟩ := hi pane
  exact ⟨⟨x, β, φ⟩, hφ, hfit⟩

def factor (p : Nat.Primes) (b : Ori) (d : I → ℤ) : v.cal.Pane → ℂ :=
  v.factor b (r.addr d) fun z => Packet.shift (r.map p z).x p (d z.1)

lemma lim_factor (hp : p ∈ P.sig.good) (h : r.Tracks p) (b : Ori)
    {d : I → ℤ} (hd : f.Reach d) :
    Tendsto (r.factor p b d) v.cal.all (𝓝 1) := by
  apply v.lim_factor
  filter_upwards [r.post hp h, v.tends.eventually hd] with z hz hr using (hz.map.2 _ hr).1

def book (p : Nat.Primes) : v.cal.Dictionary (P.V p) (P.r p) where
  basis := P.basis p 0
  row b t := v.row b (r.addr (fun _ => basePitch t))
  factor b t := r.factor p b (fun _ => basePitch t)

lemma valid (hp : p ∈ P.sig.good) (h : r.Tracks p) :
    (r.book p).Valid where
  tends b t := r.lim_factor hp h b (d := fun _ => basePitch t) (f.reach _)
  gram j k := by
    filter_upwards [r.post hp h] with z hz
    let m := r.map p z
    let i := basePitch j
    let l := basePitch k
    let x := Packet.shift m.x p
    have loc : Packet.shift (x i) p (l-i) = Packet.shift m.x p l := by
      dsimp [x, Packet.shift]
      rw [Int.cast_sub]
      ring
    obtain ⟨mi, ci⟩ := hz.map.2 i (hz.reach j)
    obtain ⟨ml, cl⟩ := hz.map.2 l (hz.reach k)
    rw [← loc] at ml
    obtain ⟨c, hc, σ, raw⟩ := hz.cross (l-i) (x i) _ _ mi ml
    refine ⟨c, hz.modest c hc, ?_, ?_⟩
    · rw [loc] at σ
      simp only [book, P.valid.basis hp, P.valid.gram hp]
      exact σ
    · specialize raw (m.β * m.φ ^ i) m.φ hz.map.1
      rw [mul_assoc, ← zpow_add, show i + (l-i) = l by omega, ← ci, ← cl] at raw
      exact raw

def gamma (p : Nat.Primes) (b : Ori) (d : I → ℤ) (z : v.cal.Pane) (t : P.Idx p) : ℂ :=
  r.factor p b d z * orient b (P.coord p 0 (d z.1) t) / (r.book p).factor b t z

lemma expansion (hp : p ∈ P.sig.good) (h : r.Tracks p) (b : Ori)
    {d : I → ℤ} (hd : f.Reach d) :
    v.cal.Expansion (v.row b (r.addr d)) ((r.book p).row b) (r.gamma p b d) := by
  filter_upwards [r.post hp h, v.tends.eventually hd] with z hz hr
  let m := r.map p z
  let stamp := fun j => (f z.1).stamp (r.pitch z.1 z.2 j)
  have hd := hz.map.2 _ hr
  have hb (t : P.Idx p) := hz.map.2 _ (hz.reach t)
  obtain ⟨c, hc, raw⟩ := hz.express b (d z.1) 0 m.x (stamp (d z.1))
    (stamp ∘ basePitch) hd.1 (fun t => (hb t).1)
  refine ⟨c, fun t => ⟨hz.modest _ (hc t).1, ?_⟩, ?_⟩
  · apply (eq_div_iff ?_).mpr
    · rw [show orient b = b.act by cases b <;> rfl]
      exact (hc t).2
    · exact Complex.ofReal_ne_zero.mpr (hz.ready.fac_pos ..).ne'
  · specialize raw m.β m.φ hz.map.1
    rw [← hd.2] at raw
    refine raw.trans (Finset.sum_congr rfl fun t _ => ?_)
    rw [← (hb t).2]
    rfl

lemma hit (hp : p ∈ P.sig.good) (h : r.Tracks p) (b : Ori) (j : ℤ) :
    (r.book p).Hit b (v.row b (r.addr (fun _ => j))) (P.v p j) :=
  ⟨_, r.lim_factor hp h b (f.reach j), r.expansion hp h b (f.reach j)⟩

private lemma continuous_orient (b : Ori) : Continuous (orient b) := by
  cases b <;> simp only [orient] <;> fun_prop

lemma near (hp : p ∈ P.sig.good) (h : r.Tracks p) (b : Ori)
    {d : I → ℤ} (hd : f.Reach d) {w}
    (hw : Tendsto (fun i => P.v p (d i)) U.f (𝓝 w)) :
    (r.book p).Near b (v.row b (r.addr d)) w := by
  refine ⟨_, r.expansion hp h b hd, fun t => ?_⟩
  have hcoord : Continuous (fun v => orient b (((P.basis p 0).repr v) t)) :=
    (continuous_orient b).comp ((P.basis p 0).coord t).continuous_of_finiteDimensional
  have := ((r.lim_factor hp h b hd).mul ((hcoord.tendsto w).comp (hw.comp v.tends))).div
    ((r.valid hp h).tends b t) one_ne_zero
  rw [one_mul, div_one] at this
  exact this

end Visit.Route

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
