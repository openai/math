module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rally
import OAI.NumberTheory.Langlands.LatticeModifications.Ordinary.Valid

/-!
# Price comparison using rallies

We can transfer even the cost column of a bid by appealing to a second
winner in the target campaign — whom we can bill at the source.

See `Leaflet` for making the second winner by the ordinary greedy mechanism
on remote offers. (Historical note: `Rally` also mentions sufficiency via a
different argument, a penalized rank maximization; we don't develop that here.)
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mission
open Filter _root_.Topology Supply
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}

/-- Relative cost comparison (positive reference rank works at any scale). -/
@[expose] public def Cheaper {I : Type} (U : UFrame I) (a b : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, a i ≤ (1 + ε) * b i

/-! ## Comparing prices -/

public section

variable {I : Type}

/-- A microscopic price tag: the face value `v`, to measure in positive units `d`. -/
structure Fee (U : UFrame I) where
  d : I → ℝ
  pos (i) : 0 < d i
  v : ℝ

namespace Fee

omit [GenericKit]

variable {U : UFrame I} (f : Fee U)

@[expose] def Within (a : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, a i ≤ (f.v + ε) * f.d i

@[expose] def Covers (a : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, (f.v - ε) * f.d i ≤ a i

@[expose] def Same (a b : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, |a i - b i| ≤ ε * f.d i

variable {f} {a b : I → ℝ}

lemma Same.symm (h : f.Same a b) : f.Same b a :=
  fun ε he => (h ε he).mono fun _ hi => (abs_sub_comm ..).le.trans hi

lemma Within.same (h : f.Within a) (e : f.Same a b) : f.Within b := by
  intro ε he
  filter_upwards [h _ (half_pos he), e _ (half_pos he)] with i hi ei
  linarith only [hi, (abs_le.mp ei).1]

lemma Covers.same (h : f.Covers a) (e : f.Same a b) : f.Covers b := by
  intro ε he
  filter_upwards [h _ (half_pos he), e _ (half_pos he)] with i hi ei
  linarith only [hi, (abs_le.mp ei).2]

private lemma small {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (h : f 0 < g 0) :
    ∃ δ : ℝ, 0 < δ ∧ f δ < g δ :=
  ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from self_mem_nhdsWithin).and
    ((hf.continuousAt.eventually_lt hg.continuousAt h).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists

lemma Within.le (h : f.Within a) (e : Cheaper U b a) : f.Within b := by
  intro ε he
  obtain ⟨δ,hd,g⟩ := small (f := fun t => (1+t)*(f.v+t)) (g := fun _ => f.v+ε)
    (by fun_prop) continuous_const (by linarith)
  filter_upwards [e δ hd, h δ hd] with i l r
  apply (l.trans (mul_le_mul_of_nonneg_left r (by positivity))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right g.le (f.pos _).le

lemma Within.cheaper (h : f.Within a) (v : 0 < f.v) (e : f.Covers b) : Cheaper U a b := by
  intro ε he
  obtain ⟨δ,hd,g⟩ := small (f := fun t => f.v+t) (g := fun t => (1+ε)*(f.v-t))
    (by fun_prop) (by fun_prop) (by linarith [mul_pos he v])
  filter_upwards [h δ hd, e δ hd] with i l r
  apply (l.trans <| mul_le_mul_of_nonneg_right g.le (f.pos i).le).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left r (by positivity)

end Fee

namespace Run

variable {T : I → WireSys B.N} [VelocityKit.{0}]
  (r : Run T o l y) (U : UFrame I) (t : Terrain l y) (z : I → Badge → ℕ) (A : Badges)

@[expose] noncomputable def fee : Fee (r.during U) :=
  ⟨(r.cap t z A).unit, (r.cap t z A).unit_pos, t.sched.harvest A⟩

structure Valuable : Prop extends r.Live U t z A where
  paid : Terrain.Paid o r.site t (r.during U) (r.zoom z) A
  positive : 0 < (r.fee U t z A).v

variable {r U t z A}

variable {x d : Bid S T (fun i => A.withZoom (z i))}

/-- Actual lift rank approximates the remote rank. -/
lemma Live.same_price (h : r.Live U t z A) {q} (hq : r.Takes U x q) :
    (r.fee U t z A).Same (fun j => rk (q j)) (fun j => rk (x j.1)) := by
  intro ε he
  obtain ⟨c,hc,b⟩ := Terrain.cap_mass_le o h.valid
  have hc' := zero_lt_one.trans_le hc
  have ha i := div_pos (mul_pos he (A.withZoom (z i)).mass_pos) hc'
  filter_upwards [b,h.works.rank hq ha] with j bj g
  apply g.le.trans
  rw [div_le_iff₀ hc',mul_assoc,mul_comm _ c]
  exact mul_le_mul_of_nonneg_left bj he.le

lemma Live.wins_iff (h : r.Live U t z A) :
    r.Wins U t z A x ↔ r.Earns U t z A x ∧
      (r.fee U t z A).Within (fun j => rk (x j.1)) := by
  have e := h.same_price (h.works.takes x)
  exact ⟨fun p => ⟨p.hits, Fee.Within.same p.fits e⟩, fun p => ⟨p.2.same e.symm,p.1⟩⟩

lemma Valuable.covers (h : r.Valuable U t z A) (e : r.Earns U t z A x) :
    (r.fee U t z A).Covers (fun j => rk (x j.1)) :=
  Fee.Covers.same (fun _ he => e.lower h.paid.lower he)
    (h.toLive.same_price (h.works.takes _))

lemma Valuable.cheaper (h : r.Valuable U t z A)
    (w : r.Wins U t z A x) (e : r.Earns U t z A d) :
    Cheaper U (fun i => rk (x i)) (fun i => rk (d i)) := by
  intro ε he
  have b := ((h.toLive.wins_iff.mp w).2.cheaper h.positive (h.covers e)) ε he
  filter_upwards [U.eventually_bind.mp b] with i hi using hi.exists.choose_spec

lemma Live.of_cheaper (h : r.Live U t z A)
    (w : r.Wins U t z A d) (e : r.Earns U t z A x)
    (g : Cheaper U (fun i => rk (x i)) (fun i => rk (d i))) :
    r.Wins U t z A x :=
  h.wins_iff.mpr ⟨e,(h.wins_iff.mp w).2.le
    (fun ε he => (r.down U).tendsto.eventually (g ε he))⟩


/-- Transfer between two valuable campaigns on the same remote wires. -/
theorem Valuable.transfer {o' : Outpost B} {l' : S.Scope o'.p} {y' : ℕ → S.QuakeShape}
    {r' : Run T o' l' y'} {t' : Terrain l' y'}
    (h : r.Valuable U t z A) (h' : r'.Valuable U t' z A)
    (winner : ∃ d, r'.Wins U t' z A d)
    (k : r.Rallies U (fun i => A.withZoom (z i)) (r'.Offered U))
    (k' : r'.Rallies U (fun i => A.withZoom (z i)) (r.Offered U))
    (w : r.Wins U t z A x) :
    r'.Wins U t' z A x := by
  obtain ⟨d,b⟩ := winner
  exact h'.toLive.of_cheaper b (k'.earns h'.works h.works _ w.hits)
    (h.cheaper w (k.earns h.works h'.works _ b.hits))

end Run
end
end OAI.NumberTheory.Langlands.LatticeModifications.Mission
