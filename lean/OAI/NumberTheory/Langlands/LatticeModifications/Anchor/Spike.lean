module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip
public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Beacon.BeaconGale

/-!
# Detecting a chord on a single surface witness
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open Filter _root_.Topology Bay
namespace Anchor
variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]

variable {r : Station I l y} {A : Badges} {U : UFrame I}
  (c : Capsule C (r.poses A)) (hc : c.Valid U) (v : Viewport U)
  (z : A.slots) (w : S.clock.Panel → ℝ)

/-- Above a threshold on the test sites up to tier m. -/
def Perch {i} (m : ℕ) (rain : r.poses A i → ℝ)
    (E : Set (Σ i, r.poses A i)) (a : ℝ) : Prop :=
  ∀ P, r.Quay A m i P → ⟨i,P⟩ ∈ E → a ≤ rain P

/-- Interpolate thresholds for a single forecast. -/
def Spike (r : Station I l y) (v : Viewport U) (z : A.slots)
    (w : S.clock.Panel → ℝ) : Prop :=
  ∀ ⦃u t s : ℝ⦄, 0 < u → u < t → t < s →
  ∀ n, ∃ m, ∀ᶠ i in U.f,
  ∀ ⦃rain : r.poses A i → ℝ⦄ ⦃votes H ε⦄,
    Gale.Forecast (r.v i) A.slots rain (r.AllowsMark A m i) votes H 0 ε m →
    ∀ ⦃E G P a b⦄, r.Quay A n i P → Arms v z w E G u t s i P →
      Perch m rain E a → Perch m rain G b →
      (1-(t-u)/(s-u))*a + (t-u)/(s-u)*b ≤ rain P + 2*ε*H

variable {c hc v z w} {a : (c.sound v).Pic (c.bus v)} {H : ℝ} {V : UFrame (c.Dials v)}

open Capsule

lemma Tested.perch {E b} (test : Tested c hc v a E b)
    (beacon : c.Beacon v hc a H V) (h : b ≤ H) {b'} (lt : b' < b) (m) :
    ∀ᶠ q in V.f, Perch m (c.ray v H q) E (v.width q.1*b') := by
  let D := {p : Σ i, r.poses A i | r.Quay A m p.1 p.2}
  have hit : (c.book hc v).book.surface.Covers a (U.sees (D ∩ E)) (fun _ => b) := by
    rw [U.sees_inter]
    exact fun x hx => test x ⟨Station.mem_home.mpr ⟨m,hx.1⟩,hx.2⟩
  exact (Beacon.high beacon hit h lt).mono fun _ h P p q => h P ⟨p,q⟩

/-- Failure to bear at a home point. -/
lemma low_home (beacon : c.Beacon v hc a H V)
    {x d} (fail : ¬(c.book hc v).book.surface.bears a x d) (h : d ≤ H)
    (hx : x ∈ r.Home U A)
    {T : ∀ i, r.poses A i → Prop} (target : ∀ᶠ p in x.f, T p.1 p.2) :
    ∃ n, ∃ b < d, ∀ᶠ q in V.f, ∃ P,
      r.Quay A n q.1 P ∧ T q.1 P ∧ c.ray v H q P < v.width q.1*b := by
  obtain ⟨n,p⟩ := Station.mem_home.mp hx
  let D := {p : Σ i, r.poses A i | r.Quay A n p.1 p.2 ∧ T p.1 p.2}
  have miss : ¬(c.book hc v).book.surface.Covers a (U.sees D) (fun _ => d) :=
    fun hit => fail (hit x (p.and target))
  obtain ⟨b,lt,ev⟩ := Beacon.fails beacon miss h
  refine ⟨n,b,lt,?_⟩
  filter_upwards [ev] with q hq
  obtain ⟨P,⟨p,t⟩,lo⟩ := hq
  exact ⟨P,p,t,lo⟩

variable [BeaconAPI.{0}] [U.CI]

omit [GenericKit] [Serre.Available] [BeaconAPI] in
private lemma margin {k b d x H : ℝ} (h : x < (1-k)*b+k*d) :
    ∃ ε > 0, x + 2*ε*H < (1-k)*(b-ε)+k*(d-ε) := by
  have f : ContinuousAt (fun ε => x + 2*ε*H) 0 := by fun_prop
  have g : ContinuousAt (fun ε => (1-k)*(b-ε)+k*(d-ε)) 0 := by fun_prop
  have ev := (f.tendsto.eventually_lt g.tendsto (by simpa using h)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have pos : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  exact (pos.and ev).exists

lemma Spike.tip (spike : Spike r v z w)
    {votes} (gales : r.Climate U A c (r.AllowsMark A) votes) :
    Tip c hc v z w := by
  intro a E G b d he hg u t s hu hut hts x hx ar
  let k := (t-u)/(s-u)
  let d₀ := (1-k)*b+k*d
  by_contra fail
  obtain ⟨H,H0,bH,dH,hH⟩ : ∃ H, 0 < H ∧ b ≤ H ∧ d ≤ H ∧ d₀ ≤ H :=
    ⟨max (max b d) (max d₀ 1), by grind⟩
  obtain ⟨V,beacon⟩ := exists_beacon c v hc a H H0
  obtain ⟨n,b₀,lt,ev⟩ := low_home beacon fail hH hx ar
  obtain ⟨ε,pos,rich⟩ := margin (H := H) lt
  obtain ⟨m,high⟩ := spike hu hut hts n
  suffices ∀ᶠ _ in V.f, False by exact this.exists.choose_spec
  filter_upwards [ev, beacon.proj.eventually high,
    he.perch beacon bH (sub_lt_self _ pos) m,
    hg.perch beacon dH (sub_lt_self _ pos) m,
    Beacon.forecast beacon H0 gales m ε pos 0] with q lo h b' d' f
  obtain ⟨P,p,t,low⟩ := lo
  have hi := h (f 0 (by simp)).some p t b' d'
  apply (mul_lt_mul_of_pos_left rich (v.width_pos q.1)).not_ge
  linear_combination hi + low.le

omit [Serre.Available] [BeaconAPI] [U.CI] in
lemma tilt_ray (sq : c.Square) (q : c.Dials v)
    {P Q : r.poses A q.1} {j} (h : P.Tilt Q j) :
    c.ray v H q P = c.ray v H q Q := by
  simp only [ray,scan]
  congr 1
  ext
  simp only [rainCost,sq _ _ _ _ h]

lemma tilt_cover (sq : c.Square) {f g F G} (hf : HomeLimit f F) (hg : HomeLimit g G)
    (beat : ∀ n, ∃ m, ∀ᶠ i in U.f, ∀ P, r.Quay A n i P →
      ∃ Q j, P.Tilt Q j ∧ r.Quay A m i Q ∧ g i P ≤ f i Q)
    (hit : (c.book hc v).book.surface.Covers a (r.Home U A) F) :
    (c.book hc v).book.surface.Covers a (r.Home U A) G := by
  intro x hx
  apply (c.book hc v).book.surface.close'
  intro d hd
  by_contra fail
  obtain ⟨H,h,Hd⟩ : ∃ H > 0, d ≤ H := ⟨max d 1,by grind⟩
  let E : Set (Σ i, r.poses A i) := {p | d ≤ f p.1 p.2}
  have test : Tested c hc v a E d :=
    fun x hx => (hit x hx.1).down (ge_of_tendsto (hf x hx.1) hx.2)
  obtain ⟨V,beacon⟩ := exists_beacon c v hc a H h
  obtain ⟨n,b,lt,ev⟩ := low_home beacon fail Hd hx (T := fun i P => d < g i P)
    ((hg x hx).eventually (lt_mem_nhds hd))
  obtain ⟨m,win⟩ := beat n
  obtain ⟨q,⟨⟨P,p,k,lo⟩,win⟩,hi⟩ := ((ev.and (beacon.proj.eventually win)).and
    (test.perch beacon Hd lt m)).exists
  obtain ⟨Q,j,t,w,cost⟩ := win P p
  exact lo.not_ge ((hi Q w (k.le.trans cost)).trans (tilt_ray sq q t).symm.le)

lemma tubeRules_of_spike (sq : c.Square)
    {votes} (gales : r.Climate U A c (r.AllowsMark A) votes)
    (spike : ∀ (z : A.slots) w,
      Neutral l.perm ((y z).profile false).word →
      (y z).Ordinary →
      S.clock.Native p ((y z).order false) w →
      Spike r v z w) : TubeRules c hc v where
  chord neutral ordinary hw tube limit _ _ _ hu hut hts hs _ hh :=
    ((spike _ _ neutral ordinary hw).tip gales).chord hw tube limit hu hut hts hs hh
  beats hf hg beat := tilt_cover sq hf hg beat

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
