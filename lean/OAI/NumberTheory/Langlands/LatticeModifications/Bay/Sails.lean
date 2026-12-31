module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Spar
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Tip

/-!
From anchor chord Tips to arc price interpolation.
-/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Anchor
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {p : Nat.Primes} {S : FieldSetup F} {l : S.Scope p}

private lemma label_cast {q q' : l.Quake} (e : q = q') (x : q.Pair) :
    (Spire.castPair e x).label = x.label := by subst e; rfl

private lemma carry {q q' : l.Quake} (e : q = q') (b : q'.String false) (w) :
    ∃ c : q.String false, ∀ d (x : q.Pair),
      q.Contact w d c (x.string false) ↔ q'.Contact w d b ((Spire.castPair e x).string false) := by
  subst e
  exact ⟨b, fun _ _ => Iff.rfl⟩

variable [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}
  [Serre.Available.{0}]

structure Sails (H : Fleet R p) (l : S.Scope p) : Prop where
  tip {d : Bus H l} {A : Badges} {z : A.slots} {w}
      (v : d.box.valid A) (sub : A ⊆ d.mask)
      (neutral : Neutral l.perm ((d.y z).profile false).word)
      (o : (d.y z).Ordinary)
      (native : S.clock.Native p ((d.y z).order false) w) :
    Tip (d.cap A) v d.v z w

omit [Serre.Available.{0}] in
private lemma stretch {d : Bus H l} {A : Badges} {z : A.slots}
    {s : Spire l} {X : Type} {sat held} {site : ∀ i, d.r.poses A i → X}
    {r t u : ℝ} {f g h : X → ℝ} {i} (P : d.r.poses A i)
    (slot : OnSlot s sat held (site i) z)
    (native : S.clock.Native p (s.q.shape.order false) s.w)
    (rt : r < t) (hu : u ∈ Set.Ioo 0 1)
    (mast : Mast s sat held r t u f g h)
    (hp : max (f (site i P)) (g (site i P)) < h (site i P))
    {b c} (hb : b ≤ f (site i P)) (hc : mid u (f (site i P)) c ≤ h (site i P)) :
    Arms d.v z s.w {p | b ≤ f (site p.1 p.2)} {p | c ≤ g (site p.1 p.2)}
      r (mid u r t) t i P := by
  obtain ⟨a,ha,left,both⟩ := mast _ hp
  have self : near s sat held (site i P) a r (site i P) :=
    ⟨slot.carries _ _ (by simp), rfl, fun _ => ha.down (between rt hu).1.le native⟩
  obtain ⟨a',e⟩ := carry slot.agrees a s.w
  rw [slot.reads P] at ha
  refine ⟨a', ?_, fun Q wob => ?_⟩
  · rw [d.width, one_mul]
    exact (e _ _).mpr ha
  rw [d.width,one_mul,one_mul]
  have move {k} (hk : ((d.r.v i).quake z).Contact s.w k a' ((Q.pair z).string false)) :
      near s sat held (site i P) a k (site i Q) := by
    refine ⟨slot.carries P Q (fun j h => (wob.rest j h).symm), ?_, fun _ => ?_⟩
    · rw [slot.reads P, slot.reads Q, label_cast, label_cast]
      exact wob.label.symm
    · rw [slot.reads Q]
      exact (e _ _).mp hk
  refine ⟨fun hx => hb.trans (left _ (move hx)), fun hx => ?_⟩
  have := hc.trans (both _ _ self (move hx))
  unfold mid at this
  exact (mul_le_mul_iff_right₀ hu.1).mp (le_of_add_le_add_left this)

omit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] in
private lemma anchors {u h h' : ℝ} (hu : 0 < u) (lt : h' < h) (f : ℝ) :
    ∃ b c, b < f ∧ mid u f c < h ∧ mid u b c = h' := by
  let b := f - (h - h')
  let c := (h'-(1-u)*b)/u
  have hc : c*u = h'-(1-u)*b := div_mul_cancel₀ _ hu.ne'
  have h₁ : mid u b c = h' := by unfold mid; linarith
  have h₂ : mid u f c = h - u*(h-h') := by
    unfold mid
    dsimp only [b] at hc
    linarith
  exact ⟨b,c,sub_lt_self _ (sub_pos.mpr lt), h₂ ▸ sub_lt_self _ (mul_pos hu (sub_pos.mpr lt)), h₁⟩

lemma Sails.spar (wind : Sails H l) : Spar H l := by
  constructor
  intro d A s air X site z sat held r t u β γ cap f g h v sub valid slot hr rt hu hf hg hh mast
    pay a left right x hx
  let surf := d.box.surface A v
  let F := d.headline site f
  let G := cut (d.headline site g) β
  let H' := cut (d.headline site h) γ
  have tf y : Tendsto (fun p => f (site p.1 p.2)) y.f (𝓝 (F y)) := hf.tendsto site y
  have tg y : Tendsto (fun p => cut g β (site p.1 p.2)) y.f (𝓝 (G y)) :=
    (hg.tendsto site y).sub tendsto_const_nhds
  have th : Tendsto (fun p => cut h γ (site p.1 p.2)) x.f (𝓝 (H' x)) :=
    (hh.tendsto site x).sub tendsto_const_nhds
  rcases le_or_gt (H' x) (max (F x) (G x)) with le|gt
  · rcases le_max_iff.mp le with le|le
    · exact surf.down' (left x hx) le
    · exact surf.down' (right x hx) le
  refine surf.close' (fun k hk => ?_)
  obtain ⟨b,c,hb,hc,hk'⟩ := anchors hu.1 (show k < H' x from hk) (F x)
  have arms :
      ∀ᶠ p in x.f, Arms d.v z s.w {p | b ≤ f (site p.1 p.2)}
        {p | c ≤ cut g β (site p.1 p.2)} r (mid u r t) t p.1 p.2 := by
    have slope : Tendsto (fun p => mid u (f (site p.1 p.2)) c) x.f (𝓝 (mid u (F x) c)) :=
      (tendsto_const_nhds.mul (tf x)).add tendsto_const_nhds
    filter_upwards [((tf x).max (tg x)).eventually_lt th gt,
      (tf x).eventually (le_mem_nhds hb), slope.eventually_lt th hc]
      with p h₁ h₂ h₃
    exact stretch p.2 (slot p.1) valid.sane.native rt hu mast h₁ h₂ h₃.le
  have ratio : (mid u r t - r)/(t-r) = u := by
    rw [div_eq_iff (sub_ne_zero.mpr rt.ne')]; unfold mid; ring
  rw [← hk', ← ratio]
  have shp : d.y z = s.q.shape := by
    obtain ⟨p,-⟩ := arms.exists
    exact congrArg FieldSetup.Scope.Quake.shape (slot p.1).agrees
  have native : S.clock.Native p ((d.y z).order false) s.w := shp ▸ valid.sane.native
  have tip := wind.tip v sub (shp ▸ air.balanced) (shp ▸ valid.sane.ordinary) native
  refine tip.soft native ?_ ?_ hr (between rt hu).1 (between rt hu).2 hx arms
  · intro y hy
    exact surf.down' (left y hy.1) (ge_of_tendsto (tf y) hy.2)
  · intro y hy
    exact surf.down' (right y hy.1) (ge_of_tendsto (tg y) hy.2)

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
