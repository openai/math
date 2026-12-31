module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Repeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Calibration
import OAI.NumberTheory.Langlands.LatticeModifications.Hue

/-!
# Reflecting a mission through a repeating appointment

For a Pact, choose a single log map. It respects the branch projection, and
mirrors terrains on the face. At any old calibrated word supported there,
reindex the word (or use an a.e.-equal word). Then every year position
flows forward to a new position whose lift is within o(new unit) of the old
lift seen via this map. This final estimate uses calibration: division by
unit can be traded for division by old stipend; the latter is harmless since
one can first work in the clock over each old year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter _root_.Topology Supply Almanac

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F}
  {I J : Type} {W : I → WireSys B.N} {Y : J → WireSys B.N}
  {U : UFrame I} {V : UFrame J}
  [GenericKit.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : ℕ → S.QuakeShape}
  {m : Mission.Run W o l a} {r : Mission.Run Y o l a}
  {f : Face} {b : U.Branch V}

/-- Direct reflection: replay the old mission readings on the new years. -/
lemma Escrow.reflect {k : Tracks W (fun _ : J => o.sys)} {T : J → Terrain l a}
    (e : Escrow f b k m T) (hm : m.Works U) :
    ∃ φ : V.Reindex (m.during U),
      (∀ j, (φ j).1 = b.base j) ∧
      (∀ᶠ j in V.f, Mirror f (m.site (φ j)) (T j)) ∧
      ∀ (p : I → Sigils) (q : J → Sigils), (∀ᶠ j in V.f, p (b.base j) = q j) →
        ∀ x : Remote S W p, ∃ y : Remote S (fun _ => o.sys) q,
          Flows b k x y ∧ ∀ᶠ j in V.f, m.lifted x (φ j) ≍ y j := by
  have : ∀ i, Nonempty (m i).I := fun i => (m i).U.nonempty
  have h : ∀ᶠ i in U.f, ∃ φ : J → (m i).I, Tendsto φ (b.over i).f (m i).U.f ∧
      (∀ᶠ j in (b.over i).f, Mirror f ((m i).terrain (φ j)) (T j)) ∧
      ∀ w x z, (m i).Shadow (w := w) x z → (k i).rel x (fun j => z (φ j)) := by
    filter_upwards [e] with i hi
    obtain ⟨φ, eq, rel⟩ := hi
    exact ⟨φ, φ.tendsto, eq, rel⟩
  obtain ⟨φ, hφ⟩ := U.eventually_exists.mp h
  let u : V.Reindex (m.during U) := {
    toFun j := ⟨b.base j, φ _ j⟩
    tendsto' := by
      intro a ha
      change (∀ᶠ i in U.f, ∀ᶠ v in (m i).U.f, (⟨i,v⟩ : m.Log) ∈ a) at ha
      exact (b.assemble (P := fun i j => (⟨i,φ i j⟩ : m.Log) ∈ a)).mpr
        ((hφ.and ha).mono fun _ hi => hi.1.1.eventually hi.2)
  }
  refine ⟨u, fun _ => rfl, ?_, ?_⟩
  · exact (b.assemble (P := fun i j => Mirror f ((m i).terrain (φ i j)) (T j))).mpr
      (hφ.mono fun _ hi => hi.2.1)
  intro p q same x
  have hy : ∀ᶠ j in V.f, ∃ y : o.Cuts S (q j), m.lifted x (u j) ≍ y := by
    filter_upwards [same] with j hj
    rw [← hj]
    exact ⟨_, .refl _⟩
  obtain ⟨y, ey⟩ := V.eventually_exists.mp hy
  refine ⟨y, ?_, ey⟩
  filter_upwards [hφ, hm.takes x,
    (b.assemble (P := fun i j => m.lifted x ⟨i, φ i j⟩ ≍ y j)).mp ey]
    with i hi t eq
  exact ⟨_, hi.2.2 _ _ _ t, eq⟩

variable {k : Tracks W Y} {p : I → Sigils} {q : J → Sigils}

private lemma replace_take {g c} (h : Calibrated r V q g c)
    {y : Remote S Y q} {z n : r.Actual q} (t : r.Takes V y n)
    (hz : Tendsto (fun j => dist (n j) (z j) / (siteTariff r V q).fee j)
      (r.during V).f (𝓝 0)) :
    Tendsto (fun j => dist (r.lifted y j) (z j) / (siteTariff r V q).fee j)
      (r.during V).f (𝓝 0) := by
  have key {n₁ n₂} (u : r.Takes V y n₁) (v : r.Takes V y n₂) :
      Tendsto (fun j => gap (n₁ j) (n₂ j) / (siteTariff r V q).fee j)
        (r.during V).f (𝓝 (0 * c)) := by
    apply (h.gap_iff u v).mpr
    simp
  have hd := (key (h.works.takes y) t).add (key t (h.works.takes y))
  rw [zero_mul, add_zero] at hd
  have hall := hd.add hz
  rw [add_zero] at hall
  apply squeeze_zero (fun _ => div_nonneg dist_nonneg (Terrain.unit_pos ..).le) _ hall
  intro j
  dsimp only [Pi.add_apply]
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle _ (n j) _) (Terrain.unit_pos ..).le

private abbrev after (b : U.Branch V) (r : Mission.Run Y o l a) :=
  b.trans (.left V (fun j => (r j).U))

private lemma dist_congr {u v} (e : u = v)
    {x z : o.Cuts S u} {x' z' : o.Cuts S v}
    (hx : x ≍ x') (hz : z ≍ z') :
    dist x z = dist x' z' := by
  subst v; rw [eq_of_heq hx, eq_of_heq hz]

private lemma split_at {i : I} {x : B.Cuts S (W i) (p i)}
    {z : r.Actual q}
    (eq : ∀ᶠ j in (b.over i).f, p i = q j)
    (h : ∃ z₀, (nested (b.over i) (k i) r).rel x z₀ ∧
      ∀ᶠ a in (r.during (b.over i)).f, z₀ a ≍ z a) :
    ∃ y : Remote S Y q, ∃ n : r.Actual q,
      (∃ y₀, (k i).rel x y₀ ∧ ∀ᶠ j in (b.over i).f, y₀ j ≍ y j) ∧
      r.Takes (b.over i) y n ∧
      Tendsto (fun a => dist (n a) (z a)) (r.during (b.over i)).f (𝓝 0) := by
  obtain ⟨z₀, ⟨y₀,n₀,hk,tr,td⟩,he⟩ := h
  have h : ∀ᶠ j in (b.over i).f, ∃ y : B.Cuts S (Y j) (q j),
      ∃ u : (r j).I → o.Cuts S (q j),
        y₀ j ≍ y ∧ (r j).Shadow y u ∧ ∀ a, n₀ ⟨j,a⟩ ≍ u a := by
    filter_upwards [eq,tr] with j e t
    rw [← e]
    exact ⟨_,_,.refl _,t,fun _ => .refl _⟩
  obtain ⟨y,hy⟩ := (b.over i).eventually_exists.mp h
  obtain ⟨n,hn⟩ := (b.over i).eventually_exists.mp hy
  refine ⟨y, fun a => n a.1 a.2, ⟨_,hk,hn.mono fun _ a => a.1⟩,
    hn.mono (fun _ a => a.2.1), td.congr' ?_⟩
  filter_upwards [(r.down _).tendsto.eventually eq,
    (r.down _).tendsto.eventually hn, he] with a e ha he
  exact dist_congr (o := o) e (ha.2.2 a.2) he

private lemma split
    (same : ∀ᶠ i in U.f, ∀ᶠ j in (b.over i).f, p i = q j) {x : Remote S W p} {z : r.Actual q}
    (h : Flows (after b r) (fun i => nested (b.over i) (k i) r) x z)
    (g₀ : I → ℝ) :
    ∃ y : Remote S Y q, ∃ n : r.Actual q,
      Flows b k x y ∧ r.Takes V y n ∧
      Tendsto (fun a => dist (n a) (z a) / g₀ (b.base a.1)) (r.during V).f (𝓝 0) := by
  obtain ⟨y,hy⟩ := U.eventually_exists.mp
    ((same.and h).mono fun _ h => split_at h.1 h.2)
  obtain ⟨n,hn⟩ := U.eventually_exists.mp hy
  refine ⟨fun j => y (b.base j) j, fun a => n (b.base a.1) a, ?_, ?_, ?_⟩
  · filter_upwards [hn] with i hi
    obtain ⟨y₀, hk, e⟩ := hi.1
    refine ⟨_, hk, ?_⟩
    filter_upwards [b.back i, e] with j hj ej
    rwa [hj]
  · exact (b.assemble (P := fun i j =>
      (r j).Shadow (y i j) (fun a => n i ⟨j,a⟩))).mpr (hn.mono fun _ h => h.2.1)
  · apply (after b r).limits
    filter_upwards [hn] with i hi
    have t := hi.2.2.div_const (g₀ i)
    rw [zero_div] at t
    apply t.congr'
    filter_upwards [(r.down _).tendsto.eventually (b.back i)] with a ha
    change b.base a.1 = i at ha
    rw [ha]

/-- Remote reflection with normalized final discrepancy estimate. -/
lemma Pact.reflect (e : Pact f b k m r) (hm : m.Works U) (hr : r.Works V) :
    ∃ φ : (r.during V).Reindex (m.during U),
      (∀ j, (φ j).1 = b.base j.1) ∧
      (∀ᶠ j in (r.during V).f, Mirror f (m.site (φ j)) (r.site j)) ∧
      ∀ (p : I → Sigils) (q : J → Sigils), (∀ᶠ j in V.f, p (b.base j) = q j) →
        (∀ᶠ i in U.f, (p i).forget.face ⊆ f) →
        ∀ g c, Calibrated m U p g c →
          Calibrated r V q (g ∘ b.base) c ∧
          ∀ x : Remote S W p, ∃ (y : Remote S Y q) (z : r.Actual q),
            Flows b k x y ∧ (∀ᶠ j in (r.during V).f, m.lifted x (φ j) ≍ z j) ∧
            Tendsto (fun j => dist (r.lifted y j) (z j) / (siteTariff r V q).fee j)
              (r.during V).f (𝓝 0) := by
  have escrow : Escrow f (after b r) (fun i => nested (b.over i) (k i) r) m r.site := e
  obtain ⟨φ, base, mirror, rep⟩ := escrow.reflect hm
  change ∀ j, (φ j).1 = b.base j.1 at base
  refine ⟨φ, base, mirror, ?_⟩
  intro p q same spot g c h
  have a : Calibrated r V q (g ∘ b.base) c := by
    refine ⟨hr, h.pos, b.tendsto.eventually h.charge, (h.rate.comp φ.tendsto).congr' ?_⟩
    filter_upwards [mirror, (after b r).tendsto.eventually spot,
      (r.down V).tendsto.eventually same] with j m' s eq
    change (p (b.base j.1)).forget.face ⊆ f at s
    change p (b.base j.1) = q j.1 at eq
    simp only [Function.comp_apply, base]
    rw [← eq, Terrain.unit_congr (m'.mono s).colors]
  refine ⟨a, fun x => ?_⟩
  obtain ⟨z, flows, hz⟩ := rep p (fun j => q j.1) ((r.down V).tendsto.eventually same) x
  obtain ⟨y, n, t, u, d⟩ := split
    ((b.assemble (P := fun i j => p i = q j)).mp same) flows g
  refine ⟨y, z, t, hz, replace_take a u ?_⟩
  have td := d.mul a.rate
  rw [zero_mul] at td
  apply td.congr'
  filter_upwards [(after b r).tendsto.eventually h.charge] with j pos
  exact div_mul_div_cancel₀ pos.ne'

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
