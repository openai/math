module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Watch

/-!
# Anchored domains and registries

Double lanes, facing lanes in a chosen orientation, and actual trial lanes.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign _root_.Topology

namespace Trial

variable (a : Trial w)

abbrev Sky := a.U.Sky a.Pose
abbrev Point := Σ i, a.Pose i

abbrev home : w.B → Bank := fun _ => .double

def face (s : w.Face) (b : w.B) : Bank :=
  .facing ((a.watch s b).side (w.views s b))

variable (k : w.B → Bank)

def lane : Set a.Sky :=
  ⋃ n, a.U.sees (a.tierAt k n)

lemma lane_open : IsOpen (a.lane k) :=
  isOpen_iUnion fun _ => (a.U.isClopen_sees _).isOpen

lemma open_tier {n} {x} (h : x ∈ a.tierAt k n) : a.Open n x.2 :=
  fun b => (h b).1

lemma tier_home (n) : a.tierAt home n ⊆ a.tierAt k n := by
  rintro x h b
  refine ⟨(h b).1, fun j => ?_⟩
  cases k b with
  | facing => exact (h b).2 j _
  | joint => exact ⟨false, (h b).2 j _⟩
  | double => exact (h b).2 j

lemma lane_home : a.lane home ⊆ a.lane k :=
  Set.iUnion_mono fun n => a.U.sees_mono (a.tier_home k n)

lemma tier_face {n} {x} (h : x ∈ a.tierAt k n) :
    ∃ s, x ∈ a.tierAt (a.face s) n := by
  have caseB (k : Bank) {j : ℕ} {P} (h : k.sideCount j P) : ∃ s, P s := by
    cases k
    · exact ⟨_, h⟩
    · exact h
    · exact ⟨false, h false⟩
  choose s hs using fun b j => caseB (k b) ((h b).2 j)
  refine ⟨s, fun b => ⟨(h b).1, fun j => ?_⟩⟩
  have e := (a.watch s b).side_slot (w.views s b) j
  change Tags.String.Anchored
    (((x.2 b).pair j).string ((a.watch s b).side _ _)) _ _
  exact e.symm ▸ hs b j

lemma lane_face {x} (h : x ∈ a.lane k) :
    ∃ s, x ∈ a.lane (a.face s) := by
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
  have f : ∀ᶠ y in x.f, y ∈ a.tierAt k n := hn
  obtain ⟨s, hs⟩ := frequently_exists.mp (f.mono (fun _ => a.tier_face k)).frequently
  exact ⟨s, Set.mem_iUnion.mpr ⟨n, Ultrafilter.frequently_iff_eventually.mp hs⟩⟩

variable (s : w.Face)

def roll : Registry a.Pose (w.sheet s).Strings w.setting.D where
  repr n i x d y := ⟨i, x⟩ ∈ a.tierAt k n ∧ a.label x = d ∧ w.back s (a.sites x) = y

def sticker (h : w.setting.D → (w.sheet s).Strings → ℝ) (x : a.Point) :=
  h (a.label x.2) (w.back s (a.sites x.2))

lemma taken {n h c} {x} :
    x ∈ (a.roll k s).taken n h c ↔ x ∈ a.tierAt k n ∧ c ≤ a.sticker s h x := by
  constructor
  · rintro ⟨_, _, ⟨hx, rfl, rfl⟩, le⟩
    exact ⟨hx, le⟩
  · rintro ⟨hx, le⟩
    exact ⟨_, _, ⟨hx, rfl, rfl⟩, le⟩

lemma country :
    (a.roll k s).country a.U = a.lane k := by
  refine Set.iUnion_congr fun n => congrArg _ (Set.ext fun x => ⟨?_, ?_⟩)
  · exact fun ⟨_, _, hx, _⟩ => hx
  · exact fun hx => ⟨_, _, hx, rfl, rfl⟩

variable {A : Type*} [Preorder A]
  {P : Surface a.Sky A} {b : A} {h : w.setting.D → (w.sheet s).Strings → ℝ}

lemma strikes {fee : a.Sky → ℝ}
    (lim : ∀ x : a.Sky, Tendsto (a.sticker s h) x.f (𝓝 (fee x))) :
    (a.roll k s).Strikes P b h ↔ P.Covers b (a.lane k) fee := by
  constructor
  · intro g x hx
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
    apply P.close'
    intro c hc
    apply g n c x
    have f : ∀ᶠ y in x.f, y ∈ a.tierAt k n := hn
    exact (f.and ((lim x).eventually (le_mem_nhds hc))).mono fun _ => (a.taken k s).mpr
  · intro g n c x hx
    have f : ∀ᶠ y in x.f, y ∈ (a.roll k s).taken n h c := hx
    rw [← a.country k s] at g
    apply (g x ((a.roll k s).sees_taken hx)).down
    exact ge_of_tendsto (lim x) (f.mono fun _ hy => ((a.taken k s).mp hy).2)

lemma strikes_home (g : (a.roll k s).Strikes P b h) :
    (a.roll home s).Strikes P b h := by
  intro n c
  refine (g n c).subdomain (a.U.sees_mono fun x hx => ?_)
  rw [a.taken] at hx ⊢
  exact ⟨a.tier_home k n hx.1, hx.2⟩


/-! Anchor behavior of lanes, as in Campaign.
Face lane anchors let us arrive near limit strings.
Conversely if arriving close enough to some limit strings,
we get even a home anchor. -/

lemma arrive {J : Type} {V : UFrame J} {i : J → a.I}
    (tends : Tendsto i V.f a.U.f)
    {n} (x : ∀ j, a.Pose (i j))
    (hx : ∀ j, ⟨i j, x j⟩ ∈ a.tierAt (a.face s) n) :
    ∃ y : (w.sheet s).Strings, ∀ᶠ j in V.f,
      CrossNear (.const ((n:ℝ)+1)⁻¹) y (a.strings s (x j)) := by
  let d := ((n:ℝ)+1)⁻¹
  obtain ⟨r, hr⟩ := Watcher.kept_net (w.sheet s) d n
  by_contra! h
  obtain ⟨j, hc, fail⟩ := ((tends.eventually (a.close s d)).and
    ((eventually_all_finset r).mpr fun y _ => h y)).exists
  have anchored : Watcher.Kept d n (a.strings s (x j)) :=
    fun k => ((a.watch s k.1).kept_strings (w.views s k.1) (i j) (x j k.1) d n).mpr
      (hx j k.1).2 k.2
  have c := hc (a.strings s (x j))
  obtain ⟨y, hy, yn⟩ := hr _ ((Watcher.kept_cross c).mpr anchored)
  exact fail y hy (yn.symm.trans c)

lemma depart :
    ∀ᶠ d : ℝ in atTop, ∀ y : (w.sheet s).Strings,
      ∀ᶠ n in atTop, ∀ᶠ i in a.U.f, ∀ (x : a.Pose i),
        CrossNear (.const d) y (a.strings s x) →
        a.Open n x → ⟨i, x⟩ ∈ a.tierAt home n := by
  choose D _ h using fun b => (a.watch s b).depart (w.views s b)
    (a.valid_r b).v (a.valid_r b).legal (w.sees s b) 1 one_pos
  filter_upwards [eventually_all.mpr fun b => eventually_ge_atTop (D b)] with d hd y
  filter_upwards [eventually_all.mpr fun b => h b (w.restrict s b y)] with n hn
  filter_upwards [eventually_all.mpr hn] with i hi x hx ok b
  have q := w.restrict_cross s (hx.symm.mono (Shape.Depths.const_mono (hd b))) b
  exact ⟨ok b, (hi b (x b) q).1.mono (inv_le_one_of_one_le₀ (by simp)) le_rfl⟩

lemma bounded_cross (y : (w.sheet s).Strings) {d} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, ∀ i z, CrossNear (.const d) y z → (a.scene s i).Bounded z n := by
  obtain ⟨m, hm⟩ := (w.sheet s).exists_bounded y
  filter_upwards [eventually_ge_atTop m.toNat] with n hn i z hz
  exact ((hz.bounded_same hd).mp hm).weaken (by omega)

end Trial
end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
