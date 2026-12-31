module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Trial.Lane
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Printer

/-!
# Scanner weather and alarms

Given rainy detection of surface failures, get alarms
with rain and price plates.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign

namespace Trial
variable (a : Trial w) {i : a.I}

/-- Two poses known to be interchangeable for sensing:
remark per block then change labels within blurs at the new strings. -/
def Echo (x z : a.Pose i) :=
  ∀ b, ∃ g,
    let y := (x b).remark g
    (z b).offset = y.offset ∧
    (∀ k, ((z b).pair k).string = (y.pair k).string) ∧
    (∀ k, ((w.key b).scope l).geometry.Blur (y.label k) ((z b).label k))

end Trial

variable {a : Trial w} {s : w.Face}
  {A : Type*} [Preorder A] {P : Surface a.Sky A}

/-- A refined rain experiment with chosen site. -/
structure Squall (a : Trial w) (s : w.Face) where
  J : Type
  V : UFrame J
  i : J → a.I
  tends : Tendsto i V.f a.U.f
  rain (j : J) : a.Pose (i j) → ℝ
  nonneg : ∀ᶠ j in V.f, ∀ y, 0 ≤ rain j y
  chime : ∀ᶠ j in V.f, ∀ y z, a.Echo y z → rain j z = rain j y
  prints (n ε) : 0 < ε → ∀ᶠ j in V.f, a.Prints s n ε (rain j)
  x (j : J) : a.Pose (i j)

namespace Squall
variable (q : Squall a s)

abbrev site (j : q.J) : a.Point := ⟨_, q.x j⟩
abbrev scene (j) := a.scene s (q.i j)

instance ci : q.V.CI := by
  have := a.ci
  obtain ⟨g, h⟩ := UFrame.CI.exists_tendsto a.U
  exact ⟨_, h.comp q.tends⟩

def High (E : Set a.Point) (c : ℝ) :=
  ∀ b < c, ∀ᶠ j in q.V.f, ∀ y, ⟨q.i j, y⟩ ∈ E → b ≤ q.rain j y

def Low (c : ℝ) :=
  ∃ b < c, ∀ᶠ j in q.V.f, q.rain j (q.x j) ≤ b

def Carries (P : Surface a.Sky A) (z : A) (H : ℝ) :=
  ∀ (E : Set a.Point) (d), d ≤ H →
    P.Covers z (a.U.sees E) (fun _ => d) → q.High E d

open Trial

/-- A face sticker is contested on its facing lane, while
a home sticker is satisfied. -/
structure Alarm (h g : w.setting.D → (w.sheet s).Strings → ℝ) : Prop where
  face : ∃ n, ∀ j, q.site j ∈ a.tierAt (a.face s) n
  low : ∃ c, (∀ j, c ≤ a.sticker s h (q.site j)) ∧ q.Low c
  home (n d) : q.High ((a.roll home s).taken n g d) d

/-- Passing all plate requirements in the limit. -/
structure Stock where
  u (j) : (q.scene j).Strings → ℝ
  plate (n ε) : 0 < ε → ∀ᶠ j in q.V.f, a.Plate s (q.rain j) n ε (q.x j) (u j)

variable {q} {h g : w.setting.D → (w.sheet s).Strings → ℝ}

lemma Alarm.allows (v : q.Alarm h g) : ∃ n, ∀ j, a.Open n (q.x j) :=
  v.face.imp fun _ hv j => a.open_tier _ (hv j)

lemma Alarm.stock (v : q.Alarm h g) : Nonempty q.Stock := by
  obtain ⟨m, hm⟩ := v.allows
  let Q n ε j u := a.Plate s (q.rain j) n ε (q.x j) u
  have single n ε (he : 0 < ε) : ∀ᶠ j in q.V.f, ∃ u, Q n ε j u := by
    filter_upwards [q.prints (max n m) ε he] with j p
    obtain ⟨u, hu⟩ := p _ ((hm j).mono (le_max_right ..))
    exact ⟨u, hu.weaken (le_max_left ..) le_rfl⟩
  obtain ⟨u, hu⟩ := refine_plate Q (fun h => Plate.weaken h) single
  exact ⟨⟨u, hu⟩⟩

end Squall

/-- Detection by squalls. -/
def Weather (P : Surface a.Sky A) :=
  ∀ (z : A) (s : w.Face) (H : ℝ), 0 < H →
    ∀ (E : Set a.Point) (c : ℝ), c ≤ H →
      ¬ P.Covers z (a.U.sees E) (fun _ => c) →
      ∃ q : Squall a s, q.Carries P z H ∧ (∀ j, q.site j ∈ E) ∧ q.Low c

open Trial

variable {h g : w.setting.D → (w.sheet s).Strings → ℝ} {z : A}

lemma Weather.strikes (t : Weather P) (cg : Capped g) (K : ℝ)
    (yes : (a.roll home s).Strikes P z g)
    (solve : ∀ q : Squall a s, q.Carries P z K → q.Alarm h g → False) :
    (a.roll (a.face s) s).Strikes P z h := by
  intro n c
  by_contra miss
  obtain ⟨M, hm⟩ := cg
  obtain ⟨H, ⟨hp, hc⟩, hk, bound⟩ := (((eventually_gt_atTop (0:ℝ)).and (eventually_ge_atTop c)).and
    ((eventually_ge_atTop K).and (eventually_ge_atTop M))).exists
  obtain ⟨q, carry, site, low⟩ := t z s H hp _ _ hc miss
  simp only [a.taken] at site
  apply solve q (fun E d le => carry E d (le.trans hk))
  refine ⟨⟨n, fun j => (site j).1⟩, ⟨c, fun j => (site j).2, low⟩, fun m d => ?_⟩
  by_cases dM : d ≤ M
  · exact carry _ d (dM.trans bound) (yes m d)
  · exact fun _ _ => .of_forall (fun _ _ hy => (dM (((a.taken _ _).mp hy).2.trans (hm ..))).elim)

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
