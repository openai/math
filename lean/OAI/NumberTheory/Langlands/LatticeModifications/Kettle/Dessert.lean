module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Icicle
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Meal.Stove
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Urn

/-!
Ward transport and ice-crowns as sole remaining inputs.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle

open Topology.Langlands
open AG Space Wall

private lemma plainIso {R : Roster} (S : Shape R) (n : ℕ) :
    CategoryTheory.IsIso (Layer.plain S n).spBase := inferInstance

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link
attribute [local instance_reducible] Roster.duo

variable {L : Patch l}

variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]
variable [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Orientation l.ground.k] [ChartChow l.ground.k] [Good (pt l.ground.k)]
attribute [local instance_reducible] Spark.diadem
open Filter

variable {h : L.Fit}

def Cold (f : Fleet R p) (h : L.Fit) : Prop :=
  ∀ s : Spark l, ∀ᶠ m in atTop, ∃ k : Crown (s.diadem h m),
    Icicle f k ∧ ∀ X : (s.diadem h m).A.Rig, ∀ [NeZero X.O.level],
      Vault X (l.trace _) (k.crop X)

variable [ChartDimAPI l.ground.k]
  [h.shape.BedAPI] [h.shape.duo.BedAPI]
  [h.shape.OrbitLaw] [h.shape.duo.OrbitLaw]
  [Canteen.RecipeLaw h.shape] [PumpAPI h.shape.duo] [l.ground.Valid]

private lemma season {f : Fleet R p} (cold : Cold f h)
    {fan : Fan h.shape} {w : fan.Wrap} {d : fan.Dial}
    {a depth D : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) {s : Spark l} (hv : s.v ≤ depth)
    (hp : 0 < D) (hD : D < 1 - (1-a)) (hb : Patch.Boiler.{0} h (1-a) D D)
    {O : Layer h.shape} [NeZero O.level] {hh : (1 : ℕ∞) ≤ O.level} {I : Type} [Fintype I]
    {b : I → Wall.Badge h.shape (l.roster Unit).home} (st : Meal.Stove w d b O hh) :
    ∃ r > 0, ∀ {K : Type} [Fintype K] (M : Meal w hh b K),
      M.Prepared s r → M.Heats f s d a depth D := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 ((clearLevel (S := h.shape)).and
    (clearLevel (S := h.shape.duo)))
  obtain ⟨m,hO,hn',k,hk,hvault⟩ := ((eventually_ge_atTop O.level).and
    ((eventually_ge_atTop n).and (cold s))).exists
  obtain ⟨r,hr,hg⟩ := gas (S := h.shape.duo) (fun i => (b i).twin) hp
  refine ⟨r,hr,fun M hM => hk M d hM ha hv hp hD hb ?_⟩
  filter_upwards [st.frequent hM k.epoch.armed (hg _) hO
    (fun _ hi => hn _ (hn'.trans hi))] with X hX
  have : NeZero X.O.level := ⟨Nat.ne_zero_of_lt (k.epoch.armed.high.trans X.high)⟩
  exact hX (hvault X)

variable [BakeAPI h.shape] [h.shape.RateAPI]

theorem dessert {f : Fleet R p}
    (cold : Cold f h)
    (avg : (l.setting Unit).Average (l.trace Unit))
    (plain : ∀ i, (Layer.plain h.shape i).Valid)
    (fan : Fan h.shape) :
    ∃ (w : fan.Wrap) (d : fan.Dial) (n : ℕ), Ready f w d n := by
  have pos (i : h.shape.Panel) : 0 < h.shape.panelDim i := by
    change 0 < (h.shape.profile _).panelDim i.2
    rw [h.rise.panelDim]
    exact h.positive _
  obtain ⟨w,d,hb⟩ := BakeAPI.exists_bakery pos (h.rise.rankOne _) fan
  obtain ⟨n,hn⟩ := hb.eventually_baked.exists
  have co (b : Wall.Badge h.shape (l.roster Unit).home) : IsCO (tamper b) :=
    isCO b (Shape.OrbitLaw.stabilizer b)
  refine ⟨w,d,n,plain,?_,co,?_⟩
  · intro i hi O hh
    have hk := hn (plain i) hi hh
    exact ⟨hk.sail,hk.yacht⟩
  intro a ha depth hd
  obtain ⟨s,hv⟩ := Spark.exists_small l hd
  obtain ⟨D,hp,hD,bo⟩ := h.boiler.{0} (sub_nonneg.mpr ha.2.le) (by linarith [ha.1])
  refine ⟨s,hv,D,hp,?_⟩
  intro i hi O hh I _ b ho
  have : NeZero O.level := by
    have hn : 1 ≤ O.level := by exact_mod_cast hh
    exact ⟨Nat.ne_zero_of_lt hn⟩
  have : CategoryTheory.IsIso O.spBase := plainIso _ _
  obtain ⟨r,hr⟩ := pantry (S := h.shape) (plain i) avg
  exact season cold ha hv hp hD bo
    ⟨hb, hn (plain i) hi hh, fun i => co (b i), ho, _, r, _, hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
