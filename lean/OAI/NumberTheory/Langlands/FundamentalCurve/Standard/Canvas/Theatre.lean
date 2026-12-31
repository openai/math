module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Rehearsal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.ChartTake
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Hall.Music.Note

/-!
# Rehearsing on bare charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open CategoryTheory Sites Forms Global Via Songbook Shape Filter Topology

variable {k : Type} [Field k] [Points k]
variable {ι ν : Type} [Fintype ι] [DecidableEq ι] [Fintype ν] [DecidableEq ν]

variable {C : Canvas k}

/-- Hall with coherent decoration. -/
structure Theatre (U : C.Scorebook) where
  X (i : Shape) : Room (front U i)
  row {i} : C.Rows i → (X i).Move
  jump {i j} (f : C.Arrow i j) : C.Plan f → (X j).Transfer (X i)

abbrev Theatre.hall {U : C.Scorebook} (T : Theatre U) : C.Hall :=
  ⟨front U,T.X,@T.row,@T.jump⟩


namespace Theatre

open Hall.Music

variable {U : C.Scorebook} {T : Theatre U} {b : C.Baton}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : T.hall.Music H} {i j : Shape}

variable (s : M.Performance b)


variable [Recovery]

def hum (s : M.Performance b) (hi : Bare i) : H →ₗ[ℂ] (front U i).O where
  toFun x := (s.note_exists hi x).choose
  map_add' x y := (s.note_exists hi _).choose_spec.unique
    ((s.note_exists hi x).choose_spec.add (s.note_exists hi y).choose_spec)
  map_smul' c x := (s.note_exists hi _).choose_spec.unique
    ((s.note_exists hi x).choose_spec.smul c)

variable (hi : Bare i) (hj : Bare j)

theorem note (x) : M.Note hi x (hum s hi x) := (s.note_exists hi x).choose_spec

abbrev sing : Col ι H →ₗ[ℂ] Col ι (front U i).O :=
  cols (hum s hi)

omit [DecidableEq ι] [Fintype ι] in
theorem sing_injective : Function.Injective (sing (ι := ι) s hi) := by
  intro x y h
  apply PiLp.ext; intro l
  apply s.note_injective (note s hi (x l))
  rw [show hum s hi (x l) = hum s hi (y l) from
    congrArg (fun z : Col ι _ => z l) h]
  exact note ..

omit [DecidableEq ι] [Recovery] in
private theorem warp_same {R S : CommAlgCat k} {d : Deco R} {e : Deco S}
    {f g : R ⟶ S} (h : d.Hom e f) (h' : d.Hom e g)
    (eq : f = g) (m : LeafMat S ι ι) : warp h m = warp h' m := by subst g; rfl

omit [Recovery] in
theorem sweep_eq (T : Theatre U) (ac : T.hall.Active)
    (a : C.Phases) (ρ : C.Co ⟨j⟩ ι) (f : C.Arrow i j) (p) :
    sweep U a ρ f p =
      warp (T.jump f p).good (panel a ρ f p) :=
  warp_same _ _ (ac.base f p).symm _

include hj in
omit [Recovery] in
theorem swipe (T : Theatre U) (ac : T.hall.Active)
    (a : C.Phases) (ρ : C.Co ⟨j⟩ ι) (f : C.Arrow i j) (p y) :
    sweep U a ρ f p y =
      mix (ρ (C.pi j (toK C.K j f.tag))⁻¹).val (cols (T.jump f p).good.omap y) := by
  rw [T.sweep_eq ac]
  refine warp.const _ (fun x => ?_) _
  have k : a.val f p x = C.pi j (toK C.K j f.tag) :=
    a.at_tag (by cases j <;> trivial) f p x
  exact congrArg (fun z => (ρ z⁻¹).val) k
local notation "takeM" => seeds U b.phases
local notation "pullM" => sweep U b.phases

theorem sing_sweep (ρ : C.Co ⟨j⟩ ι) (f : C.Arrow i j) p x :
    pullM ρ f p (sing s hj x) =
      sing s hi (mix (ρ (C.pi j (toK C.K j f.tag))⁻¹).val (lines (M.pull (C.label f)) x)) := by
  rw [T.swipe hj s.active, sing, sing, cols_mix]
  congr 1
  exact PiLp.ext fun l =>
    (s.note_jump hi f p (note s hj (x l))).unique (note ..)

include hi s in
omit [CompleteSpace H] [Recovery] in
theorem sweep_row (ρ : C.Co ⟨i⟩ ι) r y :
    pullM ρ _ (C.now r) y = cols (T.row r).good.omap y := by
  rw [T.swipe hi s.active]
  change mix (ρ (C.pi i (toK C.K i 1))⁻¹).val _ = _
  rw [map_one,map_one,inv_one,map_one,Units.val_one,mix_one]
  have e : T.jump _ (C.now r) = (T.row r).toTransfer := s.active.now r
  rw [e]
variable (ρ : C.Co ⟨i⟩ ι)

theorem sing_loop (g) (p : C.Plan (C.loop i g)) x :
    pullM ρ _ p (sing s hi x) = sing s hi x ↔
      lines (M.pull (1,toK C.K i g)) x = mix (ρ (C.pi i (toK C.K i g))).val x := by
  let y := lines (M.pull (1,toK C.K i g)) x
  let z := ρ (C.pi i (toK C.K i g))
  rw [sing_sweep s hi hi, (sing_injective s hi).eq_iff, map_inv]
  change mix z⁻¹.val y = x ↔ y = mix z.val x
  constructor <;> intro e
  · rw [← e, ← mix_mul,Units.mul_inv,mix_one]
  · rw [e, ← mix_mul,Units.inv_mul,mix_one]

theorem sing_lift (x : Tones M.pull ρ) :
    ∃ y, takeM ρ y = sing s hi x.val :=
  seeds_lift _ _ _ _ (fun r => (sing_loop s hi ρ 1 (C.now r) x.val).mpr (x.property _))
    (fun _ => Or.inr ⟨(C.trans _).plan, (sing_loop _ _ _ _ _ _).mpr (x.property _)⟩)
theorem lift_sing y : ∃ x : Tones M.pull ρ, sing s hi x.val = takeM ρ y := by
  have row r : cols (T.row r).good.omap (takeM ρ y) = takeM ρ y := by
    rw [← sweep_row s hi ρ]
    exact sweep_now ..
  choose u hu using fun l => (s.note_lift hi (γ := takeM ρ y l) (fun r =>
    congrArg (fun z : Col ι _ => z l) (row r))).exists
  let x : Col ι H := WithLp.toLp 2 u
  have e : sing s hi x = takeM ρ y := PiLp.ext fun l => (note ..).unique (hu l)
  refine ⟨⟨x,fun k => ?_⟩,e⟩
  have onto : Function.Surjective (toK C.K i) := by
    cases i <;> first | exact fun x => ⟨x,rfl⟩ | cases hi
  obtain ⟨g,rfl⟩ := onto k
  apply (sing_loop s hi ρ g (C.trans _).plan x).mp
  erw [e,sweep_loop]
def align {X Y Z : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module ℂ X] [Module ℂ Y] [Module ℂ Z] (f : X →ₗ[ℂ] Z) (g : Y →ₗ[ℂ] Z)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (forth : ∀ x, ∃ y, g y = f x) (back : ∀ y, ∃ x, f x = g y) : X ≃ₗ[ℂ] Y where
  toFun x := (forth x).choose
  invFun y := (back y).choose
  left_inv x := hf ((back _).choose_spec.trans (forth x).choose_spec)
  right_inv y := hg ((forth _).choose_spec.trans (back y).choose_spec)
  map_add' x y := hg ((forth _).choose_spec.trans (by rw [map_add,map_add,
    (forth x).choose_spec,(forth y).choose_spec]))
  map_smul' t x := hg ((forth _).choose_spec.trans (by rw [map_smul,map_smul,(forth x).choose_spec]; rfl))

def entry (s : M.Performance b) (hi : Bare i) (ρ : C.Co ⟨i⟩ ι) :
    Sections U b.phases.card ρ ≃ₗ[ℂ] Tones M.pull ρ :=
  align (takeM ρ) ((sing s hi).comp (Tones M.pull ρ).subtype)
    (seeds_injective ..) (fun _ _ e => Subtype.ext (sing_injective s hi e))
    (lift_sing s hi ρ) (sing_lift s hi ρ)

theorem sings y : sing s hi (entry s hi ρ y).val = takeM ρ y :=
  (lift_sing s hi ρ y).choose_spec

theorem solfege y l :
    M.Note hi ((entry s hi ρ y).val l) (takeM ρ y l) := by
  rw [← sings s hi ρ]
  exact note ..

theorem entry_small [HaveOmega k] x :
    Lines.Small x ↔ Tendsto (fun n => (entry s hi ρ (x n)).val) atTop (𝓝 0) := by
  rw [seeds_small]
  constructor
  · exact fun h => ((PiLp.continuous_toLp _ _).tendsto 0).comp
      (tendsto_pi_nhds.mpr fun l =>
        (s.note_small (fun n => solfege s hi ρ (x n) l)).mpr (h l))
  · exact fun t l => (s.note_small (fun n => solfege s hi ρ (x n) l)).mp
      (((PiLp.continuous_apply _ _ l).tendsto 0).comp t)

theorem entry_via (σ : C.Co ⟨i⟩ ν) {m} (h : ρ.Intertwines σ m) x :
    (entry s hi σ (via h x)).val = mix m (entry s hi ρ x).val := by
  apply sing_injective s hi
  rw [sings,sing,cols_mix]
  rw [← sing,sings]
  exact look_via ..
theorem entry_pull (σ : C.Co ⟨j⟩ ι) (f : (⟨i⟩ : Timed) ⟶ (⟨j⟩ : Timed))
    (h : Echoes f σ ρ) x :
    (entry s hi ρ (reverb U b.phases.card h x)).val =
      lines (M.pull (f.tag,1)) (entry s hj σ x).val := by
  apply sing_injective s hi
  rw [sings]
  let g : C.Arrow i j := ⟨f,1⟩
  refine (sweep_seeds _ _ _ g (C.trans _).plan h x).trans ?_
  erw [← sings s hj σ, sing_sweep s hi hj, Canvas.label]
  have : g.tag = 1 := rfl
  rw [this,map_one,map_one,inv_one,map_one,Units.val_one,mix_one]

abbrev rehearsal [HaveOmega k] (s : M.Performance b) :
    Rehearsal U b.phases.card M.pull where
  forms h _ _ _ ρ := entry s h ρ
  small h _ _ _ ρ x := entry_small s h ρ x
  via_rule h _ _ _ _ _ _ ρ σ _ a x := entry_via s h ρ σ a x
  pull_rule h k _ _ _ ρ σ f a x := entry_pull s h k σ ρ f a x

end Theatre
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
