module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SoundLevel
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.QuakeScene
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Harbor
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Echo.Same

/-!
# Swept potentials on literal poses

Move ordinary slots by individual paths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}

namespace Gale

open AlgebraicGeometry.Langlands

open Wall

/-- Test arc in one slot. Stationary, or ordinary trajectory with a
harbor witness. -/
def Travels (q : l.Quake) (X : Sheet p) (r : ℝ) (n : ℕ) (g : X.Pt → q.Pair) : Prop :=
  (∀ x z, g x = g z) ∨
  q.shape.Ordinary ∧ ∃ h, ∃ path : (q.scene false h).Path X.A, path.Harbor r n ∧
    ∀ x, path.strings x () = (g x).string false

variable {v : Venue l y} {Z : Finset ℕ}

/-- Tests for a function on literal poses, with no voltage correction. -/
def Daymap (allowed : Set (v.Pose Z)) (P C : ℝ) (N : ℕ) (u : v.Pose Z → ℝ) : Prop :=
  ∀ X : Sheet p, ∀ r ∈ Set.Icc 0 P, ∀ g : X.Pt → v.Pose Z,
    (∀ x z, (g x).label = (g z).label) →
    (∀ x z, (g x).offset = (g z).offset) →
    (∀ k : Z, Travels (v.quake k) X r N (fun x => (g x).pair k)) →
    (∀ x, g x ∈ allowed) →
    X.AW (C*r) (u ∘ g)

open _root_.OAI.NumberTheory.Langlands.Witt

-- Same proof as `Sheet.constant` in TourMotor, to avoid large import.
private lemma analytic {n : ℕ} {E : Type} (X : Sheet p) (g : Mer p n E) :
    X.Analytic (fun _ => g) := by
  let f := algebraMap (K p) (Ban (K p) X.A)
  refine ⟨Gauge.map (MF.map p f (fun x => (norm_algebraMap' _ x).le)) g, fun z => ?_⟩
  ext w i j
  change X.eval z (MF.map p f _ ((g w).val i j)) = _
  unfold Sheet.eval
  rw [← MF.map_comp]
  have e : (Ban.eval z).toRingHom.comp f = RingHom.id _ := RingHom.ext fun x => (Ban.eval z).commutes x
  simp only [e, MF.map_id]

private lemma flatAccent
    {D : Type} {q : l.Quake} {s : Bool} {x : D → q.String s}
    {c : Canopy x} (hc : c.Good 0 0)
    {X : Sheet p} {f : X.Pt → D} (stat : ∀ a b, x (f a) = x (f b)) :
    c.Accent X 0 0 0 f 0 := by
  obtain ⟨a⟩ := Affinoid.nonempty_pt (A := X.A) (K p)
  have emp := List.length_eq_zero_iff.mp (Nat.le_zero.mp hc.bound)
  refine ⟨?_, by simp [emp], ?_⟩
  · intro i
    let m := c.face i
    have w := hc.face i
    refine ⟨fun _ => m.mer (f a), analytic _ _, fun b => ?_⟩
    have ha : m.step.Renders m.tag (m.mer (f a)) (m.src (f b)) (m.dst (f b)) := by
      change m.step.Renders _ _ ((x (f b)).prev i) ((x (f b)).post i)
      rw [stat b a]; exact w.renders _
    have k := w.clean
    refine ⟨k _,ha,?_,?_⟩
    · simpa only [zero_add] using (w.renders (f b)).twin ha (k _).pole (k _).pole
    · rw [Stroke.voltage, Step.voltage_zero _ _ (k _).pole, Step.voltage_zero _ _ (k _).pole]
      exact (add_zero _).symm
  · have wk := hc.walk
    rw [emp,Walk] at wk
    rw [← wk]
    obtain ⟨g,hg⟩ := Coset.mk_surjective ((x (f a)).lat (Fin.last _))
    refine ⟨[],le_rfl,by simp,fun _ => g,analytic _ _,?_⟩
    rw [Walk]
    funext b
    simp only [Function.comp_apply,hg,stat b a]

variable [MatchAPI]

private lemma getCanopy (v : Venue l y) (k : ℕ) {D : Type} (g : D → (v.quake k).Pair) (s : Bool) :
    ∃ c : Canopy (fun d => (g d).string s), c.Good 0 0 ∧
      ∀ X : Sheet p, ∀ {r n} (f : X.Pt → D), 0 ≤ r →
        Travels (v.quake k) X r n (g ∘ f) → ∃ ξ, c.Accent X r r n f ξ := by
  by_cases o : (y k).Ordinary
  · obtain ⟨c₀,h₀⟩ := Canopy.exists_plain (fun d => (g d).string false)
    obtain ⟨c,h,-,acc⟩ := Echo.ordinary o g false s h₀
    refine ⟨c,h, fun X r n f hr t => ?_⟩
    rcases t with stat | ⟨-,neu,path,hp,atP⟩
    · exact ⟨_, (flatAccent h (congrArg (fun p => p.string s) <| stat · ·)).mono hr hr (Nat.zero_le _)⟩
    · let w : Viewlet l y Unit := ⟨fun _ => k,fun _ => false,fun _ => neu⟩
      have sees : w.Sees v ((v.quake k).scene false neu) := .refl
      exact ⟨_, acc (h₀.accent_path sees (i := ()) f path hp atP)⟩
  · obtain ⟨c,h⟩ := Canopy.exists_plain (fun d => (g d).string s)
    refine ⟨c,h, fun X r n f hr t => ?_⟩
    have stat := t.resolve_right (fun x => o x.1)
    exact ⟨_, (flatAccent h (congrArg (fun p => p.string s) <| stat · ·)).mono hr hr (Nat.zero_le _)⟩

variable {rain : v.Pose Z → ℝ} {allowed : Set (v.Pose Z)}
  {w : Arrays S Z} {H P ε : ℝ} {N : ℕ}

/-- A sweep on poses at budget P yields a common potential
with daymap estimates on all ordinary slots jointly. -/
lemma Forecast.daymap (fc : Forecast v Z rain allowed w H P ε N)
    (hp : 0 ≤ P) :
    ∃ u : v.Pose Z → ℝ,
      (∀ x ∈ allowed, |u x - rain x| ≤ ε*H) ∧
      Daymap allowed P (ε + level w) N u := by
  choose c h hc using fun (k : Z) (s : Bool) => getCanopy v k (fun d : v.Pose Z => d.pair k) s
  let t : Camp v Z := ⟨_,id,c⟩
  have ok : t.Good P N := fun k s => (h k s).mono hp (Nat.zero_le _)
  refine ⟨fc.u t, fun x hx => ?_, ?_⟩
  · have z := (show t.Good 0 0 from h).cost_le le_rfl w x
    simp only [mul_zero,abs_nonpos_iff] at z
    have h := fc.estimate ok (d := x) hx
    rw [z,add_zero] at h
    exact h
  intro X r hr g lab off move a
  choose ξ hξ using fun k s => hc k s X g hr.1 (move k)
  let α (x) : Arrays S Z := fun k s => ξ k s x
  have acc : t.Accent X P r N g α :=
    ⟨lab,off,fun k s => (hξ k s).mono hr.2 le_rfl le_rfl⟩
  obtain ⟨b,psh,est⟩ := fc.arc ok X hr acc a
  refine ⟨b,psh,fun x => ?_⟩
  rw [Function.comp_apply,add_mul]
  exact (abs_sub_le _ _ _).trans (by
    rw [add_comm]
    refine add_le_add (est x) ?_
    rw [sub_sub_cancel]
    exact acc.cost_le hr.1 w x)

end Gale
end OAI.NumberTheory.Langlands.LatticeModifications
