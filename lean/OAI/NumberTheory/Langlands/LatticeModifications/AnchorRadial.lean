module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Wobble
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Daymap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordAPI.BoxChord
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same

/-!
# Chords through a single varying pose slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}

open FieldSetup.Scope FieldSetup.Scope.Quake Bay Wall

variable {v : Venue l y} {Z : Finset ℕ}

namespace Bay

lemma Wobble.labels {z : Z} {P Q : v.Pose Z} (h : Wobble z P Q) : Q.label = P.label := by
  funext k
  by_cases e : k = z
  · exact e.symm ▸ h.label
  · exact congrArg _ (h.rest k e)

lemma exists_wobbly (P : v.Pose Z) {z : Z} (h : (y z).Ordinary)
    (x : (v.quake z).String false) :
    ∃ Q, Wobble z P Q ∧ (Q.pair z).string false = x := by
  obtain ⟨a,e⟩ := (ordinary_complete (q := v.quake z) h false).surjective ⟨x,P.label z⟩
  let Q : v.Pose Z := ⟨Function.update P.pair z a, P.offset⟩
  have k : Q.pair z = a := Function.update_self ..
  refine ⟨Q,⟨rfl, ?_, fun i hi => Function.update_of_ne hi _ _⟩, ?_⟩
  · rw [Venue.Pose.label,k]; exact congrArg Site.label e
  · rw [k]; exact congrArg Site.string e

lemma Wobble.eq {P Q : v.Pose Z} {z : Z} (w : Wobble z P Q) (h : (y z).Ordinary)
    (e : (Q.pair z).string false = (P.pair z).string false) : Q = P := by
  have eq : Q.pair z = P.pair z :=
    (ordinary_complete (q := v.quake z) h false).injective (Site.ext e w.label)
  exact Venue.Pose.ext (funext fun k => by
    by_cases h : k = z
    · subst k; exact eq
    · exact w.rest k h) w.offset

end Bay

namespace Gale

variable {allow : Set (v.Pose Z)} {cap C : ℝ} {N : ℕ} {u : v.Pose Z → ℝ}

lemma Daymap.radial (box : Scene.BoxChordAPI) (day : Daymap allow cap C N u) (cap0 : 0 ≤ cap)
    {z : Z} (o : (y z).Ordinary) (neutral : Neutral l.perm ((y z).profile false).word)
    {w} (hw : S.clock.Native p ((y z).order false) w)
    {P : v.Pose Z} {b : (v.quake z).String false}
    {r s A B : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (left : ∀ Q, Wobble z P Q →
      (v.quake z).Contact w r b ((Q.pair z).string false) → Q ∈ allow ∧ A ≤ u Q)
    (right : ∀ Q, Wobble z P Q →
      (v.quake z).Contact w s b ((Q.pair z).string false) → B ≤ u Q)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (target : (v.quake z).Contact w ((1-t)*r+t*s) b ((P.pair z).string false)) :
    (1-t)*A+t*B ≤ u P := by
  let q := v.quake z
  let M := q.scene false neutral
  let x : M.Strings := fun _ => b
  let y₀ : M.Strings := fun _ => (P.pair z).string false
  choose g wob read using fun y : M.Strings => exists_wobbly (z := z) P o (y ())
  have same := (wob y₀).eq o (read y₀)
  rw [← same]
  let D (a : ℝ) : (q.shape.one false neutral).Depths :=
    fun _ j => (q.arr false).boxSpeed p w j * a
  have fast := (q.arr false).boxSpeed_fast p.property.pos hw
  have near {a y} (h : y ∈ M.box x (D a)) :
      q.Contact w a b (((g y).pair z).string false) := by
    rw [read]
    exact h ()
  apply box.full (C := M) (x := x) (a := D r) (b := D s) (u := u ∘ g)
    (fun _ => (fast.scale hr).toNative)
    (fun _ => (fast.scale (hr.trans_le hrs)).toNative)
    (fun _ j => mul_le_mul_of_nonneg_left hrs (fast.pos j).le)
    ?_ (fun y h => (left _ (wob y) (near h)).2)
    (fun y h => right _ (wob y) (near h)) ht y₀
  · have eq : (1-t) • D r + t • D s = D ((1-t)*r+t*s) := by
      funext _ j
      simp [D]
      ring
    rw [eq]
    exact fun _ => target
  · intro R _ _ _ _ _ _ curve path ok
    let X := Sheet.of (p := p) R
    let h := g ∘ path.strings
    have hw' (a) : Wobble z P (h a) := wob _
    have tr (k : Z) : Travels (v.quake k) X 0 N (fun a => (h a).pair k) := by
      by_cases e : k = z
      · subst k
        exact .inr ⟨o,neutral,path.path,path.harbor.mono le_rfl (Nat.zero_le _),
          fun a => (read _).symm⟩
      · exact .inl (fun a b => ((hw' a).rest k e).trans ((hw' b).rest k e).symm)
    obtain ⟨f,psh,est⟩ := day X 0 ⟨le_rfl,cap0⟩ h
      (fun a b => (hw' a).labels.trans (hw' b).labels.symm)
      (fun a b => (hw' a).offset.trans (hw' b).offset.symm) tr
      (fun a => (left _ (hw' a) (near (ok a))).1)
    have eq : u ∘ h = f := funext fun x => by simpa [sub_eq_zero] using est x
    rw [← eq] at psh
    exact psh curve

end Gale
end OAI.NumberTheory.Langlands.LatticeModifications
