module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Moon
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Shunting
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SoundLevel
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Plain
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tail
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.PathAct

/-!
# Through a spun fan

Take the same aligned rig and fixed timbre on every slot and both sides,
and spins to it of bounded length. Accent tests back-transfer simultaneous
loop estimates to the venue Forecast camp, via shunting. Extraction error
can be made arbitrarily small by using a sufficiently small pole budget;
the cost constant is independent of that choice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape}
namespace Anchor

open AlgebraicGeometry.Langlands
open Gale Wall FieldSetup Scope

variable {a : l.Rig} {z : S.Timbre p}
  {v : Venue l y} {Z : Finset ℕ}

abbrev Fan (v : Venue l y) (Z : Finset ℕ) (a : l.Rig) (z : S.Timbre p) :=
  ∀ (k : Z) (s : Bool), (v.quake k).String s ≃ a.String z

def Halo (f : Fan v Z a z) (allow : Set (v.Pose Z))
    (R C : ℝ) (N : ℕ) (u : v.Pose Z → ℝ) : Prop :=
  ∀ (X : Sheet p), ∀ b ∈ Set.Icc 0 R, ∀ x : X.Pt → v.Pose Z,
    (∀ s t, (x s).label = (x t).label) →
    (∀ s t, (x s).offset = (x t).offset) →
    (∀ t, x t ∈ allow) →
    (∀ k s, Rig.Loop X N b (fun t => f k s (((x t).pair k).string s))) →
    X.AW (C*b) (u ∘ x)

variable {X : Sheet p} {N : ℕ} {b : ℝ}

lemma loop_shift {x : X.Pt → a.String z} (h : Rig.Loop X N b x) (j : l.J) :
    Rig.Loop X N b (fun t => (a.cue z).shift j (x t)) := by
  rcases h with ⟨y,hy⟩ | ⟨path,h,e⟩
  · exact .inl ⟨_,fun t => congrArg _ (hy t)⟩
  · refine .inr ⟨path.move (fun _ => j), path.harbor_move _ h, fun t => ?_⟩
    exact congrArg ((a.cue z).shift j) (e t)

private lemma loop_path {x : X.Pt → a.String z}
    (h : Rig.Loop X N b x) (hb : 0 ≤ b) :
    ∃ path : (a.scene z).Path X.A, path.Harbor b N ∧ ∀ t, path.strings t () = x t := by
  rcases h with ⟨y,hy⟩ | h
  · obtain ⟨f,hf⟩ := Tags.Framed.string_surjective y
    let u : (a.scene z).Framed := fun _ => f
    let path : (a.scene z).FlatArc X.A := .const u
    refine ⟨path.path, path.harbor.mono hb (Nat.zero_le _), fun t => ?_⟩
    rw [Scene.FlatArc.strings_path, Scene.FlatArc.strings_const, hy]
    exact hf
  · exact h

variable {D : Type} [MatchAPI]

private lemma basic {x : D → a.String z}
    {g : X.Pt → D} (hb : 0 ≤ b) (h : Rig.Loop X N b (x ∘ g))
    {c : Canopy x} (hc : c.Good 0 0) :
    ∃ ξ, c.Accent X b b N g ξ := by
  obtain ⟨path,hp,e⟩ := loop_path h hb
  let w : Viewlet l (fun _ => a.shape) Unit :=
    ⟨fun _ => 0, fun _ => a.side, fun _ => a.neutral⟩
  let v : Venue l (fun _ => a.shape) := ⟨fun _ => z⟩
  have sees : w.Sees v (a.scene z) := .refl
  exact ⟨_, Canopy.Good.accent_path sees (i := ()) (x := x) hc g path hp e⟩

/-- Uniform shunts from rig loops back to venue slots. -/
def Packs (l : S.Scope p) (n B : ℕ) : Prop :=
  ∀ {a : l.Rig} {z} {q : l.Quake} {s} {f : q.String s ≃ a.String z},
    Quake.Spin n f → ∀ {D : Type} (x : D → q.String s), Shunt (f ∘ x) x B 0

omit [MatchAPI] in
lemma packs [ShuntingAPI] (l : S.Scope p) (n : ℕ) :
    ∃ B > 0, Packs l n B := by
  obtain ⟨B,pos,g⟩ := ShuntingAPI.braid l n
  refine ⟨B,pos,?_⟩
  intro a z q s f sp D x
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using
    g le_rfl (sp.symm.braid 0) (f ∘ x)

variable {B n : ℕ} {R : ℝ}

private lemma canopy (packs : Packs l n B)
    {q : l.Quake} {s} {f : q.String s ≃ a.String z}
    (h : Quake.Spin n f) (x : D → q.String s) (hr : 0 ≤ R) :
    ∃ c : Canopy x, c.Good (B*R) B ∧
      ∀ (X : Sheet p) (b : ℝ), b ∈ Set.Icc 0 R →
      ∀ N g, Rig.Loop X N b (fun t => f (x (g t))) →
      ∃ ξ, c.Accent X (B*R) (B*b) N g ξ := by
  obtain ⟨src,hs⟩ := Canopy.exists_plain (f ∘ x)
  obtain ⟨c,hc,acc⟩ := packs h x hr (hs.mono hr le_rfl)
  rw [max_eq_left hr] at hc acc
  rw [zero_add] at hc
  refine ⟨c,hc,?_⟩
  intro X b hb N g loop
  obtain ⟨ξ,hξ⟩ := basic hb.1 (x := f ∘ x) loop hs
  exact acc X hb (hξ.mono hb.2 le_rfl le_rfl)

variable {f : Fan v Z a z} {H ε : ℝ}
  {allow : Set (v.Pose Z)} {rain : v.Pose Z → ℝ} {w : Arrays S Z}

lemma halo (fc : Forecast v Z rain allow w H (B*R) ε N)
    (packs : Packs l n B)
    (spin : ∀ k s, Quake.Spin n (f k s))
    (le : B ≤ N) (hr : 0 ≤ R)
    {σ C : ℝ} (slack : ε * H + level w * (B*R) ≤ σ)
    (cap : (ε + level w)*B ≤ C) :
    ∃ u, (∀ x ∈ allow, u x ∈ Set.Icc (rain x) (rain x + 2*σ)) ∧
      Halo f allow R C N u := by
  choose c good run using fun k s =>
    canopy packs (spin k s) (fun P : v.Pose Z => (P.pair k).string s) hr
  let t : Camp v Z := ⟨v.Pose Z, id, c⟩
  have gt : t.Good (B*R) N := fun k s => (good k s).mono le_rfl le
  refine ⟨fun x => fc.u t x + σ, ?_, ?_⟩
  · intro x hx
    obtain ⟨hi,lo⟩ := abs_le.mp (fc.estimate gt (d := x) hx)
    change _ ≤ _ - rain x at hi
    change _ - rain x ≤ _ at lo
    obtain ⟨a,b⟩ := abs_le.mp (gt.cost_le (mul_nonneg (Nat.cast_nonneg _) hr) w x)
    constructor <;> linarith
  · intro X b hb x label offset ok loop
    choose ξ hξ using fun k s => run k s X b hb N x (loop k s)
    let α : X.Pt → Arrays S Z := fun z k s => ξ k s z
    have acc : t.Accent X (B*R) (B*b) N x α := ⟨label,offset,hξ⟩
    have nn := mul_nonneg (Nat.cast_nonneg B) hb.1
    obtain ⟨v',ws,est⟩ := fc.arc gt X
      ⟨nn, mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg _)⟩ acc ok
    refine ⟨fun z => v' z + σ, ?_, ?_⟩
    · intro curve z hz
      have h := ws curve z hz
      rw [show -(fun z => v' z + σ) = (fun z => (-v') z + -σ) from
        funext fun _ => neg_add _ _]
      exact h.add ((Berk.HarmAt.const _).wpshAt h.covered)
    · intro z
      obtain ⟨i,j⟩ := abs_le.mp (est z)
      obtain ⟨i',j'⟩ := abs_le.mp (acc.cost_le nn w z)
      change |fc.u t (x z) + σ - (v' z + σ)| ≤ C*b
      exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_right cap hb.1],
        by linarith [mul_le_mul_of_nonneg_right cap hb.1]⟩

end Anchor
end OAI.NumberTheory.Langlands.LatticeModifications
