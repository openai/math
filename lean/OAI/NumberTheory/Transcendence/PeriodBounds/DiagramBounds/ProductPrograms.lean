module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Substitution
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ProbeGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.ProductStates
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.GeometricSeeds

/- Factored SeedPreparation lemmas/defs to Trolley; strengthened, for deeper recipe provenance. -/

/- torch provenance full-trace only. -/

/-! Combining slots with their side dishes (K.iii). -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT Arena
open scoped Alphabet

namespace SeedPreparation

variable [Digit] {P : SeedTable} {X Y : Type} [Alphabet X] [Alphabet Y]

variable [OperatorBounds] [Stabilize.{1,1}] [AddCommGroup X] [AddCommGroup Y]
  {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
  {r : RecoveryOrders G F S}

def Plays (r : RecoveryOrders G F S) (g : r.Acts P) (d : SeedPreparation P X) (J : ℝ)
    (x : A X) (e : r.Cast → ℝ) :=
  r.Tracks g d.meal (d.serves G J x) e

variable [∀ i, WSpace (Dome F.C S i)] (h : r.Hot) {J T : ℝ}
include h

lemma plays_single (g : r.Acts P) {t : ℝ} (ht : 0 ≤ t + J) :
    (single P X (t+J)).Plays r g J (A.anchor X t) (fun _ => 0) := by
  rw [Plays, serves_single G ht]
  exact h.known g .one (.tensor (.tile X (t+J)) (.tile Unit 0))

variable [Arena.Facts] {g : r.Acts P}
  {d : SeedPreparation P X} {b : SeedPreparation P Y} {x : A X} {y : A Y}
  {e f : r.Cast → ℝ}

lemma Plays.relabel (w : d.Plays r g J x e) (hJ : 0 ≤ J) (hx : Caps 0 T x)
    (a : X ≃+ Y) :
    (relabel a.toEquiv d).Plays r g J (run a.toEquiv x) e := by
  rw [Plays, ← serves_relabel G hJ hx]
  have z := RecoveryOrders.Tracks.perm h w ((a.toEquiv : X ⇝ Y) ⨷ (idG : d.W ⇝ d.W))
  exact z

lemma Plays.prod (w : d.Plays r g J x e) (v : b.Plays r g J y f)
    (hJ : 0 ≤ J) (hx : Caps 0 T x) (hy : Caps 0 T y) :
    (d.prod b).Plays r g J (x ⊠ y) (fun c => e c + f c) := by
  have t := (RecoveryOrders.Tracks.tensor h w v).perm h (weave d b)
  rw [serves_prod G hJ hx hy] at t
  exact t

end SeedPreparation

/-- Combining arbitrarily many slots, fixing side recipe separately
(before choosing meal recipes that may depend on precision of corner recovery).
No dependence of dish on geometric choices. -/
theorem combine [Digit] [OperatorBounds] [Stabilize.{1,1}] [Arena.Facts]
    {I : Type} [fi : Fintype I] (s : I → ResidueForm) :
    ∃ side : ResidueForm, ∀ r : I → Recipe, (∀ i, (r i).side = s i) →
    ∃ b : Recipe, b.side = side ∧
      ∀ (P : SeedTable) (X : I → Type) [∀ i, Alphabet (X i)] [∀ i, AddCommGroup (X i)]
        (d : ∀ i, SeedPreparation P (X i)),
        (∀ i, (d i).recipe = r i) → (∀ i, (d i).Slim) →
        ∃ q : SeedPreparation P (∀ i, X i), Stacked d q ∧ q.recipe = b ∧ q.Slim ∧
          ∀ {A : Arena} {G : Glow A} {F : ThermalInput} {S : Mask (Safe F.C.mood)}
            [∀ R, WSpace (Dome F.C S R)]
            (u : RecoveryOrders G F S) (_ : u.Hot) (g : u.Acts P)
            {J T : ℝ}, 0 ≤ J → 0 ≤ T → ∀ x : ∀ i, A (X i), (∀ i, Caps 0 T (x i)) →
            ∀ e : I → u.Cast → ℝ, (∀ i, (d i).Plays u g J (x i) (e i)) →
              q.Plays u g J (packPi x) (fun c => ∑ i, e i c) := by
  induction I, fi using nary_induction with
  | empty =>
    refine ⟨_, fun _ _ => ⟨.single 0, rfl, ?_⟩⟩
    intro P X _ _ _ _ _
    refine ⟨.single P _ 0, .idle _, rfl, SeedPreparation.slim_single _, ?_⟩
    intro A G F S _ u h g J _ _ _ x _ e _
    have e0 : -J + J = 0 := by ring
    have v := SeedPreparation.plays_single (X := ∀ i, X i) h g e0.ge
    rw [e0, show A.anchor _ _ = packPi x from Subsingleton.elim ..] at v
    simpa using v
  | peel I i ih =>
    obtain ⟨a, ih⟩ := ih (fun j => s j)
    refine ⟨.tensor (s i) a, fun r hs => ?_⟩
    obtain ⟨b, wb, hc⟩ := ih (fun j => r j) (fun j => hs j)
    refine ⟨((r i).prod b).relabel, by simp [Recipe.relabel, Recipe.prod, wb, hs], ?_⟩
    intro P X _ _ d hd hs
    obtain ⟨w, stacked, hw, hw', ht⟩ :=
      hc P (fun j => X j) (fun j => d j) (fun j => hd j) (fun j => hs j)
    refine ⟨((d i).prod w).relabel (Equiv.piSplitAt i X).symm,
      .split d i w stacked, by simp [hw, hd], ((hs i).prod hw').relabel _, ?_⟩
    intro A G F S _ u h g J T hJ hT x hx e ht'
    have p := ht u h g hJ hT (fun j => x j) (fun j => hx j)
      (fun j => e j) (fun j => ht' j)
    have v : Caps 0 T (packPi fun j : {j // j ≠ i} => x j) :=
      Caps.packPi hT (fun j => hx j)
    rw [packPi_splitAt x i,
      show (fun c => ∑ i, e i c) = (fun c => e i c + ∑ j : {j // j ≠ i}, e j c)
        from funext fun _ => Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact ((ht' i).prod h p hJ (hx i) v).relabel h hJ ((hx i).pack v) (peelAdd i X).symm

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
