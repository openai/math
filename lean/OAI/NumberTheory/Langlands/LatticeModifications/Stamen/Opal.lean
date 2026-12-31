module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Kiln
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.Bench
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Dwindle

/-!
# Narrow coupons

Each wide plate reduces on the bare years. Moreover on plain
packets the effective kernel dwindles against these coupons.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Supply Cuisine Quest Mandate

variable {I : Type} {M : Machine I}

section
variable {l q : Lamps M} (c : Curtain l q)

private def narrow (P : Plate l) : Plate q :=
  fun i A => Classical.epsilon ((c i).Reduces (P.cut i A))

variable [ShadeTools] {i : I} (h : (c i).Sound)
include h

private lemma reduce (P : Plate l) (A) :
    (c i).Reduces (P.cut i A) ((narrow c P).cut i A) := by
  apply Classical.epsilon_spec
  obtain ⟨f,e⟩ := ShadeTools.cover h.wide (P.cut i A)
  rw [← e]
  exact ⟨_,h.reduces_range f⟩

private lemma claim (P : Plate l) {b} (r : Receipts M b) :
    (c i).Reduces (P.claim r i) ((narrow c P).claim r i) := by
  -- cf PIT.Shades.Matches.claim
  refine h.reduces_sup _ _ (fun _ => ?_) _
  apply Lamp.Shade.Reduces.push_p h
  apply Lamp.Shade.Reduces.push_p h
  apply Lamp.Shade.Reduces.wr h
  exact (reduce c h P _).push h _

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {y : ℕ → S.QuakeShape} {P : Site l y}
    (r : Cab M P) (c : CurtainFor r) (j : ℚ)

public def opal (m : Worth.Mask S) (t : ℝ) : Plate r.bare.lamp :=
  narrow c (r.screen (Worth.link P.s m j t))

variable [ShadeTools]

public lemma opal_reduces {i} (h : (c i).Sound) (m t A) :
    (c i).Reduces ((r.screen (Worth.link P.s m j t)).cut i A)
      ((opal r c j m t).cut i A) :=
  reduce _ h _ _

public theorem evaporates [Serre.Available.{0}] (h : Shines r c j) (u : c.Down r.U)
    {Ω D : Worth.Mask S} (g : Ω ≤ D) :
    Evaporates (station r) (fun x => opal r c j (D ⊓ x)) (recipe r c j) (Snow P j) Ω := by
  intro x X _ _ _ w z a hz
  have d := h.deserves w z
  have v : Receipts.Valid r.U (penny M X) := a.mono fun _ b i => Slip.penny_valid (b i)
  refine dwindles Ω (h.good.earns w z) d.bound d.raw_le (fun m l N n => ?_)
  rw [coupon,plateSub,← Mor.push_le_iff]
  rw [inf_eq_right.mpr (l.trans g)]
  exact d.record hz m n _ v _ (u.mono fun _ hi => claim c hi _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
