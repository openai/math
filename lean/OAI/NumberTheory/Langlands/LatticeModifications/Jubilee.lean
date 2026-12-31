module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Oath
import OAI.NumberTheory.Langlands.LatticeModifications.CrownDawn
import OAI.NumberTheory.Langlands.LatticeModifications.CrownTwilight
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
Issuing crowns through every finite in-season venue. Local constancy
of this supply, yielding perennial coverage of authority patches.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall


open Polynomial Filter

namespace lockAt

open ArithmeticGeometry.Langlands

variable {G : Ground} {K : FieldOver G} {t : unitBall K.K} {q : G.k[X]}
  {z z' : Tag G.p K.K}

theorem nearby {n : ℕ+} (h : lockAt K z t q (some n)) (ht : t ≠ 0)
    (std : ∃ x hx, z' = Tag.standard G.p x hx)
    (near : z'.α - z.α ∈ Tags.integralDepth G.p _ (- Real.log ‖t ^ (n : ℕ)‖)) :
    lockAt K z' t q (some n) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨x, hx, rfl⟩ := std
  have pos := norm_pos_iff.mpr (pow_ne_zero (n : ℕ) ht)
  have m := Witt.coeff_deep_of_bracket near 0
  rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, hw,
    show (Tag.standard G.p x hx).α.coeff 0 = - x from K.coeff0_adjust _,
    K.coeff0_adjust, ← neg_sub_neg, neg_neg, neg_neg, Deep, norm_sub_rev,
    neg_div, pRad_log _ pos] at m
  obtain ⟨y,e⟩ := unitBall.dvd_iff_norm_le.mpr m
  refine ⟨w + y, ?_⟩
  change _ = Precision.power t (some n) * y at e
  rw [mul_add, ← add_assoc, ← e, add_sub_cancel]
  rfl

end lockAt

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {I : Type}

variable {y : ℕ → S.QuakeShape} {Z : Finset ℕ}

theorem Rise.Guard.steady [Finite I] {g : Rise l I}
    (G : g.Guard y Z) {J : Type*} {U : UFrame J}
    {v : J → Venue l y} {v0 : Venue l y} {W}
    (lim : Venue.Limit U W v v0) (ss : Z ⊆ W) (b : Signet l I)
    (hf : b.FiniteTest) (m : b.Fits (G.tags v0)) :
    ∀ᶠ a in U.f, (∀ s ∈ Z, ((v a).quake s).Standard) → b.Fits (G.tags (v a)) := by
  suffices ∀ i j, ∀ᶠ a in U.f,
      (∀ s ∈ Z, ((v a).quake s).Standard) →
        lockAt l.field (G.tags (v a) i j) b.t (b.q i j) (b.N i j) by
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (this i)]
      with a ha std i j using ha i j std
  intro i j
  have h := m i j
  obtain ⟨n,e⟩ := Option.isSome_iff_exists.mp (hf i j)
  rw [e] at h ⊢
  filter_upwards [lim _ (ss (G.mem i)) j (-Real.log ‖b.t ^ (n : ℕ)‖)] with a ha std
  exact h.nearby b.nonzero (std _ (G.mem i) j) ha

namespace Census

variable {c : Census} (hc : c.Basic)

include hc

theorem issue_rise [Fintype I] [DecidableEq I] {g : Rise l I}
    (z : g.Tags) (std : ∀ i, (g.quake z i).Standard)
    (div : ∀ i, (g.quake z i).Divided) :
    ∃ (D : Diadem g) (k : Crown D), c.accept k ∧ D.Fits z ∧ D.stamp.FiniteTest := by
  obtain ⟨b,f,o,t⟩ := Rise.issue_signet z std div
  let D : Diadem g := ⟨b, ⨆ s, c.min (g.shape s)⟩
  obtain ⟨k, h⟩ := hc.issue D o fun s =>
    le_ciSup (Finite.bddAbove_range fun s => c.min (g.shape s)) s
  exact ⟨D,k,h,f,t⟩

theorem issue_finite (v : Venue l y) (Z : Finset ℕ) (h : ∀ s ∈ Z, (v.quake s).InSeason) :
    ∃ (g : Rise l Z) (G : g.Guard y Z) (D : Diadem g) (k : Crown D),
      c.accept k ∧ D.Fits (G.tags v) ∧ D.stamp.FiniteTest := by
  let g : Rise l Z := ⟨fun i => y i, fun i => (h i i.2).legal.neutral⟩
  let G : g.Guard y Z := ⟨Equiv.refl _, fun _ => rfl⟩
  exact ⟨g,G,issue_rise hc (G.tags v)
    (fun i => (h i i.2).standard) fun i => (h i i.2).divided⟩

theorem issue (v : Venue l y) (Z : Finset ℕ) (h : ∀ s ∈ Z, (v.quake s).InSeason) :
    ∃ (g : Rise l Z) (G : g.Guard y Z) (D : Diadem g) (k : Crown D),
      c.accept k ∧ D.Fits (G.tags v) := by
  obtain ⟨g,G,D,k,a,m,_⟩ := issue_finite hc v Z h
  exact ⟨g,G,D,k,a,m⟩

theorem perennial (l : S.Scope p) : (c.emblem l).Perennial := by
  intro y f t fit Z ss _
  obtain ⟨g,G,D,k,a,m,h⟩ := issue_finite hc t.venue Z fun s hs => fit.inSeason s (ss hs)
  have hL := k.legitimate G g.full
  refine ⟨_, k.legend G g.full, hL.calm, ?_⟩
  intro J U T ae cl
  filter_upwards [ae, G.steady cl.venue ss D.stamp h m] with i hi st
  exact hL.openAt a (st fun _ hs => (hi.inSeason _ (ss hs)).standard)

end Census

end OAI.NumberTheory.Langlands.LatticeModifications
