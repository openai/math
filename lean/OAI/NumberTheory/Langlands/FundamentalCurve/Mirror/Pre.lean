module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Glide
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Awning.Up
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Credit
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Blank.FlatSample
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Rollback

/-! Pre perfect interpolation through glide. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Marker
open Matrix
open scoped Ac Space

set_option autoImplicit false

variable {n Λ : Type} [Fintype n] {T : Shifts Λ n} {l : Λ}


variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}

def sight {L : Type} (R : L → Ribbon X) := fun p => (R p).tape

variable [Space C] [LengthComplete C] [Phases] [Division] [TorsionData] [UnaryLaws]

namespace Aerial

variable {R : (n → ℤ) → Ribbon X} (h : Aerial R) {p : n → ℤ} {d : ℤ}
include h

omit [Fintype n] in
lemma blank (hd : 0 < d) (u) : sight R 0 d u ≤ Blank.sheet X d u :=
  Tape.le_of_mass (Blank.least fun _ => h.scalar)
    (by rw [Blank.mass _ hd]; exact ((h.air _).mass hd _).le)

omit [UnaryLaws] in
lemma sun {L : Rows₂ n} {B} (hs : Suitable T L B) :
    ∃ S : Tape Square X, (B.det : ℝ) * len C X ≤ S.mass ∧
      ∀ f ∈ S, ∀ p a,
        (fun s => f (along p a s)) ∈ sight R (L *ᵥ p) (deg B p) (twist B 0 p a) := by
  have hb : Badge.Sunny B := ⟨hs.symm,hs.pos.1,by
    simpa [deg] using hs.pos.2 (Pi.single 0 1) (by simp)⟩
  let x : Axes (n → ℤ) := fun i j => L j i
  have hx p : L *ᵥ p = run x p := by
    funext i; simp [run, mulVec,dotProduct,x,Finset.sum_apply,mul_comm]
  simpa only [hx,sight] using h.sky x hb 0

variable [DecidableEq n] [PhaseLaws] [Random.API] [TorsionLaws] {v : Slider n X} (g : Glide R 1 v)
include g

lemma see (hd : 0 < d) (u) {I : Type} [Fintype I] {s : I → P}
    (hs : Function.Injective (red ∘ s))
    (hle : d ≤ Fintype.card I) (hp : p = 0 → d < Fintype.card I) :
    (sight R p d u).Reads s := by
  by_cases e : p = 0
  · subst p; exact (Blank.reads hs (hp rfl)).smaller (h.blank hd u)
  have ht : (R p).Stable (fun y => y = ⊥ ∨ y = ⊤) :=
    g.stable (by rintro _ _ _ (rfl|rfl) <;> simp) e
  exact ((h.air p).credit ht hd u).reads ((h.air p).mass hd u) (R p).deg.bot
    (h.semi p) (.inl rfl) (.inr rfl) hs hle

lemma perfect (hp : p ≠ 0) (hd : 0 < d) (u) : Perfect (sight R p d u) d := by
  intro I _ s he hs
  exact (h.see g hd u hs he.le (fun e => (hp e).elim)).bijective
    (((h.air p).mass hd u).trans (by rw [he]; norm_cast))

lemma awning :
    Awning.Valid (Λ:=Unit) (fun _ => 0) (fun _ => sight R)
      (fun _ _ _ => aid X) where
  panel l := {
    fits := ⟨fun _ => rfl,by simp, by
      intro _ _ _ _ _ _
      simp [deg,twist,multiplier]⟩
    deck _ hf := (h.air _).deck hf
    shift _ hf := (h.air _).shift hf
    period _ hf _ hl := (h.air _).toLaw.with_phase hf hl
    neg _ hf := h.neg hf
    mul _ hf a := (h.air _).mul hf (theta_shift a)
    slide _ hf _ _ := by simpa [Slider.path,twist] using hf
    blank hd hf := Blank.linear (h.blank hd _ hf)
    perfect hp hu := by simp only [deg,zero_mulVec,dotProduct_zero,add_zero]; apply h.perfect g hp hu.1
  }
  symm _ := isSymm_zero
  moment _ := by simp [shifted]
  sky hs := by
    obtain ⟨S,hm,hS⟩ := h.sun hs
    exact ⟨fun _ => S,by simpa,fun _ _ hf p _ => hS _ hf p⟩

lemma frames [AwningLaw] :
    ∃ F : Frames n X, (Bundle.basic F).Valid ∧
      ∀ {J : Type} [Fintype J] (q : Hull.Query n J), q.Good 0 →
      (Bundle.basic F).scanner J q = (sight R q.p q.degree q.u).sample (Col.copies J X) q.pt := by
  obtain ⟨b,hb⟩ := AwningLaw.resolve (h.awning g) ()
  have e : Bundle.basic b.F = b := by
    rw [Bundle.basic,←hb.rate,←hb.gauge]
  exact ⟨_,e.symm ▸ hb.bundle, fun q hq =>
    e.symm ▸ hb.scan q hq.ne (Awning.up_query hq fun _ => hq)⟩

end Aerial

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
