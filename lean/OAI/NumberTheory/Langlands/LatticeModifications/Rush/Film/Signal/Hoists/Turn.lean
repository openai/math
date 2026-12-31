module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Reef
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Mirrors.Resize

/-!
# Pose wages across gybe
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film

open Supply Travel Emission _root_.CategoryTheory Filter Lab
open scoped Ac

variable {E : Type} [Field E] [NumberField E]
  {g : FieldSetup E} {p : Nat.Primes} {l : g.Scope p} {y y' : ℕ → g.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {K : Ac.{0}} [Tensor K] {S : Script} {q : Film l K S}
variable {s : ℕ → ℕ} {c F : Face} {T : J → Terrain l y} {T' : J → Terrain l y'} {W : J → ℝ}
  {d : q.Dials} {γ : TempoBand (stage V)}


variable [Serre.Available.{0}] {D : Depot K}
  {R : Theme I} {x : Years K R} {e : x.Buttons} {β : TempoBand U} {A A' : R.Patch}
  {b : U.Branch (stage V)} {k : Shift x b (q.finalYears W)} {r r' : Face → ℝ}
  {i : R.Pad U}


namespace Signal

structure Hoists (V : UFrame J)
    (v v' : q.Signal D c W) (T : J → Terrain l y) (T' : J → Terrain l y')
    (fare fee : ℝ) : Prop where
  left : v.Reef V c T
  right : v'.Reef V c T'
  swings : ∀ᶠ j in V.f, ∀ ⦃u m z n⦄, q.Top c c (T j) u m → q.Top c c (T' j) z n →
    u = z → Theme.Agree u m n → Theme.Records.Augment frame c m c n fare →
    (D.incl frame (q.years fun _ => W j) c m n).pull (v'.hue j z n) =
      fee • v.hue j u m

variable [Theme.GrowLaw] [Price.InitialAPI] [BookLaw]

theorem Hoists.turn {v v' : q.Signal D c W} {fare fee : ℝ}
    (h : Hoists V v v' T T' fare fee)
    (law : D.Law) (nz : fee ≠ 0)
    (p : q.Gybe D γ d s c T T' W k i fare) :
    v'.dues c T' k i = fee • v.dues c T k i := by
  apply p.mirrors.resize (h.left.float le_rfl p.ne le_rfl p.left law)
    (h.right.float le_rfl p.ne le_rfl p.right law) tendsto_const_nhds nz
  filter_upwards [h.left.mast,h.right.mast,h.swings,p.left.rows,p.right.rows] with j m m' e a a'
  obtain ⟨_,a⟩ := a
  obtain ⟨_,a'⟩ := a'
  have l : q.Luff D c c (T j) (T' j) (W j) (v.hue j) (v'.hue j) fare fee :=
    ⟨m,m',fun t _ => e (t.left.top p.ne a) (t.right.top p.ne a') (by rw [t.card])
      (t.agree _) (t.incl p.ne a a').aug⟩
  exact fun _ => l.swings a a' p.ne law.toBasicLaw

end Signal
end OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film
