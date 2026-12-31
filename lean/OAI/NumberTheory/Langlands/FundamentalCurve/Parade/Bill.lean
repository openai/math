module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Parade.Wide
public import OAI.NumberTheory.Langlands.ED.Family
import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.BoxLoss
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Prices.Eligible
import OAI.NumberTheory.Langlands.Profile.Weight

/-!
# Mixed price of broad slots

We lift slots into products by horizontal families of rank one.
At a mixed width, the slot degree is compared with that at zero
(unmixed and without the horizontal factor). This change is additive
in disjoint profiles: the loss to a binary split is the same at both
places by `boxLoss`. So the change amounts to adding up the changes
on the short-profile pieces of a partition.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Parade

open CategoryTheory.Langlands

open ArithmeticIntersections ED
open scoped Ac

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {d e : Type} [Fintype d] [Fintype e]

omit [Division] [Group G] [BorelSpace G] [IsCompactLie G] in
private theorem join_add {f g : Profile G} (h : Disjoint f g) : f ⊔ g = f + g := by
  have eq : f ⊓ g = 0 := h.eq_bot
  rw [← Profile.sup_add_inf, eq, add_zero]

/-- Witnessing change `a` in degree. -/
def Bill (F : Parade P L G d) (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (D : Set (Width d)) (w : ℝ) (A : Diagram e R.B) (U : Width (d ⊕ e))
    (f : Profile G) (a : ℝ) : Prop :=
  ∃ x : F.SlotArrows w f, F.Wide l m s D x ∧
    ∃ X, IsBox s.target (tensorBi _) D Set.univ x.diagram A X ∧
      bdeg (X U) = bdeg (F.slot w f 0) + a

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {F : Parade P L G d} {D : Set (Width d)} {w : ℝ}
variable {f g : Profile G}
variable {A : Diagram e R.B} {U : Width (d ⊕ e)}

theorem Wide.family {x : F.SlotArrows w f} (h : F.Wide l m s D x) :
    s.Family D x.diagram :=
  ⟨h.scalar,h.upper,h.pencil⟩

variable [SetupPricesAPI] [RatesAPI]

private theorem Broad.split
    (hf : F.Broad l m s D w f) (hg : F.Broad l m s D w g)
    (p : F.Broad l m s D w (f ⊔ g)) (disj : Disjoint f g) (W) (hw : W ∈ D) :
    Renewal.Prices (F.slot w (f ⊔ g) W) (F.slot w f W) (F.slot w g W)
      (bdeg (F.slot w f 0) + bdeg (F.slot w g 0) - bdeg (F.slot w (f ⊔ g) 0)) := by
  constructor
  · rw [p.rank hw, hf.rank hw, hg.rank hw, join_add disj, Profile.mass_add]
  · rw [p.degree hw, hf.degree hw, hg.degree hw,
      p.degree p.zero, hf.degree p.zero, hg.degree p.zero,
      join_add disj, Profile.moment_add]
    ring

variable [Division.Laws] [PencilExtension.{0}]
variable (ha : s.Horizontal A) (hr : ∀ V, brank (A V) = 1) (hu : U ∈ joint D Set.univ)
include ha hr hu

theorem Bill.sup {a b}
    (vf : F.Bill l m s D w A U f a) (vg : F.Bill l m s D w A U g b)
    (p : F.Broad l m s D w (f ⊔ g)) (disj : Disjoint f g) :
    F.Bill l m s D w A U (f ⊔ g) (a + b) := by
  obtain ⟨x,h,X,hx,dx⟩ := vf
  obtain ⟨y,k,Y,hy,dy⟩ := vg
  obtain ⟨z,i⟩ := h.glue k p
  have hz := i.family.isBox (ha.family p.scalar)
  refine ⟨z,i,_,hz,?_⟩
  have loss := Renewal.boxLoss p.scalar.effective p.upper .univ hz hx hy
    (i.res h le_sup_left) (i.res k le_sup_right) (h.res_monic k.toBroad p)
    (h.split k.toBroad p disj) (fun V _ => hr V) hu
  have eq := loss.degree
  rw [dx,dy] at eq
  linarith

theorem Broad.bill (h : F.Broad l m s D w f)
    (a : Profile G → ℝ) (add : ∀ x y, a (x + y) = a x + a y)
    (short : ∀ g, l.SlotOK 0 g → F.Broad l m s D w g → F.Bill l m s D w A U g (a g)) :
    F.Bill l m s D w A U f (a f) := by
  apply h.setup.prices.induct h.setup.tape.pos short _ h.eligible h
  intro x y hx hy d i j k
  have b := Bill.sup ha hr hu (i (k.smaller hx le_sup_left)) (j (k.smaller hy le_sup_right)) k d
  rwa [← add, ← join_add d] at b

end OAI.NumberTheory.Langlands.FundamentalCurve.Parade
