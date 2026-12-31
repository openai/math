module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Receipt

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter _root_.Topology Lab Euler
open scoped CoeffNorm
open Film Wall Wall.Ordnance

variable {R : Roster} {S : Wall.Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}
open Plaques

variable {F : Matinee b} {w : A.Offer σ}

namespace Wall.Ordnance.Offer

variable {μ : b.Stamp} {f : A.D.plaques.weights →L[ℂ] ℂ}
    {P : A.D.Batch} {s : Finset ℤ} {k : ℤ}

lemma Receipt.row (r : w.Receipt μ f) (v : w.Valid b) (t : b.Trusted μ)
    (m : w.Menu P s k) (i) :
    f (A.D.plaques.chip (P.small i)) =
      (↑(R.Haar.real (P.V i)) : ℂ) •
        ∑ δ : s, (w.request P s k (i,δ)).price μ := by
  rw [r.read v t (P.co i) (m.test i) m.large,Finset.sum_image,←Finset.sum_attach]
  · rfl
  · exact (add_left_injective k).injOn

lemma Receipt.cost (r : w.Receipt μ f) (v : w.Valid b) (t : b.Trusted μ)
    (m : w.Menu P s k) (c) :
    f (A.D.plaques.launch (P.step c)) =
      ∑ i, P.factors s c i • (w.request P s k i).price μ := by
  rw [Setting.Batch.step,map_sum,map_sum,Fintype.sum_prod_type]
  have e i : A.D.plaques.launch (A.D.plaques.bit (P.small i)) = A.D.plaques.chip (P.small i) := rfl
  simp only [map_smul,e,r.row v t m, ← mul_smul, Finset.smul_sum, Setting.Batch.factors]


end Wall.Ordnance.Offer

namespace Matinee

def ask (F : Matinee b) (i : A.Leaf σ) := spool F.dim (fun l => i.price (F.wage l))

lemma Valid.pays (v : F.Valid) {i : A.Leaf σ} {X} {h : b.shelf.Active X}
    (g : i.val.Leg (b.quote X h) Eq LinearMap.id) :
    F.ask i = F.showAt X (g.hom.script i.script) := by
  exact congrArg (spool F.dim) (funext fun l => Leaf.price_eq (v.trusted l) g)

lemma Valid.rune_ask (v : F.Valid) {i : A.Leaf σ} (h : i.Reached b) (l) :
    runeAt 0 l (F.ask i) = i.price (F.wage l) := by
  obtain ⟨X,h,⟨g⟩⟩ := h
  rw [v.pays g, v.reflects h (g.eligible i.eligible), Leaf.price_eq (v.trusted l) g]

end Matinee

namespace Wall.Ordnance.Offer

structure Screen (w : A.Offer σ) (F : Matinee b) where
  ok : F.Valid
  valid : w.Valid b
  echo : List (σ → ℝ) → A.D.plaques.weights →L[ℂ] ℂ
  receipt (l) : w.Receipt (F.wage l) (echo l)

namespace Screen

variable (p : w.Screen F) (C : Canvas A.D)
    {P : A.D.Batch} {s : Finset ℤ} {k : ℤ}

/-- Polynomial-valued income on continuous weights. -/
def image : C.space →L[ℂ] MvPolynomial σ ℂ :=
  (spool F.dim).comp (ContinuousLinearMap.pi (fun l => C.wider (p.echo l)))

lemma degree (z) : (p.image C z).totalDegree ≤ F.dim :=
  Film.degree _ _

theorem asks (m : w.Menu P s k) (c) :
    p.image C (C.inc (A.D.plaques.launch (P.step c))) =
      ∑ i, P.factors s c i • F.ask (w.request P s k i) := by
  unfold Matinee.ask
  simp_rw [← map_smul]
  rw [← map_sum]
  refine congrArg (spool F.dim) (funext fun l => ?_)
  change C.wider (p.echo l) (C.inc _) = _
  simp only [C.wider_inc,Finset.sum_apply,Pi.smul_apply]
  exact (p.receipt l).cost p.valid (p.ok.trusted l) m c

theorem shows (m : w.Menu P s k) {X} {h : b.shelf.Active X}
    (a : w.House P s k b h) (c) :
    p.image C (C.inc (A.D.plaques.launch (P.step c))) =
      plate a c (F.showAt X) := by
  rw [p.asks C m]
  exact Finset.sum_congr rfl fun i _ => congrArg (P.factors s c i • ·) (p.ok.pays (a i).leg)

lemma continuous_rune (x l) :
    Continuous (fun z => runeAt x l (p.image C z)) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact tendsto_linear_degree (A := runeAt x l) (L := fun _ => runeAt x l)
    (.of_forall (p.degree C)) ((p.image C).continuous.tendsto z) (fun _ => tendsto_const_nhds)

end Screen
end Wall.Ordnance.Offer

namespace Wall.Canvas

variable {D : Setting R} (C : Canvas D)

def embark : D.plaques.simple →ₗ[ℂ] C.space :=
  C.inc.toLinearMap.comp D.plaques.launch

lemma embark_dense : DenseRange C.embark := by
  intro x
  rw [closure_subtype]
  apply closure_mono _ (show x.1 ∈ closure (D.plaques.simple : Set _) from C.max x.2)
  intro y hy
  exact ⟨C.embark ⟨y,hy⟩,Set.mem_range_self _,rfl⟩

lemma by_menu {w : A.Offer σ} (C : Canvas A.D) (e : AfterFine A.D w.CanTest)
    (p : C.space → Prop) (closed : IsClosed {x | p x})
    (h : ∀ ⦃P⦄, w.Menu P w.sectors 0 → ∀ c, p (C.embark (P.step c)))
    (x) : p x :=
  C.embark_dense.induction_on x closed fun z => by
    obtain ⟨P,c,rfl,m⟩ := Offer.exists_menu e z
    exact h m c

end Wall.Canvas

namespace Wall.Ordnance.Offer.Screen

variable (p : w.Screen F) (C : Canvas A.D)


lemma rune_image (e : AfterFine A.D w.CanTest) (l) (z) :
    runeAt 0 l (p.image C z) = C.wider (p.echo l) z := by
  refine C.by_menu e _ (isClosed_eq (p.continuous_rune ..) (C.wider _).continuous) ?_ z
  intro P m c
  change runeAt _ _ (p.image C (C.inc (A.D.plaques.launch (P.step c)))) =
    C.wider _ (C.inc (A.D.plaques.launch (P.step c)))
  rw [p.asks C m,map_sum,C.wider_inc,(p.receipt l).cost p.valid (p.ok.trusted _) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,p.ok.rune_ask]
  exact p.valid.reach _ (m.coarse p.valid i.1)

end Wall.Ordnance.Offer.Screen
end OAI.NumberTheory.Langlands.LatticeModifications
