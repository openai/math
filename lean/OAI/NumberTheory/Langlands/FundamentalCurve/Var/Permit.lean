module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Campus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Table
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Crawl

/-!
# License to drive
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac NNReal Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix Ranked Filter Topology
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {V : Voice D} {g : Gallery D}
variable {m d : Machine D.P} {E : N}
variable {T : Rule m E} {X : M.Sq m.A.pos} {z : M.Rect m.A.pos Unit}
variable {k total : ℝ}
variable {L Q : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice Q] [Ranked Q] [CutOK Q]

open Slide Parlor
variable {ι : Type} [Fintype ι]
variable [MetricSpace Q] {P : Parlor g V ι E Q} {K : Kite M ι L}
variable {Y : M.Sq ι} {b : Gate L Q} {B : Book g ι m}
variable {x v : M.Probe ι} {A R : ℝ}
variable {income : ℝ → M.Probe ι → ℝ}

namespace Book
variable (B)

def turn (Y : M.Sq ι) (h : ℝ) := B.swing (h • Y)

def link (x : M.Probe ι) := B.aim * M.col x

@[simp] lemma turn_zero : B.turn Y 0 = B.X := by simp [turn]

lemma turn_legal (p : M.PSD Y) {h : ℝ} (ph : 0 ≤ h) :
    D.Legal m (B.turn Y h) := B.swing_legal (p.smul ph)
end Book

/-- Accords up to box norm. -/
def OnBox (B : Book g ι m) (V : Voice D) (T : Rule m E) (Y : M.Sq ι)
    (income : ℝ → M.Probe ι → ℝ) (k R : ℝ) :=
  ∀ᶠ h in 𝓝[≥] (0 : ℝ), ∀ x, ‖x‖ ≤ R →
    Accord V (B.turn Y h) (B.link x) T k (income h x)

/-- Identification and support, plus motion of whole carrier. -/
structure Permit (P : Parlor g V ι E Q) (b : Gate L Q) (K : Kite M ι L)
    (A : ℝ) (Y : M.Sq ι) (B : Book g ι m) (T : Rule m E)
    (income : ℝ → M.Probe ι → ℝ) : Prop where
  resident : V.Resident
  reg (u) : K.reg u ↔ P.Clear (b.up u)
  vert (u) : K.d Y u = P.glow Y (b.up u)
  hires (x : M.Probe ι) : ∃ φ, P.Hire x φ ∧ ∀ u, K.h x u = φ (b.up u)
  support : K.Bounded A
  pd : M.PD Y
  formula : D.Formula T
  top : P.view B T = b.up ⊤
  width (η : ℝ) : 0 < η → ∀ᶠ h in 𝓝[>] (0 : ℝ),
    |D.mass T (B.turn Y h) - D.mass T B.X - h*K.d Y ⊤| ≤ h*η
  earned (x : M.Probe ι) (η : ℝ) : 0 < η → ∀ᶠ h in 𝓝[>] (0 : ℝ),
    h * (K.e (M.square x) Y - η) ≤ income h x - income 0 x
  accord (R : ℝ) : ∃ k, OnBox B V T Y income k R

namespace Permit
variable (a : Permit P b K A Y B T income)
include a

lemma read_mono {U W} (h : U ≤ W) (w : W ≤ T) :
    b.dn (P.view B U) ≤ b.dn (P.view B W) := by
  have m : Monotone (P.view B) := fun _ _ e => inf_eq_left.mp (by rw [← P.inf,inf_eq_left.mpr e])
  exact b.dn_mono (m h) ((m w).trans a.top.le)

lemma read_ret {U} (h : U ≤ T) :
    b.up (b.dn (P.view B U)) = P.view B U := by
  refine b.ret ?_
  rw [← a.top, ← inf_eq_left,← P.inf,inf_eq_left.mpr h]

lemma showTable {n} (F : Table T n) :
    ∃ G, F.Shows (b.dn ∘ P.view B) G :=
  F.exists_show (by simp [P.bot,b.dn_bot]) (by simp [a.top,b.dn_top]) a.read_mono

lemma venue [CutOK L] (bo : OnBox B V T Y income k R)
    (hx : ‖x‖ ≤ R) :
    Venue V B.X (B.link x) T k (income 0 x)
      (K.h x) (b.dn ∘ P.view B) 1 := by
  obtain ⟨_,d,e⟩ := a.hires x
  have h := (mem_of_mem_nhdsWithin (show (0:ℝ) ∈ Set.Ici 0 from by simp) bo) x hx
  rw [B.turn_zero] at h
  exact (Parlor.campus d B).venue a.formula h b a.top e

variable [SurfaceTheorem] [PriceTheorem]

lemma staged (bo : OnBox B V T Y income k R) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, ‖x‖ ≤ R →
      Staged V (B.turn Y h) (B.link x) T k (income h x) := by
  filter_upwards [nhdsWithin_mono _ Set.Ioi_subset_Ici_self bo,self_mem_nhdsWithin]
    with h u (ph : 0 < h) x hx
  exact (u x hx).staged a.resident.toRegulated a.formula (B.turn_legal a.pd.psd ph.le)

lemma extend {B' : Book g ι d} {i} (e : B.Into B' i) :
    Permit P b K A Y B' (T.extend i) income := by
  refine { a with
    formula := a.formula.extend _
    top := (P.extend e T).trans a.top
    width := ?_
    accord := ?_ }

  · intro η pη
    filter_upwards [a.width η pη,self_mem_nhdsWithin] with h q (ph : 0 < h)
    rw [(B'.turn_legal a.pd.psd ph.le).mass_extend e.free a.formula,
      B'.legal.mass_extend e.free a.formula,Book.turn,e.swing,e.X]
    exact q
  · intro R
    obtain ⟨k,u⟩ := a.accord R
    refine ⟨k,?_⟩
    filter_upwards [u,self_mem_nhdsWithin] with h q (ph : 0 ≤ h) x hx
    have s := q x hx
    have leg := B'.turn_legal a.pd.psd ph
    have val (t l) : V.price (B'.turn Y h) (B'.link x) t [(l,T.extend i)] =
        V.price (B.turn Y h) (B.link x) t [(l,T)] := by
      have w := a.resident.toAudible.price_extend e.free leg (B'.link x) t [(l,T)]
        (by simp [a.formula])
      rw [Book.turn,e.swing,Book.link,e.link] at w
      exact w
    refine ⟨fun t l j hl hj => by rw [val,val]; exact s.sat t hl hj, ?_⟩
    filter_upwards [s.tail] with t w l hl
    rw [val,w l hl,leg.mass_extend e.free a.formula]
    unfold Book.turn
    rw [e.swing]

end Permit
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
