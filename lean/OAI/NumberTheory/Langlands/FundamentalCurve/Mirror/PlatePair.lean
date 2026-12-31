module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Link
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Zoom
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Bill.BillProduct

/-! Products of plates and rides. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion Spindle
open Code hiding Plane
open scoped Ac Space

set_option autoImplicit false

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C} {X : C} {s : Sheet S X}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open Topology
variable {W : Bank N}


variable {Y : C} {t : Sheet S Y}

lemma Plate.pair [PhaseLaws] [TorsionLaws] [Random.API]
    [Degree.EnergyAPI.{0}] [SwayLaw] [MixtureLaw]
    [Abel N] [Measured N] [SpaceTensor N]
    (h : W.Deep) (d : Plate W s) (e : Plate W t) :
    ∃ f : Plate W (s.tensor t),
      ∀ p, Duet (Sb.pair X Y) (d.par p) (e.par p) (f.par p) := by
  let u := d.zoom e.n e.n
  let v := e.zoom d.n d.n
  obtain ⟨a,hp,ha⟩ := u.backed.pair v.backed h
  refine ⟨⟨a,u.n,ha,hp.iso u.iso v.iso,u.ne⟩, fun p => ?_⟩
  have h1 : u.par p = d.par p := by
    rw [par_zoom,div_self (gain_ne _),one_smul]
  have h2 : v.par p = e.par p := by
    rw [par_zoom,div_self (gain_ne _),one_smul]
  rw [← h1,← h2]
  unfold par
  rw [show v.n = u.n from mul_comm ..]
  exact (hp.mixes u.iso v.iso).duet _ _



lemma Rides.pair {a : Roll W s} {b : Roll W t} {c : Roll W (s.tensor t)}
    (hp : ∀ k p, Duet (Sb.pair X Y) ((a k).par p) ((b k).par p) ((c k).par p))
    (hx : 0 < len C X)
    {n} {m : Fin n → ℕ} {F : FlagChain (Sb X) n} {H : ∀ i, FlagChain (Sb Y) (m i)}
    {r w} {r' : ∀ i, Fin (m i) → Triple} {w' : Fin n → Plane → ℝ}
    (ha : Rides a F r w) (hb : ∀ i, Rides b (H i) (r' i) (w' i))
    {k : ℕ} {G : FlagChain (Sb (X ⊗ₒ Y)) k} {e} {v : Fin k → Triple}
    (hg : Graft F H e G) (hv : ∀ i j, v (e ⟨i, j⟩) = r i + r' i j) :
    Rides c G v (fun x => w x + ∑ i, (F.mass i / len C X) * w' i x) := by
  refine ⟨fun x => add_nonneg (ha.1 x) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (F.mass_nonneg _) hx.le) ((hb i).1 x)), fun p => ?_⟩
  obtain ⟨f,u,lf,lu,hf⟩ := ha.2 p
  choose g z lg lz hz using fun i => (hb i).2 p
  let P i := F.mass i / len C X

  refine ⟨fun k j => f k (e.symm j).1 + g _ k (e.symm j).2,
    fun k => u k + ∑ i, P i * z i k,
    tendsto_pi_nhds.mpr (fun j => ?_),
    lu.add (tendsto_finsetSum _ (fun i _ => tendsto_const_nhds.mul (lz i))),fun n => ?_⟩
  · obtain ⟨⟨i,j⟩, rfl⟩ := e.surjective j
    rw [e.symm_apply_apply,hv]
    rw [show diag (r i + r' i j) (way p) = diag (r i) (way p) + diag (r' i j) (way p) by
      simp [diag,form]; ring]
    exact (tendsto_pi_nhds.mp lf i).add (tendsto_pi_nhds.mp (lg i) j)
  · refine Bill.lex (hp n p) (hf n) (fun i => hz i n) e hg (by intros; dsimp only; rw [e.symm_apply_apply])
      (fun y _ hy => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← mul_assoc,Sb.rk_top,← hy]
    dsimp [P,FlagChain.mass]
    field_simp

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
