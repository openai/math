module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.OnAir

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Ordnance ChartBook _root_.Filter Lab Film Euler _root_.Topology
open scoped Film.DepthModule CoeffNorm

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {σ : Type} [Finite σ] {b : A.ChartBook σ}
  {X : A.Rig} {D : ℕ}

namespace Wall.Ordnance.ChartBook
open Till MvPolynomial

lemma paid_degree [TillLaw] {T : Till (b.q X).dir} (h : T.Equipped D)
    (x : b.shelf.Active X) (u) (Y) :
    (checkOut x (parchment h Y) u).totalDegree ≤ D := by
  change ((parchment h Y).sketch (record x u)).totalDegree ≤ D
  have g := record_mem x u
  generalize record x u = r at g ⊢
  induction g using Submodule.span_induction with
  | mem _ g =>
    obtain ⟨_,k,rfl⟩ := g
    rw [Paper.sketch_chip _ k]
    exact (TillLaw.valid h).register.degree_read k.sound Y
  | zero => simp [Paper.sketch_zero]
  | add _ _ g k i j =>
    rw [Paper.sketch_add _ g k]
    exact (totalDegree_add ..).trans (max_le i j)
  | smul _ _ g i =>
    rw [Paper.sketch_smul _ _ g]
    exact (totalDegree_smul_le ..).trans i

namespace Stand.Cinema


lemma iterated_limit {I J : Type*} {l : Filter I} {m : Filter J}
    {F : Type*} [TopologicalSpace F] {f : I → F} {g : I × J → F} {t : F}
    (outer : Tendsto f l (𝓝 t)) (inner : ∀ i, Tendsto (fun j => g (i,j)) m (𝓝 (f i))) :
    Tendsto g (l.curry m) (𝓝 t) := by
  intro s hs
  exact (outer.eventually (eventually_eventually_nhds.mpr hs)).mono fun i hi => inner i hi

variable [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {B : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant σ)} {m : Seal.Mode} {r : b.Stand B}
    (h : r.Cinema m D)

include h

lemma iterated (x : b.shelf.Active X) {u} (hu : u ∈ ripe x)
    {Y : ℕ → (B.sec m).C.Obj} {Z : ℕ → ℕ → (r.book X).till.home.C.Obj}
    (g : ∀ i : ℕ, (r.book X).Pull m (Y i) (Z i))
    {τ : Type} [Finite τ] {p : Route τ σ} {t}
    (outer : Tendsto (fun i => watch p ((h.matinee_valid (Y i)).redeem u))
      UFrame.omega.f (𝓝 t)) :
    Tendsto (fun ij => watch p (watch (b.q X).dir.old
        (checkOut x (parchment (h.equipped x) (Z ij.1 ij.2)) u)))
      (UFrame.omega.f.curry UFrame.omega.f) (𝓝 t) :=
  iterated_limit outer (fun i =>
    tendsto_linear_degree (L := fun _ => watch p)
      (.of_forall fun j => (watch_degree _ _).trans (paid_degree (h.equipped x) x u (Z i j)))
      (h.earns x hu (g i)) (fun _ => tendsto_const_nhds))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Stand.Cinema


namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel

open Ordnance ChartBook _root_.Filter Lab Film Euler _root_.Topology Till AG Space
open scoped Film.DepthModule CoeffNorm

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
  {σ τ : Type} [Finite σ] [Finite τ]
  {d : Dial S σ} {b : B.ChartBook τ} {f : Chord A σ B τ}
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]
  {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
  [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
  {p : Freight (A.alcove d) b f}
  [ChowPointAPI R.k] [ProperCancel (Space R.k)]
  (h : Channel p i j e)

include h

theorem arrival [BookLaw] [SealLaw] [TillLaw] [Collapse.RateTheorem]
    {P : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Scene (orthant τ)} {m : Seal.Mode} {D : ℕ} {r : b.Stand P}
    (c : r.Cinema m D) {Y : B.Rig} (y : b.shelf.Active Y) {w}
    (ripe : shipped p i j e w ∈ ChartBook.ripe y)
    {F : Matinee (A.alcove d)} (v : F.Valid)
    {X : ℕ → (P.sec m).C.Obj} {Z : ℕ → ℕ → (r.book Y).till.home.C.Obj}
    {k : ℝ} (pan : Matinee.Pan f.call f.width k F (fun n => r.matinee m D (X n)))
    (pull : ∀ n, (r.book Y).Pull m (X n) (Z n)) :
    Tendsto (fun n =>
        watch (.ofRat f.width) (watch (b.q Y).dir.old
          (checkOut y (parchment (c.equipped y) (Z n.1 n.2)) (shipped p i j e w))))
      (UFrame.omega.f.curry UFrame.omega.f)
      (𝓝 ((k : ℂ) • v.redeem (measure A d i j e w))) :=
  c.iterated y ripe pull
    (pan.redeem v (fun n => c.matinee_valid (X n)) h.sa h.sb h.pg
      (h.compact.purse w) (h.compact.shipped h.sa h.pg w))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Channel
