module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provender
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Tuned.Ale
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Gusto
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Chef.PartyCake
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Serve
import Mathlib.Tactic.Linarith

/-! Through roast. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry

open Wall Ordnance Filter Topology

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {p : Pantry A} {b : Buffet} {o : Oven p.I}
    {m : p.V → ℝ} {u : ℝ}
    {Z C E : Type*} [TopologicalSpace Z]
    [Lattice C] [Ranked C] [Lowers C] [OrderBot C]
    [Lattice E] [Ranked E] [Lowers E] [OrderBot E]
    {F : Surface Z C} {G : Surface Z E} {D : Set Z}
    {harvest loss : ℝ}
    {U : p.r.Labels}

section
variable {f : Flare p.I} {a : Chef p.w f (Fin (portions S.dim))}
    (k : Tuned o b m u a)
    (r : p.Range o b)
    (g : p.Good) (c : p.Close m b.δ) (w : p.Wells U b.τ loss)
    {Y : A.Rig} {e : p.X.Arrow Y} {fee : Queue Y.farm Z}
    (h : b.Warranty p F G D harvest u e fee)
include k r g c w h

private lemma budget :
    (1-b.δ)^b.n * harvest - loss ≤
      p.σ * ((p.album.crop Y).gross (e.chime (a.list p.L)) -
        p.r.waste p.album U / b.τ^S.dim) := by
  rw [mul_sub]
  apply sub_le_sub
  · rw [← h.harvest,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ g.σ_nonneg
    rw [r.dim.trans h.dim.symm]
    have scale := (mul_pos r.count r.W).le
    refine gross_lower h.full.ready.honest
      (e.weak (PointedCone.smul_mem _ scale g.works.weak)) (by linarith only [r.tiny]) ?_
    rw [← map_smul,← map_sub,k.list r,smul_comm (1-b.δ),← smul_sub]
    exact e.weak (PointedCone.smul_mem _ scale c.covers)
  · rw [← mul_div_assoc,div_le_iff₀ (pow_pos r.τ _),mul_comm loss]
    exact w.small

private lemma eat {P}
    (H : a.Banquet p.album p.r U p.L (courses (b.whole p) (b.reserve p))
      (p.r.waste p.album U / b.τ^S.dim) e P) :
    b.Nourished F G harvest loss (A.depth*u) (P.roast D fee) := by
  have val := H.valid
  have worth := H.worth h.detailed (by rw [g.dim,h.dim])
  rw [k.credit r] at val worth
  rw [k.tall r,k.top r] at val
  obtain ⟨n,svc,stake⟩ := val.serve h.full (fun _ => h.reserve) worth r.δ.le r.mild
  refine ⟨n,?_,?_⟩
  · simp only [Buffet.cold,Buffet.ask,Buffet.ceiling,Buffet.floor,mul_assoc] at svc ⊢
    exact svc
  rw [h.dim.trans r.dim.symm] at stake
  exact (mul_le_mul_of_nonneg_left (budget k r g c w h)
    (discount_nonneg _ r.δ.le r.mild)).trans stake

end

/-- For any warranted roast, the artifact is nourished.
Use after choosing all static lenses and masks. -/
public theorem Range.repast (r : p.Range o b) (g : p.Good)
    (l : p.Loaded o) (c : p.Close m b.δ) (w : p.Wells U b.τ loss)
    (F : Surface Z C) (G : Surface Z E) (harvest) :
    ∀ᶠ u in 𝓝[>] 0, Till.Cash u →
      ∃ᶠ Y in atTop, ∃ (e : p.X.Arrow Y), ∃ P,
        b.Chant p o.tension m U u e P ∧ ∀ D fee,
          b.Warranty p F G D harvest u e fee →
          b.Nourished F G harvest loss (A.depth * u) (P.roast D fee) := by
  filter_upwards [r.tune g l c] with u bake cash
  obtain ⟨f,a,k⟩ := bake cash
  apply ((k.permit r g c).banquet g.club g.works w.good).mono
  rintro Y ⟨e,P,h⟩
  exact ⟨e,P,k.chant h,fun _ _ pay => eat k r g c w pay h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry
