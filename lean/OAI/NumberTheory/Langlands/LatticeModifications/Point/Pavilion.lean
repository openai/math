module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.IceQuote
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Pocket.Figure
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Footing
public import OAI.NumberTheory.Langlands.LatticeModifications.SeedPaint

/-!
# Paint pavilion

Per-year paint supply from the radial markup hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


lemma cold_le_paint (m : Micro) : m.coldSide ≤ m.paintSide :=
  Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le m.lg_gt.le (by norm_num)))

namespace Antenna

section
variable [GenericKit.{0}] (a : Antenna S B b f t)
  (h : a.s.Wears D) {i : a.I} (c : a.Center i) (client : Client b D)
  (P : SeedPatch (a.s.q i) false) (u δ : ℝ)

def Visit (x : a.s.sites D i) (g d) :=
  x.Inside a.s.r.x (a.s.r.micro i) D.hull ∧ P.Stamp u a.pulseWeight δ (a.read h x) g d

def SurfaceNear (s : Skater S f D (a.s.m D i)) (x d) :=
  ∀ z ∈ s.diag, ∃ g,
    a.Visit h P u δ x g d ∧
      (a.drift i * z)⁻¹ * (g * x.offset client.badge) ∈ S.chart.cube (4*(a.s.m D i).paintSide)

structure AdmitsVisits (n e : ℕ) (X : Set (MGL.AutoSpace S.n F)) : Prop where
  allows {x g d} : a.Visit h P u δ x g d → a.s.r.Allows D.hull n i x
  planted {x g d} : a.Visit h P u δ x g d → Planted ((a.read h x).site false) P g
  tier {x g d} : a.Visit h P u δ x g d → ((a.read h x).string false).Bounded e
  label {x g d} : a.Visit h P u δ x g d → (a.customer h client x).label ∈ X

end

namespace Pocket

variable [GenericKit.{0}] [VelocityKit.{0}]
  {a : Antenna S B b f t} (h : a.s.Wears D) {i : a.I} (c : a.Center i)
  {client : Client b D}
  {θ α μ : ℝ} (p : a.Pocket θ α μ)
  {H : ℝ} (A : a.Arena client H) (r : ℝ)

local notation "m₀" => a.s.m D i

structure Session (air : a.Airspace) (V : Set (Offset S.n F))
    (n e : ℕ) (X : Set (MGL.AutoSpace S.n F)) (G : Gallery S f (D.shelf m₀)) : Prop where
  glide (s) : p.Loaded (m := m₀) A r s → a.Glide h c client s.skater air A.K n p.L
  glaze : a.Glazed c air (A.r m₀) e X
  size : (A.r m₀).r ≤ (a.s.m D i).coldSide
  floor : a.Footing D i A.K V
  step : Drifts.Step S (a.s.m D i).paintSide
  unit : 1 ∈ S.chart.cube (a.s.m D i).paintSide
  routine : p.Routine A r G

variable {τ : Type} (P : τ → SeedPatch (a.s.q i) false) (k : τ) (u δ : ℝ)

structure Pavilion (V : Set (Offset S.n F)) (n e : ℕ) (X : Set (MGL.AutoSpace S.n F)) : Prop where
  admits (j) : a.AdmitsVisits h client (P j) u δ n e X
  distinct : SeedPatch.Distinct P V
  mark : Planted ((a.focus c).site false) (P k) (a.drift i)
  mask : a.mask = (P k).mask
  markup (s) : p.Loaded A r s →
    Nonempty (a.Markup h c s u (a.SurfaceNear h client (P k) u δ s.skater))

variable {p h c A r P k u δ} {V e n X air G}
  (run : p.Session h c A r air V n e X G)
  (hall : p.Pavilion h c A r P k u δ V n e X)

omit [VelocityKit] in
private def Spot (s : Skating S f D m₀ θ α) (k j : τ) (g : Offset S.n F) : Prop :=
  (k = j → ∃ z ∈ s.diag, z⁻¹ * ((a.drift i)⁻¹ * g) ∈ S.chart.cube (a.s.m D i).coldSide) ∧
  (k ≠ j → s.diag = none)

include run hall

private lemma ticket (j : τ) {g} (hg : g ∈ (P j).mask)
    {pitch} (hp : 0 ≤ pitch) (weight : k = j → μ ≤ a.pulseWeight ⬝ᵥ pitch) :
    ∃ s, p.Loaded A r s ∧ s.request ∈ G ∧ Spot s k j g ∧ a.feeCap θ α s.card ≤ pitch := by
  by_cases eq : k = j
  · subst j
    obtain ⟨card,mem,fee⟩ := p.fits _ hp (weight rfl)
    obtain ⟨s,l,r,h,z,hz,near⟩ :=
      run.routine.some _ (run.floor.land _ (by rw [hall.mask]; exact hg)) card mem
    exact ⟨_,l,r,⟨fun _ => ⟨_,hz,S.chart.cube_mono run.size near⟩,
      fun ne => (ne rfl).elim⟩, by rwa [h]⟩
  · obtain ⟨s,l,r,none⟩ := run.routine.none
    exact ⟨_,l,r,⟨fun he => (eq he).elim,fun _ => none⟩,
      by rwa [s.zero none, a.feeCap_zero]⟩

private lemma clear [HaveLocale] {j g} {s : Skating S f D m₀ θ α} (pt : Spot s k j g)
    {x d} (v : a.Visit h (P j) u δ x g d) :
    a.ClearPass h c client s.skater A.K e X x :=
  let adm := hall.admits j
  ⟨adm.tier v, adm.label v, run.floor.apart hall.mark hall.mask hall.distinct
    s.skater v.2.mem (adm.planted v)
    (a.offset_cold h client (adm.allows v)) pt.1⟩

private lemma near {j g} {s : Skating S f D m₀ θ α} (pt : Spot s k j g)
    {x d g'} (v : a.Visit h (P j) u δ x g' d)
    (near : g⁻¹ * g' ∈ S.chart.cube (a.s.m D i).paintSide) :
    a.SurfaceNear h client (P k) u δ s.skater x d := by
  intro z hz
  change z ∈ s.diag at hz
  have eq : k = j := by
    by_contra ne
    simp [pt.2 ne] at hz
  subst j
  obtain ⟨z',hz',hn⟩ := pt.1 rfl
  obtain rfl : z = z' := Option.mem_unique hz hz'
  have ho := a.offset_cold h client ((hall.admits k).allows v)
  refine ⟨_,v,?_⟩
  simpa [mul_assoc] using run.step.three
    (run.step.either (S.chart.cube_mono (cold_le_paint _) hn)).1
    (run.step.either near).1
    (run.step.either (S.chart.cube_mono (cold_le_paint _) ho)).1

lemma Session.paint [HaveLocale]
    {W w₀ : ℝ} {loss : τ → ℝ} (lossOk : μ ≤ loss k)
    (q : Quote m₀ p.L W u)
    {optic : Optic (a.ear i) S (a.s.stock D i)}
    (watched : G.Shows t c optic) :
    a.s.r.Paint h.slot P m₀ a.pulseWeight u w₀ W δ loss
      (fun x => Optic.image optic (u*W) (a.s.music D i x))
      (a.s.stock D i).target := by
  intro ι _ count x j g d inside stamp o pitch simp weight
  obtain ⟨s,l,m,pt,fee⟩ :=
    ticket run hall (j o) (stamp o).mem simp.1
      (fun eq => lossOk.trans (by rwa [eq]))
  obtain ⟨M⟩ := hall.markup s l
  have v (w) : a.Visit h (P (j w)) u δ (x w) (g w) (d w) :=
    ⟨inside w,stamp w⟩
  refine ⟨M.pitch,⟨M.range.1,M.range.2.trans fee⟩,?_⟩
  refine M.paid (run.glide s l) (by rw [l.1]; exact run.glaze) q (watched _ m) x d _ _
    (fun w => (hall.admits _).allows (v w)) (fun w => ?_) (fun w => ?_)
  · split
    · rename_i hv
      have vw := v w
      rw [hv.1] at vw
      exact Or.inr ⟨near run hall pt vw hv.2, le_rfl⟩
    · exact Or.inl le_rfl
  · split
    · subst w
      exact Or.inr ⟨clear run hall pt (v _),
        near run hall pt (v _) (by simpa using run.unit), le_rfl⟩
    · exact Or.inl le_rfl

end Antenna.Pocket
end OAI.NumberTheory.Langlands.LatticeModifications.Point
