module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Film
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cameras.Reflection

/-!
# Unary reflections through film
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
variable [GenericKit.{0}] {o : Outpost B} {I : Type}
variable {z : Actual s o I} {W : I → ℝ} {U : UFrame I}
variable {l : S.Scope o.p} {a : S.QuakeShape} {T : I → Terrain l (fun _ => a)}

namespace Actual.Films

open CategoryTheory.Langlands

def Focused (f : z.Films W) (U : UFrame I) (k : z.Domain) (p : z.Cut) : Prop :=
  Cameras.Reflects f.cameras U k (fun i => genRed (W i) (p i))

namespace Primed

variable [Serre.Available.{0}] {f : z.Films W} {m : ℝ}
variable (h : f.Primed U T m)

include h

lemma vote {k : z.Domain} {p : z.Cut}
    (a : f.Focused U k p) :
    (z.table U).vote k = z.speak U p := by
  let w := fun i => (z i).w
  rw [h.speak]
  exact dist_eq_zero.mp (tendsto_nhds_unique (Table.resonance _ h.rate.ok _ _)
    ((h.well w w).tends_shoot a))

omit [Serre.Available] in
lemma focus_infs {D : Type*} (s : Finset D) (k : D → z.Domain) (p : D → z.Cut)
    (a : ∀ d ∈ s, f.Focused U (k d) (p d)) (q : z.Cut)
    (e : Tendsto (fun i => rdist (genRed (W i) (q i))
      (s.sup fun d => genRed (W i) (p d i)) / (fee z T i * W i)) U.f (𝓝 0)) :
    f.Focused U (s.inf k) q := by
  let w := fun i => (z i).w
  have r := h.well w w
  refine r.reflects_near
    (r.reflects_infs s k (fun d i => genRed (W i) (p d i)) a) ?_
  refine e.congr' (h.pos.mono fun i hi => ?_)
  exact congrArg (_ / ·) (congrArg (_ * ·) (max_eq_left hi.le).symm)

lemma vote_infs {D : Type*} (s : Finset D) (k : D → z.Domain) (p : D → z.Cut)
    (a : ∀ d ∈ s, f.Focused U (k d) (p d)) {k₀ : z.Domain} {q : z.Cut}
    (b : f.Focused U k₀ q)
    (e : Tendsto (fun i => rdist (genRed (W i) (q i))
      (s.sup fun d => genRed (W i) (p d i)) / (fee z T i * W i)) U.f (𝓝 0)) :
    (z.table U).vote k₀ = s.inf fun d => (z.table U).vote (k d) := by
  rw [← Table.infs _ h.rate.ok, h.vote b, h.vote (h.focus_infs s k p a q e)]

omit [Serre.Available] in
lemma focus_toss (k : ∀ i, Sb ((z i).shot.eval (z i).shot.wheel)) (p : z.Cut)
    {u : I → ℝ} {r : ℝ} (pos : ∀ᶠ i in U.f, 0 < u i)
    (rate : Tendsto (fun i => u i * g.rank (z i).X) U.f (𝓝 r))
    (cost : Tendsto (fun i =>
      rdist ((z i).shot.barrel.pull (k i)) ((z i).faint ((z i).seal (p i))) /
        u i) U.f (𝓝 0)) :
    f.Focused U (fun i => (z i).shot.toss (k i)) p := by
  have tend := cost.mul rate
  rw [zero_mul] at tend
  refine tend.congr' ?_
  filter_upwards [pos, h.exposed, h.rate.on] with i hp he hs
  change _ = rdist ((z i).shot.feed.pull ((z i).shot.toss (k i)))
    ((z i).glare ((f i).take (genRed (W i) (p i))))
  rw [he.reduce, Shot.feed_pull_toss, ← mul_assoc, div_mul_cancel₀ _ hp.ne']
  unfold Sight.glare rdist
  rw [Shot.cyl_gap _ hs.staffed, Shot.cyl_gap _ hs.staffed, add_mul]
  rfl

end Primed

end Actual.Films

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
