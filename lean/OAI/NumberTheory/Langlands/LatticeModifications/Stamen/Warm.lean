module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Bulb.Flame.Thin
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Cast
import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Interval
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Transport year ignition through pair motion
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Sponge Sweep Filter Bench
open scoped Ac

variable {I : Type} {M : Machine I} {U : UFrame I} [Serre.Available.{0}]
  {p : Lamps M} {h : Hearth U p} (w : h.setting.Watts)
  {X Y X' : Batch M.N}

variable {hy : Fits U p Y}

/-- A warm packet pair: flame at the specified tolerance, kernel and
slit, in the step setting of a given watt power. -/
def Warm (b : Bulb (wick h hy)) (δ : ℝ) (r : Scalar h.setting.E)
    (X : Batch M.N) (K : Sb (dish U p (X.mul Y))) : Prop :=
  ∃ hx hz, b.Flame w.stage δ (r.app (fire h hx)).range ((path h hx hy hz w).pull K)

variable {w} {b : Bulb (wick h hy)} {δ : ℝ} {r : Scalar h.setting.E}
  {K : Sb (dish U p (X.mul Y))} {K' : Sb (dish U p (X'.mul Y))}

lemma Warm.drift (hot : Warm w b δ r X' K') {g}
    (d : ChangesX U p (fusion M X Y) (fusion M X' Y) g)
    (k : g.hom.push K = K') : Warm w b δ r X K := by
  obtain ⟨hx',hz',fire'⟩ := hot
  let hx := d.ends.1.fit
  let hz := d.ends.1.fitZ
  obtain ⟨f,e⟩ := changes_flicker w hx hy hz hx' hz' d
  change (w.stage.right (wick h hy)).map f.hom ≫ₐ path h hx' hy hz' w =
    path h hx hy hz w ≫ₐ g.hom at e
  refine ⟨hx,hz,fire'.back f.hom_monic (fun a => (w.stage_scales a).exact) (interval_push r f.hom_epic) ?_⟩
  rw [← Mor.seq_pull, e, Mor.seq_pull, ← k, g.hom_monic.pull_push]

/-- One-way path across widths, by monomorphism. -/
def Injects (X Y X' : Batch M.N) (K : Sb (dish U p (X.mul Y)))
    (K' : Sb (dish U p (X'.mul Y))) : Prop :=
  ∃ (f : ∀ i, Mor (glow p X i) (glow p X' i))
    (g : ∀ i, Mor (glow p (X.mul Y) i) (glow p (X'.mul Y) i)),
    ((plan U p).totalMap _ _ f).Monic ∧
    ((plan U p).totalMap _ _ g).push K ≤ K' ∧
    ∀ᶠ i in U.f, (fusion M X Y).hit p i ≫ₐ g i =
      (p i).eye.active.wr (f i) _ ≫ₐ (fusion M X' Y).hit p i

lemma Warm.inject (hot : Warm w b δ r X' K') (inj : Injects X Y X' K K')
    (hx : Fits U p X) (hz : Fits U p (X.mul Y)) {δ' : ℝ}
    (pay : ∀ hx' : Fits U p X', δ * rk (r.app (fire h hx')).range ≤ δ' * rk (r.app (fire h hx)).range) :
    Warm w b δ' r X K := by
  obtain ⟨hx',hz',fire'⟩ := hot
  obtain ⟨f,g,m,k,sq⟩ := inj
  have i : ((plan U p).map (fire h hx) (fire h hx') f).Monic := by
    have a := (peek h hx).inv_monic.seq (m.seq (peek h hx').hom_monic)
    rwa [peek_naturality hx hx',IsoA.inv_hom_seq] at a
  refine ⟨hx,hz,fire'.thin i (fun a => (w.stage_scales a).exact) (interval_le ..) ?_ ?_⟩
  · have e : (w.stage.right (wick h hy)).map ((plan U p).map _ _ f) ≫ₐ path h hx' hy hz' w =
          path h hx hy hz w ≫ₐ (plan U p).totalMap _ _ g :=
      flicker_square w hx hy hz hx' hz' (fusion M X Y) (fusion M X' Y) f g sq
    rw [Mor.gc, ← Mor.seq_pull,e,Mor.seq_pull]
    exact Mor.pull_mono _ ((Mor.gc _ _ _).mp k)
  · rw [Sb.rk_eq,Sb.rk_eq,(w.stage_scales _).sb_mul,(w.stage_scales _).sb_mul,
      mul_left_comm δ,mul_left_comm δ']
    exact mul_le_mul_of_nonneg_left (pay hx') (w.stage_scales _).nonneg

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
