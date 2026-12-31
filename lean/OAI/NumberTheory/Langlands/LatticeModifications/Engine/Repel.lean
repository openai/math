module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.CoatTest

/-!
# Repelling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Engine
open Real EN Rates

variable {Leg : Type} {c : ClockData Leg} {K : LabelKit}
  {A : RateAtlas K} {p : Nat.Primes} {G : Geo K}
  {h : Chassis c} {t : Tuner} {s : ℝ}

lemma Stops.repels (f : Setup A t h s) (Q : Choir A G p)
    (bnd : ∀ k, Real.log (Nat.card (Ink.label t (h.Ax k) s)) ≤ s ^ (1.5:ℝ))
    {u H w : ℝ} {P : f.R.Plan f.g} {F : f.R.Swatches h}
    {i : f.g.Color} {y : Echo G (f.bank (some i))}
    {T : f.R.Film h p}
    (st : Stops f.m s u H P F T i w)
    (ok : Reel.Reasonable T (body s))
    (near : Mimes f.m s u y (f.echo Q T (some i))) :
    f.Repels Q u H P F i y w := by
  obtain ⟨x, hx, hy, a, D, ha, ha', hd, hd', le⟩ := st
  refine ⟨T, x, ok, near, hx, hy, a, D, ha, ha', hd, hd', le_trans (add_le_add_right ?_ _) le⟩
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bnd (f.R.summand j.1)) (sq_nonneg _)) (f.R.wt_pos f.m _).le

namespace Rig

variable {m : Micro} {w : Stock m} {C : Type} [Fintype C] [DecidableEq C]

def setup (r : Rig c w C) (A : RateAtlas K) (t : Tuner) (h : Chassis c) (s : ℝ) :
    Setup A t h s :=
  ⟨m, w, r.R, r.hire, r.level, r.g⟩

variable {α J : Type} {o : Orders c α J C} {tag : w.Leaf → α}
  {r : Rig c w C} {b D : ℕ} {K₀ R B u q : ℝ}

lemma Layout.fits [Fintype Leg] (l : r.Layout tag o b q R s)
    (few : Fintype.card w.Leaf ≤ m.lg ^ 10) :
    (r.setup A t h s).Fits :=
  ⟨l.fit, few, l.hire⟩

variable [Fintype J] {v : o.Command h b}
  {P : r.R.Plan r.g} {F : r.R.Swatches h}

lemma Delivers.rehearses (d : r.Delivers p D K₀ R B s u tag v P F)
    (Q : Choir A G p) (X : Library α h p) (hx : v.Safe R s u X)
    {H lo hi} (test : v.Test D K₀ R B u H X lo hi)
    (T : r.R.Film h p)
    (near : let f := r.setup A t h s
            ∀ i, Mimes m s u (f.echo Q T i) (f.echo Q (r.film tag X) i)) :
    (r.setup A t h s).Rehearses Q u H P F T lo hi :=
  ⟨r.film tag X, d.reasonable X hx, near, d.allows X hx _ _ _ test⟩

lemma Delivers.repels (d : r.Delivers p D K₀ R B s u tag v P F)
    (Q : Choir A G p)
    (bnd : ∀ k, Real.log (Nat.card (Ink.label t (h.Ax k) s)) ≤ s ^ (1.5:ℝ))
    (X : Library α h p) (hx : v.Safe R s u X) (i : C) (ρ)
    (tip : (v (o.focus i)).Tip D K₀ s ((o.job (o.focus i)).view X) ρ)
    (H loss : ℝ) (hH : H ≤ cap s * u) (hl : loss ≤ r.mass i * s ^ (-1.8:ℝ))
    (y : Echo G ((r.setup A t h s).bank (some i)))
    (near : Mimes m s u y ((r.setup A t h s).echo Q (r.film tag X) (some i))) :
    (r.setup A t h s).Repels Q u H P F i y loss :=
  Stops.repels _ Q bnd (d.stops X hx i ρ tip _ _ hH hl) (d.reasonable X hx) near

end Rig
end OAI.NumberTheory.Langlands.LatticeModifications.Engine
