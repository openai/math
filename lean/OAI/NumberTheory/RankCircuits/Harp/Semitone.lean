/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Console

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Tally Arena Dynamo Harp Harp.Pool
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]

variable {I : NSA.Obj.{0}} {g : Scale}
  {P : Pool z.E I} {u : Query z.E I} {X : z.Z.Pt}

private theorem one_yield (P : Pool z.E I) (X) (u : Query z.E I) (x : ℝˢ) :
    z.yieldSum P X (iconst (fixed Unit) u) (iconst _ x) = tuning x * z.plunk P u X := by
  simp only [yieldSum,iconst_apply]
  rw [Scale.sum_const (c:=tuning x * z.plunk P u X),
    show (hcard (fixed Unit) : ℝˢ) = 1 by standardize; simp, Scale.res_one, one_mul]

omit [z.Ukulele] in
private theorem one_gram (P : Pool z.E I) (u : Query z.E I) (x : ℝˢ) (b i j) :
    P.gram (iconst (fixed Unit) u) (iconst _ x) b i j =
      x * (P.shape u b i * P.shape u b j) := by
  simp only [gram,iconst_apply]
  standardize; simp [FMeasure.eval_count]

variable {z}

omit [z.Ukulele] in
private theorem one_bright (c : P.Clear g u) {x} (m : g.Mod x) (p : 0 ≤ x) :
    P.Bright g (iconst (fixed Unit) u) (iconst _ x) :=
  ⟨⟨inferInstance,
    fun _ => by rw [iconst_apply]; exact c.toValid,
    fun _ => by rw [iconst_apply]; exact m,
    fun _ => by rw [iconst_apply]; exact p⟩,
    fun _ => by rw [iconst_apply]; exact c.literal⟩

theorem ConcertLaw.singleton (h : z.ConcertLaw g P X) {v}
    (cu : P.Clear g u) (cv : P.Clear g v)
    {x} (m : g.Mod x)
    (e : ∀ b i, P.shape u b i =ₐ[g.v] x * P.shape v b i) :
    z.plunk P u X =ₐ[g.v] (tuning (x^2) * z.plunk P v X).val := by
  have cmp := h (one_bright cu (x:=1) (by trop) zero_le_one)
    (one_bright cv (by trop) (sq_nonneg x)) (fun b i j => by
      rw [one_gram,one_gram,one_mul,sq, mul_mul_mul_comm x x]
      exact (e b i).mul (e b j) (cu.mod _ _) (cu.mod _ _))
  simpa only [one_yield,tuning_one,one_mul] using cmp

theorem ConcertLaw.intensify (h : z.ConcertLaw g P X) (cu : P.Clear g u) :
    z.plunk P u.intensify X =ₐ[g.v] z.plunk P u X := by
  have t := h.singleton cu.toValid.intensify cu (x:=1) (by trop)
    (fun b i => by rw [one_mul,shape_intensify _ cu.fine]; trop)
  simpa only [one_pow,tuning_one,one_mul] using t

variable (z)

theorem plunk_collapse [HFinite I] (P : Pool z.E I) (v) :
    z.plunk P (P.collapse v) = z.plunk P.expanded v := by
  simp [plunk,collapseRow_rod]

theorem plunk_spread (h : P.Ready g) (u) :
    z.plunk P.expanded (P.spread u) = z.plunk P u := by
  simp [plunk,h.spreadRow_rod]

theorem plunk_portrait (h : P.Ready g) (u) :
    z.plunk P.expanded (P.portrait u) = z.plunk P.expanded (P.spread u).intensify := by
  have := h.small.finite
  rw [portrait,z.plunk_spread h]
  simp [plunk,Query.intensify,rod_timesRow,h.spreadRow_rod]

variable {z}

/-- Portrait preserves cost through g, for literal-rate queries.
Lookup via intensification upstairs. -/
theorem ConcertLaw.clear (law : z.ConcertLaw g P.expanded X)
    (h : P.Ready g) (cu : P.Clear g u) :
    z.plunk P u X =ₐ[g.v] z.plunk P.expanded (P.portrait u) X := by
  have c := law.intensify (h.spread_clear cu)
  rw [z.plunk_portrait h, ← z.plunk_spread h u]; exact c.symm

end OAI.NumberTheory.RankCircuits.Archive
