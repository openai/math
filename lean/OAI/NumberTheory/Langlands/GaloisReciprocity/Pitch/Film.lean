module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Reach

/-!
# Aperture loss from lattice peeling
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
open Filter

namespace Snap

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

lemma Good.loss_le {X : Snap L} (h : X.Good) : X.loss ≤ rk X.all :=
  (sub_le_self _ (rk_nonneg _)).trans
    ((sub_le_self _ (rk_nonneg _)).trans (rk_mono h.y_le))

lemma split {A B C : Snap L} (ha : A.Good) (hb : B.Good) (hc : C.Good)
    (hb' : B.y ≤ A.y) (hc' : C.y ≤ A.y)
    (bt : ∀ t, B.tag t ≤ A.tag t) (ct : ∀ t, C.tag t ≤ A.tag t)
    (hd : B.all ⊓ C.all = ⊥)
    (hr : rk A.all = rk B.all + rk C.all)
    (hy : rk A.y = rk B.y + rk C.y) :
    A.loss = B.loss + C.loss := by
  have pair {x y} (hx : x ≤ B.all) (hy : y ≤ C.all) :
      rk (x ⊔ y) = rk x + rk y := by
    rw [← rk_sup_add_rk_inf x y]
    have he := (inf_le_inf hx hy).trans_eq hd
    rw [le_bot_iff.mp he,rk_bot,add_zero]
  have ye : A.y = B.y ⊔ C.y := Eq.symm <| eq_of_le_of_rk_ge (sup_le hb' hc')
    (by rw [pair hb.y_le hc.y_le,hy])

  have tr (t) : rk (B.tag t) + rk (C.tag t) ≤ rk (A.tag t) := by
    rw [← pair (hb.tag_le t) (hc.tag_le t)]
    exact rk_mono (sup_le (bt t) (ct t))
  have te (t) : A.tag t = B.tag t ⊔ C.tag t := by
    refine Eq.symm (eq_of_le_of_rk_ge (sup_le (bt t) (ct t)) ?_)
    rw [pair (hb.tag_le t) (hc.tag_le t)]
    cases t <;> linarith [tr false,tr true,ha.tag_sum,hb.tag_sum,hc.tag_sum]
  have jr (t) : rk (A.join t) = rk (B.join t) + rk (C.join t) := by
    rw [← pair (hb.join_le t) (hc.join_le t)]
    simp only [join,ye,te t]
    ac_rfl
  rw [ha.loss_join,hb.loss_join,hc.loss_join,jr,jr,hy,hr]
  ring

end Snap

variable {K : Sky} {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith}

inductive Bandwise (K : Sky) (w : Window) (a : Arc) : Profile K.G → Prop where
  | base {b : Arc} {i : ℤ} {x : ℝ} (ha : b ≤ a) (hx : 0 < x) :
     Bandwise K w a (layer K w b i x)
  | add {F G} (hf : Bandwise K w a F) (hg : Bandwise K w a G) :
      Bandwise K w a (F+G)

/-- One loss table, filmed at arbitrarily wide widths on each arc. -/
structure Film (S : Seat R K) (C : R.Bundle) (w : Window) where
  factor : ℝ
  shade : ℝ
  y (F : Profile K.G) (v : ℝ) : S.Acut C v w.p (-w.b) (-w.a)
  tag (a : Arc) (F : Profile K.G) (v : ℝ) (t : Bool) : S.Acut C v w.p (-w.b) (-w.a)

namespace Film

variable {S : Seat R K} {C : R.Bundle} {w : Window}

def shot (f : Film S C w) (a : Arc) (F : Profile K.G) (v : ℝ) :
    Snap (S.Acut C v w.p (-w.b) (-w.a)) :=
  ⟨S.aper C v w.p (-w.b) (-w.a) F, f.y F v, f.tag a F v⟩

variable [R.Complete]

structure Quality (f : Film S C w) (a : Arc) (F : Profile K.G) (v : ℝ) : Prop where
  good : (f.shot a F v).Good
  rank : rk (f.shot a F v).all = f.factor * F.mass
  amount : rk (f.shot a F v).y = f.shade * F.mass

structure Runs (f : Film S C w) (T : Table) (e : ℝ) : Prop where
  light : 0 < f.factor
  quality {a F} (h : Bandwise K w a F) : ∀ᶠ v in atTop, f.Quality a F v
  loss {a b} (h : b ≤ a) (i) {x} (hx : 0 < x) : ∀ᶠ v in atTop,
    (f.shot a (layer K w b i x) v).loss = f.factor * T b i x
  crop {a F G} (hf : Bandwise K w a F) (hg : Bandwise K w a G)
      (hn : S.Nests C w.p (-w.b) (-w.a) F G) : ∀ᶠ v in atTop,
    Snap.Crop (f.factor * (2*e)) (f.shot a F v) (f.shot a G v)
  peel {a F G} (hf : Bandwise K w a F) (hg : Bandwise K w a G) : ∀ᶠ v in atTop,
    Snap.Peel (f.factor * (2*e)) (f.shot a F v) (f.shot a G v) (f.shot a (F+G) v)
  mono {F G : Profile K.G} (h : F.toFun ≤ᵐ[K.κ] G) : ∀ᶠ v in atTop, f.y F v ≤ f.y G v

namespace Runs
variable {f : Film S C w} {T : Table} {e : ℝ}
variable {a : Arc} {i j : ℤ} {x y : ℝ} (h : f.Runs T e)
include h

private theorem bounds (a : Arc) (i : ℤ) (hx : 0 < x) :
    0 ≤ T a i x ∧ T a i x ≤ x * a.len := by
  obtain ⟨v,hv,hl⟩ := ((h.quality (Bandwise.base (i:=i) (le_refl a) hx)).and
    (h.loss (le_refl a) i hx)).exists
  exact ⟨nonneg_of_mul_nonneg_right (hl ▸ hv.good.nonneg) h.light,
    (mul_le_mul_iff_right₀ h.light).mp (by
      rw [←hl, ←layer_mass hx, ← hv.rank]
      exact hv.good.loss_le)⟩

private theorem loss_twice (a : Arc) (i : ℤ) (hx : 0 < x) :
    ∀ᶠ v in atTop,
    (f.shot a (layer K w a i x + layer K w a i x) v).loss =
      f.factor * T a i (2*x) := by
  simp_rw [layer_double hx]
  exact h.loss le_rfl i (by positivity)

private theorem double (a : Arc) (i : ℤ) (hx : 0 < x) (he : 0 ≤ e) :
    2 * T a i x ≤ T a i (2*x) + 16*e := by
  apply (eventually_const (f := (atTop : Filter ℝ))).mp
  have hb : Bandwise K w a (layer K w a i x) := .base le_rfl hx
  filter_upwards [h.peel hb hb,h.loss (le_refl a) i hx,h.loss_twice a i hx]
    with v hv hl hm
  have hq := hv.bound
  rw [hl,hm] at hq
  apply (mul_le_mul_iff_right₀ h.light).mp
  linarith only [hq,mul_nonneg h.light.le he]

variable (s : S.Laws) (hp : w.p ∈ S.m.retained)
include s hp

private theorem lip (g : Ahead w a i j x y) (he : 0 ≤ e) :
    T a i x ≤ T a j y + 16*e ∧
    T a j y ≤ T a i x + ((y-x)*a.len) * 1 + 16*e := by
  have hx := g.pos
  have hy := hx.trans_le g.le
  have hf : Bandwise K w a (layer K w a i x) := .base le_rfl hx
  have hg : Bandwise K w a (layer K w a j y) := .base le_rfl hy
  apply (eventually_const (f := (atTop : Filter ℝ))).mp
  filter_upwards [h.crop hf hg (g.nests s C hp),h.quality hf,h.quality hg,
    h.loss (le_refl a) i hx,h.loss (le_refl a) j hy] with v hv hf hg hl hm
  have hlower := hv.loss_lower
  have hupper := hv.loss_upper
  rw [hg.rank,hf.rank,layer_mass hy,layer_mass hx,hl,hm] at hupper
  rw [hl,hm] at hlower
  constructor <;> apply (mul_le_mul_iff_right₀ h.light).mp <;>
    linarith only [hupper,hlower,mul_nonneg h.light.le he]

private theorem step (c : S.Cancel) (g : Ahead w a i j x y) :
    T a i (2*x) - 2 * T a i x ≤ T a j (2*y) - 2 * T a j y + 16*e := by
  have hx := g.pos
  have hy := hx.trans_le g.le
  have hf : Bandwise K w a (layer K w a i x) := .base le_rfl hx
  have hg : Bandwise K w a (layer K w a j y) := .base le_rfl hy
  have hn (H : Profile K.G) :=
    (c.nests_add C hp H).mpr (g.nests s C hp)
  apply (eventually_const (f := (atTop : Filter ℝ))).mp
  filter_upwards [h.peel hf hf,h.peel hg hg,h.peel hf hg,h.peel hg hf,
    h.crop (hf.add hf) (hg.add hf) (hn _),h.crop (hf.add hg) (hg.add hg) (hn _),
    h.loss (le_refl a) i hx,h.loss (le_refl a) j hy,
    h.loss_twice a i hx,h.loss_twice a j hy]
    with v pf pg pfg pgf c₁ c₂ lf lg tf tg
  rw [add_comm (layer K w a j y)] at pgf c₁
  have hd := Snap.dominance pf pg pfg pgf c₁ c₂
  rw [lf,lg,tf,tg] at hd
  apply (mul_le_mul_iff_right₀ h.light).mp
  linarith only [hd]

private theorem split {b c : Arc} (k : SplitArc a b c) (i : ℤ) (hx : 0 < x) :
    T a i x = T b i x + T c i x := by
  have ha : Bandwise K w a (layer K w a i x) := .base le_rfl hx
  have hb : Bandwise K w a (layer K w b i x) := .base k.smaller_left hx
  have hc : Bandwise K w a (layer K w c i x) := .base k.smaller_right hx
  have hl {d} (h : d ≤ a) : (layer K w d i x).toFun ≤ᵐ[K.κ] (layer K w a i x) :=
    Eventually.of_forall (layer_le hx h)

  apply (eventually_const (f := (atTop : Filter ℝ))).mp
  filter_upwards [h.quality ha,h.quality hb,h.quality hc,h.loss (le_refl a) i hx,
    h.loss k.smaller_left i hx,h.loss k.smaller_right i hx,
    h.crop hb ha (s.nests_mono C hp (hl k.smaller_left)),
    h.crop hc ha (s.nests_mono C hp (hl k.smaller_right)),
    h.mono (hl k.smaller_left),h.mono (hl k.smaller_right),
    k.aper_disjoint (i := i) (x := x) s C hp] with v qa qb qc la lb lc cb cc mb mc hd
  apply mul_left_cancel₀ h.light.ne'
  rw [mul_add,←la,←lb,←lc]
  refine Snap.split qa.good qb.good qc.good mb mc cb.tag cc.tag hd ?_ ?_
  · rw [qa.rank,qb.rank,qc.rank,layer_mass hx,layer_mass hx,layer_mass hx,k.add_len]
    ring
  · rw [qa.amount,qb.amount,qc.amount,layer_mass hx,layer_mass hx,layer_mass hx,k.add_len]
    ring

theorem forecast (c : S.Cancel) (he : 0 ≤ e) : Forecast w T 1 (16*e) where
  floor a i _ hx := (h.bounds a i hx).1
  bound a i _ hx := by simpa using (h.bounds a i hx).2
  split g i _ hx := h.split s hp g i hx
  double a i _ hx := h.double a i hx he
  rises g := (h.lip s hp g he).1
  lip g := (h.lip s hp g he).2
  step g := h.step s hp c g

end Runs
end Film
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
