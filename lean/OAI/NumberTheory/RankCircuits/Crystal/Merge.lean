module
public import OAI.NumberTheory.RankCircuits.Crystal.Basin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

variable {r} {P Q : Pt}

lemma Deep.small (h : r.Deep P) : ρ P < 1 := r.in_disk h.wet

lemma Deep.transfer (h : r.Deep (P-Q)) (hp : ρ P = 1) : ρ Q = 1 := by
  mist only [hp,h.small]

lemma Deep.xy (h : r.Deep (P-Q)) (hp : ρ P = 1) :
    r.p.Same 1 (E.T.x P) (E.T.x Q) ∧ r.p.Same 1 (E.T.y P) (E.T.y Q) := by
  have d := E.xy_dist _ hp (h.transfer hp)
  unfold Deep at h
  misty [d,h,r.small]

lemma Deep.neg (h : r.Deep P) : r.Deep (-P) := by simpa [Deep]
lemma Deep.add (h : r.Deep P) (k : r.Deep Q) : r.Deep (P+Q) := by
  mist only [h,k] unfold [Deep]
lemma Deep.sub (h : r.Deep P) (k : r.Deep Q) : r.Deep (P-Q) := by
  mist only [h,k] unfold [Deep]

lemma chord' (hp : ρ P = 1) (hq : ρ Q = 1) (hs : ρ (P+Q) = 1) :
    Chord E.a (E.T.x P) (E.T.y P) (E.T.x Q) (E.T.y Q)
      (E.T.x (P+Q)) (E.T.y (P+Q)) (E.T.slope P Q) :=
  E.chord (r.dry_ne hp) (r.dry_ne hq) (r.dry_ne hs)

variable {I : Type*} {S : Series r.p I ℕ} {d e n : ℕ}

open Series

/-- Bézout identity for chord denominators. -/
lemma cables {x y u w m : I → ℂ}
    (on : ∀ t, On E.a E.b (x t) (y t))
    (slope : ∀ t, Slope E.a (x t) (y t) (u t) (w t) (m t))
    (hx : S.At d x) (hy : S.At d y) (hu : S.At d u) (hm : S.At d m) :
    ∃ a b, S.At (3*d) a ∧ S.At (3*d) b ∧
      ∀ t, a t * (x t-u t) + b t * (y t+w t) = 1 := by
  obtain ⟨f,g,_⟩ := r.corrections hx hy
  rw [show 3*d=2*d+d by omega]
  refine ⟨_,_, (f.mul ((hx.add hx).add hu)).sub (g.mul hm),
    (f.mul hm).sub (g.inflate (by omega)), fun t => ?_⟩
  simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
  have h := r.bezout (x t) (y t)
  rw [err,← on t,sub_self,mul_zero,add_zero] at h
  linear_combination h + r.cx (x t) * (slope t).dual - r.cy (x t) (y t) * (slope t).slope

/-- Invert chord via two coefficients. -/
lemma tow {x y u w m a b : I → ℂ}
    (slope : ∀ t, Slope E.a (x t) (y t) (u t) (w t) (m t))
    (hx : (S.soft n).At d x) (hy : (S.soft n).At d y)
    (hu : (S.soft n).At d u) (hw : (S.soft n).At d w)
    (ha : (S.soft n).At e a) (hb : (S.soft n).At e b)
    (unit : ∀ t, r.p.Same 1 (a t * (x t-u t) + b t * (y t+w t)) 1) :
    (S.soft n).At (n*(e+d)+(e+(d+d))) m := by
  have D := (ha.mul (hx.sub hu)).add (hb.mul (hy.add hw))
  have N := (ha.mul ((hy.sub hw).inflate (le_add_self (a:=d) (b:=d)))).add
    (hb.mul ((((hx.mul hx).add (hx.mul hu)).add (hu.mul hu)).add
      (Series.at_c (a:=(E.a:ℂ)) (by misty []))))
  refine ((inv_one D unit).mul N).congr fun t => ?_
  simp only [Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,Pi.add_apply]
  rw [eq_inv_mul_iff_mul_eq₀ ((unit t).tight r.p.t1 (by decide)).ne]
  linear_combination a t * (slope t).slope + b t * (slope t).dual

structure Seen (r : Rain J) (S : Series r.p I ℕ) (d : ℕ) (p : I → Pt) : Prop where
  x : S.At d (fun t => E.T.x (p t))
  y : S.At d (fun t => E.T.y (p t))

variable {p q a b : I → Pt}

lemma Seen.neg (h : r.Seen S d p) : r.Seen S d (fun t => -p t) :=
  ⟨h.x.congr (fun _ => E.T.x_neg _), h.y.neg.congr (fun _ => E.T.y_neg _)⟩

lemma merge
    (ha : ∀ t, ρ (a t) = 1) (hb : ∀ t, ρ (b t) = 1)
    (hs : ∀ t, ρ (a t + b t) = 1)
    (dp : ∀ t, r.Deep (a t - p t)) (dq : ∀ t, r.Deep (b t - q t))
    (hp : r.Seen (S.soft n) d p) (hq : r.Seen (S.soft n) d q)
    (hn : 1 ≤ n)
    (seed : (S.soft 1).At d (fun t => E.T.slope (a t) (b t))) :
    (S.soft n).At ((4*n+5)*d) (fun t => E.T.slope (p t) (q t)) := by
  have dry (t) : ρ (p t + q t) = 1 := by
    refine Deep.transfer ?_ (hs t)
    rw [add_sub_add_comm]
    exact (dp t).add (dq t)
  have xp t := (dp t).xy (ha t)
  have xq t := (dq t).xy (hb t)
  obtain ⟨f,g,hf,hg,eq⟩ := cables
    (fun t => E.on (r.dry_ne (ha t)))
    (fun t => (chord' (ha t) (hb t) (hs t)).toSlope)
    ((hp.x.haze hn).near (fun t => (xp t).1))
    ((hp.y.haze hn).near (fun t => (xp t).2))
    ((hq.x.haze hn).near (fun t => (xq t).1)) seed
  have bf := hf.valid
  have bg := hg.valid
  obtain ⟨_,f₀,ef⟩ := hf
  obtain ⟨_,g₀,eg⟩ := hg
  rw [show (4*n+5)*d = n*(3*d+d)+(3*d+(d+d)) by ring]
  refine tow (fun t => (chord' ((dp t).transfer (ha t))
    ((dq t).transfer (hb t)) (dry t)).toSlope)
    hp.x hp.y hq.x hq.y f₀.soft g₀.soft ?_
  intro t
  conv => rhs; rw [← eq t]
  exact ((ef t).symm.prod ((xp t).1.sub (xq t).1).symm (bf t)
      ((hp.x.valid t).sub (hq.x.valid t))).add
    ((eg t).symm.prod ((xp t).2.add (xq t).2).symm (bg t)
      ((hp.y.valid t).add (hq.y.valid t)))

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
