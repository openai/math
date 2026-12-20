/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Tuneup
public import OAI.NumberTheory.RankCircuits.Collision.Tuning
public import OAI.NumberTheory.RankCircuits.Echo.Diagnostic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

open Square Square.Prism

namespace Zoom
variable {ε : ℝˢ}

section

variable {z : Zoom G ε} {u : V.Aut}

lemma play_gap {X' Y' Z'} (x : z.Plays u X X') (y : z.Plays u Y Y') (k : z.Plays u Z Z')
    (p : Audible Y' X') (q : Audible Z' X') {t : ℝ}
    (ct : Velo.UnitSeg t) :
    gap X Y Z (std t) / (G.res ε)^2 =ₐ[2] miss X' Y' Z' t := by
  have cs : 0 ≤ std t ∧ std t ≤ 1 := by standardize; exact ct
  have a : Audible (Y'.seg Z' (std t)) X' := by simpa using p.seg q cs
  have d := x.sq (y.seg k cs) a.symm
  rw [gap,Scale.res_std,miss,sub_div,sub_div,add_div]
  simp only [mul_div_assoc, ← div_pow]
  have sc {a b : G.R} (c : G.R) (m : c ≼ 1) (e : a =ₐ[2] b) : c*a =ₐ[2] c*b := by
    trop +ring only [m,e,c*(a-b)]
  have m := (HasSt.ofReal G t).bdd
  trop only [d, sc (1-G.ofReal t) (by trop) (x.sq y p.symm),
    sc _ m (x.sq k q.symm), sc (G.ofReal t * (1-G.ofReal t)) (by trop) (y.sq k (p.trans q.symm))]

lemma play_duo {X' Y' Z' T' t err}
    (r : Resonant t err X' Y' Z' T')
    (x : z.Plays u X X') (y : z.Plays u Y Y') (k : z.Plays u Z Z') (w : z.Plays u T T')
    (p : Audible Y' X') (q : Audible Z' X')
    (ct : Velo.UnitSeg t) (e : 0 ≤ err) :
    (gap X Y Z (std t) / (G.res ε)^2).val =ₐ[2] 0 ∧
    ((Y.seg Z (std t)).nd (X+T) / G.res ε).val ≤ₐ[2] std err := by
  have cs : 0 ≤ std t ∧ std t ≤ 1 := by standardize; exact ct
  have b := (play_gap x y k p q ct).trans r.gap
  shadow_part G.R at e
  have a := ((y.seg k cs).nd (x.add w)).le.trans (Flag.unsquare_ale r.bleed e)
  constructor
  · rtrop only [b]
  rtrop only [a]

lemma play_trace {X' Y'} (x : z.Plays u X X') (y : z.Plays u Y Y')
    (h : X'.ntr =ₐ[2] Y'.ntr) :
    ((X.ntr - Y.ntr) / G.res ε).val =ₐ[2] 0 := by
  rw [sub_div]; rtrop only [x.tr,y.tr,h]

lemma play_tail {X' Y' d} (x : z.Plays u X X') (y : z.Plays u Y Y')
    (h : X'.Nudged Y' (std d)) :
    (X.ntail Y (-G.res (ε * std d)) / G.res ε).val =ₐ[2] 0 := by
  rw [Scale.res_mul z.2.1 (by trop), ← mul_neg]
  rtrop only [x.ntail y (-G.res (std d)),tail_zero (by trop) h]

end

variable {s : Station} {z : Zoom s.G ε} {r : Aperture} {e : Side s}

lemma play_test {t : Slot} {X' Y' B' O' T' fee}
    {u : (s.X t).Aut} {v : (r.chamber s).Aut} {base temp}
    (p : Solo fee X' Y' B' O' T')
    {d : ℝ} (de : e.d = ε * std d)
    (budget : fee.val ≤ₐ[2] std d * (r.w / (t.t*r.p.log)))
    (a : Audible Y' X') (n : Flag.Nudged T' B' (std d))
    (x : z.Plays u (e.base t) X') (y : z.Plays u (e.vote t) Y')
    (b : z.Plays v base B') (o : z.Plays v (e.castVote r t) O') (k : z.Plays v temp T') :
    e.Test 2 ε r t base temp := by
  rw [Side.Test,Side.ρ,de,mul_div_cancel_left₀ _ z.1.ne']
  refine ⟨play_trace y x p.in_tr, play_trace k b p.temp_tr, ?_,
    play_tail b k n.symm, play_tail k b n, ?_⟩
  · apply AlmostLE.trans _ budget
    rtrop only [(o.nowe k).le.trans p.owing]
  rw [sub_div,← div_pow,← div_pow]
  rtrop only [x.sq y a.symm, b.sq k (audible n.symm),p.level]

lemma play_tests {u v : Slot} {l h : Side s} {P Q : Phrase} {η : ℝ}
    {w : (r.chamber s).Aut} {base low high suffix X Y Z T}
    (p : Resonant (chord P Q) (η*min P.D Q.D) X Y Z T)
    (dl : l.d = ε * std P.D) (dh : h.d = ε * std Q.D) (nn : 0 ≤ η)
    (a : l.Test 2 ε r u base low) (b : h.Test 2 ε r v base high)
    (m : Audible Y X) (n : Audible Z X)
    (x : z.Plays w base X) (y : z.Plays w low Y)
    (k : z.Plays w high Z) (t : z.Plays w suffix T) :
    Tests l h 2 ε (std η) r u v base low high suffix := by
  refine ⟨a,b,?_⟩
  rw [mix,dl,dh,← mul_add,mul_div_mul_left _ _ z.1.ne']
  have ratio : std P.D / (std P.D + std Q.D) = std (chord P Q) := by standardize; rfl
  have level : std η * min (ε * std P.D) (ε * std Q.D) / ε = std (η * min P.D Q.D) := by
    rw [← mul_min_of_nonneg _ _ z.1.le, mul_left_comm,mul_div_cancel_left₀ _ z.1.ne']
    standardize; rfl
  rw [ratio,level]
  exact play_duo p x y k t m n (chord_ok P Q)
    (mul_nonneg nn (le_min P.pos.le Q.pos.le))

end Zoom
end OAI.NumberTheory.RankCircuits.Collision
