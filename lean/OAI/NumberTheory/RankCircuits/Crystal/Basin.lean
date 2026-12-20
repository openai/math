module
public import OAI.NumberTheory.RankCircuits.Crystal.Stars
public import OAI.NumberTheory.RankCircuits.Crystal.Algebra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

/-!
Division-free Newton coefficients.
-/

local notation "α" => (E.a:ℂ)
local notation "β" => (E.b:ℂ)

def err (_ : Rain J) (x y : ℂ) := x^3 + α*x + β - y^2
def aux (_ : Rain J) (x : ℂ) := (-2*α)*x + 3*β
def Δ (_ : Rain J) := 4*α^3 + 27*β^2

def cx (x : ℂ) := r.Δ⁻¹ * (4*α^2 - 3*r.aux x*x)
def ce (x : ℂ) := (r.Δ⁻¹*9) * r.aux x
def cy (x y : ℂ) := (- (2:ℂ)⁻¹) * r.ce x * y

lemma unit_delta : v r.Δ = 1 := by
  have h := r.unit_disc
  rw [discriminant_cast,show (16:ℂ) = 2^4 by norm_num] at h
  unfold Δ
  mist only [r.unit_two,h]

lemma bezout (x y) :
    r.cx x * (3*x^2 + α) - r.cy x y * (2*y) + r.ce x * r.err x y = 1 := by
  have h : r.Δ ≠ 0 := (r.p.teq.mpr r.unit_delta).ne
  unfold cx cy ce err aux
  linear_combination (norm:= (unfold Δ; ring)) inv_mul_cancel₀ h

variable {X : Type*} {S : Series r.p X ℕ} {d : ℕ} {x y : X → ℂ}

lemma at_err (hx : S.At d x) (hy : S.At d y) :
    S.At (6*d) (fun t => r.err (x t) (y t)) := by
  have ha : r.p.B 0 α := by misty []
  have hb : r.p.B 0 β := by misty []
  exact ((((hx.pow 3).plus (hx.smul ha)).plus (S.constAt hb)).minus
    (hy.pow 2)).inflate (by simp; omega)

lemma corrections (hx : S.At d x) (hy : S.At d y) :
    S.At (2*d) (fun t => r.cx (x t)) ∧
    S.At (2*d) (fun t => r.cy (x t) (y t)) ∧
    S.At d (fun t => r.ce (x t)) := by
  have hu : S.At d (fun t => r.aux (x t)) := by
    apply (hx.smul (a:= -2*α) (by misty [])).add (Series.at_c (a:=3*β) (by misty []))
  have he : S.At d (fun t => r.ce (x t)) :=
    hu.smul (a:=r.Δ⁻¹*9) (by misty [r.unit_delta])
  rw [two_mul]
  exact ⟨((Series.at_c (a:=4*α^2) (by misty [])).sub
      ((hu.smul (a:=3) (by misty [])).mul hx)).smul
        (a:=r.Δ⁻¹) (by misty [r.unit_delta]),
    (he.smul (a:= - (2:ℂ)⁻¹) (by misty [r.unit_two])).mul hy, he⟩

def sx (x y) := x - r.cx x * r.err x y
def sy (x y) := y - r.cy x y * r.err x y

lemma update (x y) :
    r.err (r.sx x y) (r.sy x y) =
      (r.ce x + (3*x - r.cx x * r.err x y) * (r.cx x)^2 -
        (r.cy x y)^2) * (r.err x y)^2 := by
  unfold sx sy
  rw [err]
  have eq : r.err x y = x^3+α*x+β-y^2 := rfl
  linear_combination (-r.err x y) * r.bezout x y - eq

lemma step {i} (hx : S.At d x) (hy : S.At d y)
    (he : ∀ t, r.p.B i (r.err (x t) (y t))) :
    ∃ x' y', S.At (8*d) x' ∧ S.At (8*d) y' ∧
      (∀ t, r.p.B (2*i) (r.err (x' t) (y' t))) ∧
      (∀ t, r.p.Same i (x' t) (x t)) ∧ (∀ t, r.p.Same i (y' t) (y t)) := by
  obtain ⟨hx',hy',he'⟩ := r.corrections hx hy
  have h := r.at_err hx hy
  rw [show 8*d = 2*d + 6*d by omega]
  refine ⟨fun t => r.sx (x t) (y t), fun t => r.sy (x t) (y t),
    (hx.inflate (by omega)).sub (hx'.mul h),
    (hy.inflate (by omega)).sub (hy'.mul h), fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [update,mul_comm 2 i]
    exact Fog.B.lmul (by misty [hx.valid t,h.valid t,hx'.valid t,hy'.valid t,he'.valid t])
      ((he t).pow 2)
  · beta_reduce
    rw [Fog.Same,sx,sub_right_comm,sub_self,zero_sub]
    exact ((hx'.valid t).lmul (he t)).neg
  · beta_reduce
    rw [Fog.Same,sy,sub_right_comm,sub_self,zero_sub]
    exact ((hy'.valid t).lmul (he t)).neg

lemma root {x y i} (h : r.p.B (i+i) (r.err x y)) :
    ∃ P, P ≠ 0 ∧ E.T.x P = x ∧ r.p.Same i (E.T.y P) y := by
  obtain ⟨P,hp,rfl⟩ := E.T.x_surj x
  have e : r.err (E.T.x P) y =
      -((E.T.y P - y) * (-E.T.y P - y)) := by
    rw [err,← E.on hp]; ring
  rw [Fog.B,e,r.p.v.map_neg,map_mul,r.p.r_add] at h
  by_cases hp' : r.p.Same i (E.T.y P) y
  · exact ⟨P,hp,rfl,hp'⟩
  refine ⟨-P,neg_ne_zero.mpr hp,Theta.x_neg ..,?_⟩
  rw [Theta.y_neg]
  mist only [hp',h,r.p.rpos i] unfold [Fog.Same,Fog.B]

lemma seed_err {A : Pt} {x y} (h : ρ A = 1)
    (hx : r.p.Same 16 (E.T.x A) x) (hy : r.p.Same 16 (E.T.y A) y) :
    r.p.B 16 (r.err x y) := by
  have ea := E.xy_int _ h
  have bx : r.p.B 0 x := by misty [hx,ea,r.small]
  have by' : r.p.B 0 y := by misty [hy,ea,r.small]
  have ss := (((hx.pow (r.p.ble.mpr ea.1) bx 3).add
    ((show r.p.B 0 α by misty []).same hx)).add (.refl β)).sub
      (hy.pow (r.p.ble.mpr ea.2) by' 2)
  rw [← E.on (r.dry_ne h),sub_self] at ss
  simpa [Fog.Same,err] using ss.symm

lemma dyadic {n : ℕ} (hn : 16 ≤ n) : ∃ k : ℕ, n ≤ 8*2^k ∧ 2^k ≤ n := by
  refine ⟨n.log2, ?_, Nat.log2_self_le (by omega)⟩
  have u : n < 2^(n.log2+1) := (Nat.log2_lt (by omega)).mp (by omega)
  rw [pow_succ] at u; omega

/-- Given points whose integral coordinates are represented to ε¹⁶,
get exact nearby points whose coordinates are represented to εⁿ. -/
theorem basin {n : ℕ} (hn : 16 ≤ n) {A : X → Pt}
    (ha : ∀ t, ρ (A t) = 1)
    (hx : (S.soft 16).At d (fun t => E.T.x (A t)))
    (hy : (S.soft 16).At d (fun t => E.T.y (A t))) :
    ∃ P : X → Pt, (∀ t, r.Deep (A t - P t)) ∧
      (S.soft n).At (n^3*d) (fun t => E.T.x (P t)) ∧
      (S.soft n).At (n^3*d) (fun t => E.T.y (P t)) := by
  have iterate (i : ℕ) : ∃ x y,
      S.At (8^i*d) x ∧ S.At (8^i*d) y ∧
      (∀ t, r.p.B (2^i*16) (r.err (x t) (y t))) ∧
      (∀ t, r.p.Same 16 (E.T.x (A t)) (x t)) ∧
      (∀ t, r.p.Same 16 (E.T.y (A t)) (y t)) := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero,one_mul,one_mul]
      obtain ⟨_,xx,x⟩ := hx
      obtain ⟨_,yy,y⟩ := hy
      exact ⟨_,_,xx,yy,fun t => r.seed_err (ha t) (x t) (y t),x,y⟩
    | succ i ih =>
      obtain ⟨_,_,x,y,he,s,t⟩ := ih
      obtain ⟨_,_,x',y',he',s',t'⟩ := r.step x y he
      have h : (16:ℤ) ≤ 2^i*16 := by
        have : (0:ℤ) < 2^i := by positivity
        omega
      rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
      exact ⟨_,_,x',y',he',fun j => (s j).trans ((s' j).symm.mono h),
        fun j => (t j).trans ((t' j).symm.mono h)⟩
  obtain ⟨i,lo,hi⟩ := dyadic hn
  obtain ⟨x,y,xx,yy,he,s,t⟩ := iterate i
  have h : (n:ℤ) + n ≤ 2^i*16 := by
    exact_mod_cast show n+n ≤ _ from by omega
  choose P p px py using fun j => r.root ((he j).mono h)
  have cost : 8^i*d ≤ n^3*d := by
    rw [show (8:ℕ)=2^3 by decide, pow_right_comm]
    gcongr
  refine ⟨P,fun j => ?_, ((xx.congr px).inflate cost).soft,
    ⟨_,yy.inflate cost,py⟩⟩
  have d : ρ (P j) = 1 := (E.rho_eq_one ..).mpr
    ⟨p j, by rw [px]; exact r.p.ble.mp (xx.valid j)⟩
  have ex := s j
  rw [← px] at ex
  have ey := (t j).trans ((py j).symm.mono (by omega))
  unfold Deep
  misty [E.xy_lower _ (ha j) d,r.unit_disc,ex,ey]

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
