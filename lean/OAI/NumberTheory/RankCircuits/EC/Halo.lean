module
public import OAI.NumberTheory.RankCircuits.EC.Ratio

/-!
# Halo: normalized gate

Gate `halo x b y` for x ∈ Grid n, translated by b and label n•y.
Normalized at x=0, Galois-equivariant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC

namespace Theta

variable (T : Theta) {n : ℕ}

def beam (x b z : Z) : ℂ :=
  (T.psi (z+b) x / T.psi b x) / (T.sigma (z+b) / T.sigma b)

def halo (x : Grid n) (b y : Pt) : ℂ :=
  T.beam x.up b.up (n • y.up)

end Theta

namespace Model

variable (E : Model) {g : ℂ ≃+* ℂ}

/-- Galois transport charge, trivial on periods in second argument. -/
def flux (g) : Bichar (E.Match g) ℂ where
  toFun z x := E.polar g z x *
    (g (phase (E.first z) (E.first x)) / phase (E.second z) (E.second x))
  nz _ _ := by simp
  left x y z := by simp only [map_add,Bichar.add_left,map_mul]; ring
  right x y z := by simp only [map_add,Bichar.add_right,map_mul]; ring

lemma flux_def (z x : E.Match g) :
    E.flux g z x = E.cross z x *
      (g (phase (E.first z) (E.first x)) / phase (E.second z) (E.second x)) := rfl

lemma flux_period (z : E.Match g) {x} (hx : E.point x = 0) :
    E.flux g z x = 1 := by
  rw [flux_def,E.cross_period z hx,phase_swap,phase_swap (E.second x),map_inv₀]
  mon_eq

lemma psi_ratio (z x : E.Match g) :
    g (E.T.psi (E.first z) (E.first x)) =
      E.ratio z * E.ratio x * E.flux g z x * E.T.psi (E.second z) (E.second x) := by
  rw [Theta.psi,Theta.psi,map_mul,add_comm (E.first x),add_comm (E.second x),
    ←map_add,←map_add,sigma_ratio,flux_def,cross]
  mon_eq

private lemma cancel
    (r s t u v a b c d : ℂ)
    (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) :
    (r*s*(u*v)*a / (t*s*v*b)) / ((r*c) / (t*d)) =
      u * ((a/b)/(c/d)) := by
  rw [show r*s*(u*v)*a = (r*(s*v))*(u*a) by ring, mul_assoc t s,
    mul_div_mul_comm,mul_div_mul_right _ _ (mul_ne_zero hs hv),
    mul_div_mul_comm r c,mul_div_mul_left _ _ (div_ne_zero hr ht)]
  ring

lemma beam_ratio (x b z : E.Match g) :
    g (E.T.beam (E.first x) (E.first b) (E.first z)) =
      E.flux g z x * E.T.beam (E.second x) (E.second b) (E.second z) := by
  simp only [Theta.beam,←map_add,map_div₀,psi_ratio,sigma_ratio,Bichar.add_left]
  exact cancel _ _ _ _ _ _ _ _ _ (E.ratio_ne _) (E.ratio_ne _) (E.ratio_ne _) (Bichar.ne_zero _ _ _)

variable {n : ℕ}

lemma auto_beam {x b y x' b' y' : Z} (mem : pr x ∈ grid n)
    (hx : E.auto g (pr x) = pr x')
    (hb : E.auto g (pr b) = pr b')
    (hy : E.auto g (pr y) = pr y') :
    g (E.T.beam x b (n • y)) = E.T.beam x' b' (n • y') := by
  let X : E.Match g := ⟨(x,x'),hx⟩
  let B : E.Match g := ⟨(b,b'),hb⟩
  let Y : E.Match g := ⟨(y,y'),hy⟩
  have h := E.beam_ratio X B (n • Y)
  rw [map_nsmul E.first,map_nsmul E.second,Bichar.nsmul_left,←Bichar.nsmul_right,
    E.flux_period _ (by rw [map_nsmul]; exact mem), one_mul] at h
  exact h

lemma auto_halo {x x' : Grid n} (hx : E.auto g x = (x' : Pt)) (b y) :
    g (E.T.halo x b y) = E.T.halo x' (E.auto g b) (E.auto g y) :=
  E.auto_beam x.up_mem (by simpa) (by simp) (by simp)

end Model

namespace Theta

variable (T : Theta)

lemma beam_label_shift {l} (hl : pr l = 0) (x b z) :
    T.beam x b (z+l) = phase l x ^ 2 * T.beam x b z := by
  unfold beam
  rw [add_comm z l,add_assoc,T.psi_period_left hl,T.sigma_period hl]
  mon_eq

lemma beam_base_shift {l} (hl : pr l = 0) (x b z) :
    T.beam x (l+b) z = T.beam x b z := by
  unfold beam
  rw [add_left_comm z l,T.psi_period_left hl,T.psi_period_left hl,
    T.sigma_period hl,T.sigma_period hl]
  rw [mul_div_mul_right _ _ (pow_ne_zero _ (Bichar.ne_zero _ _ _)),mul_div_mul_comm,
    mul_div_mul_comm (mult _ _) (T.sigma _),
    mul_div_mul_left _ _ (div_ne_zero (mult_ne _ _) (mult_ne _ _))]

lemma beam_x_shift {l} (hl : pr l = 0) (x b z) :
    T.beam (l+x) b z = T.beam x b z := by
  unfold beam
  rw [T.psi_period hl,T.psi_period hl,mul_div_mul_left _ _ (mult_ne _ _)]

variable {n : ℕ}

lemma halo_eq {x : Grid n} {u : Z} (hx : pr u = x.val) (b y : Z) :
    T.halo x (pr b) (pr y) = T.beam u b (n • y) := by
  let l := (pr y).up - y
  have hl : pr l = 0 := by simp [l]
  unfold halo
  rw [← sub_add_cancel x.up u, T.beam_x_shift (by simp [hx]),
    ← sub_add_cancel (pr b).up b, T.beam_base_shift (by simp),
    show (pr y).up = y+l by simp [l], smul_add, T.beam_label_shift (by simp [hl]),
    phase.nsmul_left, ← phase.nsmul_right, phase_sq_period hl (by rw [map_nsmul,hx]; exact x.prop),
    one_mul]

lemma halo_add_grid (x : Grid n) (b y) (t : Grid n) :
    T.halo x b (y+t.val) = Grid.chi n x t * T.halo x b y := by
  obtain ⟨b,rfl⟩ := pr_surjective b
  obtain ⟨y,rfl⟩ := pr_surjective y
  rw [←t.pr_up, ← map_add, T.halo_eq x.pr_up, T.halo_eq x.pr_up,
    smul_add, T.beam_label_shift (by rw [map_nsmul,t.pr_up]; exact t.prop),
    Grid.chi_def, phase.nsmul_left, pow_mul]

lemma halo_zero (x : Grid n) {b} (hb : b ≠ 0) (hx : x.val + b ≠ 0) :
    T.halo x b 0 = 1 := by
  obtain ⟨b,rfl⟩ := pr_surjective b
  rw [←map_zero pr,T.halo_eq x.pr_up,smul_zero,beam,zero_add,
    div_self (by simpa),div_self (by simpa),div_one]

lemma zero_halo {b y} (hb : b ≠ 0) (hy : n • y + b ≠ 0) :
    T.halo (0 : Grid n) b y = 1 := by
  obtain ⟨b,rfl⟩ := pr_surjective b
  obtain ⟨y,rfl⟩ := pr_surjective y
  rw [T.halo_eq (u:=0) (by simp),beam,psi_zero_right,psi_zero_right,
    div_self (div_ne_zero (by simpa) (by simpa))]

lemma beam_swap (x b z) :
    T.beam x b z = T.beam z b x * phase z x ^ 2 := by
  simp only [beam,psi,Bichar.add_left]
  rw [add_left_comm x z,phase_swap x z]
  mon_eq

def ray (n : ℕ) (x b y : Z) : ℂ :=
  T.psi (x+b) (n • y) / (T.sigma (x+b) / T.sigma b) * phase (-(n • x)) y ^ 2

lemma halo_ray {x : Grid n} {u : Z} (hx : pr u = x.val) (b y : Z) :
    T.halo x (pr b) (pr y) = T.ray n u b y / T.psi b (n • y) := by
  rw [T.halo_eq hx,beam_swap,beam,ray,phase_swap (n • y) u,phase.neg_left,
    phase.nsmul_left,phase.nsmul_right]
  ring

lemma ray_sec {x} (hx : pr x ∈ grid n) (b) :
    T.Sec ((n:ℤ)^2) (n • b) (T.ray n x b) := by
  have e : pr (-(n • x)) = 0 := by rw [map_neg,map_nsmul, mem_grid.mp hx, neg_zero]
  exact ((((T.sec_psi _).pull_nat n).div_const _).mul (T.sec_phase_sq e)).adjust
    (by simp) (by rw [smul_add]; abel)

end Theta
end OAI.NumberTheory.RankCircuits.EC
