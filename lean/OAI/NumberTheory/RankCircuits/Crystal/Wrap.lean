module
public import OAI.NumberTheory.RankCircuits.Crystal.Beacon

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet
local notation "G" => Grid J.d

/-- Unit-valued section quotient of twist y on the grid. -/
structure Wrap (d : ℕ) (y : Pt) (f : G → ℂ) : Prop where
  unit : ∀ t, r.p.Tight 0 (f t)
  witness : ∃ u z D N, pr u = y ∧ E.T.Sec d z D ∧ E.T.Sec d (J.d • u + z) N ∧
    ∀ t : G, ∀ x, pr x = t.val → r.p.Tight 0 (D x) ∧ N x = D x * f t

variable {r} {f g : Grid J.d → ℂ} {d e i : ℕ} {y w : Pt}

namespace Wrap

lemma ne (h : r.Wrap d y f) (t) : f t ≠ 0 := (h.unit t).ne

lemma mul (h : r.Wrap d y f) (k : r.Wrap e w g) :
    r.Wrap (d+e) (y+w) (fun t => f t * g t) := by
  obtain ⟨u,z,D,N,u',D',N',h'⟩ := h.witness
  obtain ⟨s,a,T,M,s',T',M',k'⟩ := k.witness
  refine ⟨fun t => (h.unit t).mul₀ (k.unit t),
    u+s, z+a, _,_, by rw [map_add,u',s'],
    (D'.mul T').adjust (by simp) rfl,
    (N'.mul M').adjust (by simp) (by rw [smul_add]; abel),
    fun t x e => ⟨(h' t x e).1.mul₀ (k' t x e).1, ?_⟩⟩
  rw [(h' t x e).2,(k' t x e).2]
  ring

lemma inv (h : r.Wrap d y f) :
    r.Wrap d (-y) (fun t => (f t)⁻¹) := by
  obtain ⟨u,z,D,N,u',D',N',h'⟩ := h.witness
  refine ⟨fun t => (h.unit t).inv, -u, _, _,_, by rw [map_neg,u'], N',
    D'.adjust rfl (by rw [smul_neg];abel), fun t x e => ?_⟩
  rw [(h' t x e).2]
  exact ⟨(h' t x e).1.mul₀ (h.unit t),by simp [h.ne t]⟩

lemma div (h : r.Wrap d y f) (k : r.Wrap e w g) :
    r.Wrap (d+e) (y-w) (fun t => f t / g t) := by
  simpa [div_eq_mul_inv,sub_eq_add_neg] using h.mul k.inv

lemma const {c} (h : r.p.Tight 0 c) :
    r.Wrap 0 0 (fun _ => c) :=
  ⟨fun _ => h, 0,0,_,_, map_zero _, E.T.sec_const 1,
   (E.T.sec_const c).adjust rfl (by simp), fun _ _ _ => ⟨r.p.t1, (one_mul _).symm⟩⟩

lemma pow (h : r.Wrap d y f) (m : ℕ) :
    r.Wrap (m*d) (m • y) (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using const r.p.t1
  | succ m ih => simpa only [Nat.succ_mul,succ_nsmul,pow_succ] using ih.mul h

lemma pull (h : r.Wrap d y f) (k : ℤ) :
    r.Wrap (k.natAbs^2*d) (k • y) (fun t => f (k • t)) := by
  obtain ⟨u,z,D,N,u',D',N',h'⟩ := h.witness
  refine ⟨fun _ => h.unit _, k • u,k • z,_,_, by rw [map_zsmul,u'],
    (D'.pull k).adjust (by simp) rfl,
    (N'.pull k).adjust (by simp) (by rw [smul_add,smul_comm k J.d]),
    fun t x e => h' (k • t) (k • x) (by simp [e])⟩

lemma align (h : r.Wrap d y f) {u : Z} (hu : pr u = y) :
    ∃ z D N, E.T.Sec d z D ∧ E.T.Sec d (J.d • u + z) N ∧
      ∀ t : G, ∀ x, pr x = t.val → r.p.Tight 0 (D x) ∧ N x = D x * f t := by
  obtain ⟨s,z,D,N,s',D',N',h'⟩ := h.witness
  refine ⟨_,_,_,D', N'.relabel (by simp [hu,s']),
    fun t x e => ⟨(h' t x e).1,?_⟩⟩
  rw [add_sub_add_right_eq_sub,← smul_sub, phase.nsmul_left,← phase.nsmul_right,
    phase_sq_period (by simp [hu,s']) (by rw [map_nsmul,e];exact t.property),
    mul_one]
  exact (h' t x e).2

lemma fr (h : r.Wrap d y f) (hy : y = 0) (n : ℕ) :
    (r.soft n).Fr (d+2) f := by
  have tiled : r.page.Tile d f := by
    refine ⟨fun t => (h.unit t).down, ?_⟩
    simpa using h.align (u:=0) (by simp [hy])
  exact ((tiled.fr (a:=r.pin) (i:=d+2) (by omega)).pull center_pull_crystal).soft

lemma wrap_chi (r : Rain J) (c : G) :
    r.Wrap 0 c.val (fun t => Grid.chi J.d t c) := by
  have e : pr (J.d • c.val.up) = 0 := by rw [map_nsmul,pr_up]; exact c.property
  refine ⟨fun t => r.p.teq.mpr (r.w.v_chi t c), c.val.up, _,_,_, pr_up _,
    E.T.sec_const 1, (E.T.sec_phase_sq e).adjust rfl (add_zero _).symm,
    fun t x hx => ⟨r.p.t1,?_⟩⟩
  rw [Grid.chi_eq hx (pr_up c.val), phase.nsmul_left,pow_mul,one_mul]

theorem split {m n : ℤ} {i j k : ℕ} {u : G → ℂ} (a b : r.page.Pole)
    (hf : r.Wrap d y f)
    (hg : r.Wrap e (m • y) g) (hu : r.Wrap k (n • y) u)
    (hi : 2*m^2*d+e+2 ≤ i) (hj : 2*n^2*d+k+2 ≤ j) :
    (stone a b).Fr (i,j)
      (fun t => f (m • t.1 + n • t.2) / (g t.1 * u t.2)) := by
  obtain ⟨l,z,D,N,rfl,dD,dN,h⟩ := hf.witness
  obtain ⟨s,D₁,N₁,d₁,n₁,h₁⟩ := hg.align (map_zsmul pr m l)
  obtain ⟨w',D₂,N₂,d₂,n₂,h₂⟩ := hu.align (map_zsmul pr n l)
  have bot := (quad_line (s:=r.page) dD m n).mul ((quad_left n₁).mul (quad_right n₂))
  have top := (quad_line (s:=r.page) dN m n).mul ((quad_left d₁).mul (quad_right d₂))
  have bf (t) := h _ _ (pr_lin (s:=r.page) m n t)
  have bg (t) := h₁ t _ (pr_up _)
  have bu (t) := h₂ t _ (pr_up _)
  suffices ((center a).tensor (center b)).Fr (i,j)
      (fun t => f (m • t.1 + n • t.2) / (g t.1 * u t.2)) from
    this.pull (stone_pull ..)

  have bd (t : r.page.GG) : r.p.Tight 0
      (D (r.page.lin m n t) * (N₁ t.1.val.up * N₂ t.2.val.up)) := by
    rw [(bg _).2,(bu _).2]
    exact (bf t).1.mul₀ (((bg _).1.mul₀ (hg.unit _)).mul₀
      ((bu _).1.mul₀ (hu.unit _)))
  refine quad_ratio bot bd ?_ (fun t => ((bd t).mul₀
      ((hf.unit (m • t.1 + n • t.2)).div ((hg.unit _).mul₀ (hu.unit _)))).down)
    (-m) n d (by ring) (by linarith only [hi]) (by linarith only [hj])
  refine (top.adjust rfl rfl rfl (by rw [smul_add,smul_comm m J.d]; abel)
    (by rw [smul_add,smul_comm n J.d]; abel)).congr (fun t => ?_)
  simp only [Pi.mul_apply,Function.comp_apply]
  rw [(bg _).2,(bu _).2,(bf _).2, mul_mul_mul_comm (D₁ _) (g _),
    mul_assoc (D _),mul_assoc (D _), mul_assoc (_*_),
    mul_div_cancel₀ _ (mul_ne_zero (hg.ne _) (hu.ne _)),
    mul_comm (f _)]
  rfl

end Wrap

lemma wrap_lamp (a : r.page.Pole) (unit : ∀ t, r.p.Tight 0 (r.lamp a y t)) :
    r.Wrap 1 y (r.lamp a y) := by
  obtain ⟨u,rfl⟩ := pr_surjective y
  obtain ⟨F,s,e⟩ := r.lamp_up a u
  exact ⟨unit, u,_,_,_, rfl,E.T.sec_psi _,s, fun t x hx =>
    ⟨psi_clean a (by rw [hx];exact t.property), (e t x hx).trans (mul_comm ..)⟩⟩

lemma Wrap.fr_deep {U n} (s : r.Span U) (hn : n ≤ U^2)
    (h : r.Wrap d y f) (tiny : r.Deep y) :
    (r.soft n).Fr ((d+1+2)+U^10) f := by
  have halo := wrap_lamp r.pin (fun _ => (r.lamp_bubbly _ tiny _).tight)
  exact (((h.div halo).fr (sub_self y) n).mul
    (r.lamp_small s hn r.pin tiny)).congr fun x =>
      (div_mul_cancel₀ _ (halo.ne x)).symm

end Rain
end OAI.NumberTheory.RankCircuits.Crystal
