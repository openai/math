module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.CITorelliStep
public import OAI.NumberTheory.Transcendence.MumfordTate.H.CIAlgCohomSpec
public import OAI.NumberTheory.Transcendence.Geo.ModSh.Determinant

/-!
# Vanishing and generation with a cone of differentials

We abstract the inputs in `Cone` below. C is the bundle of cone differentials;
Ω included in C as kernel of the Euler functional. D is an additive
operator on twists of wedge powers of C (we'll use it in two degrees only).
`Numerics` tracks numerical hypotheses; they follow from P nonexceptional
with m,r positive.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli

open ModSh Function

variable (P : Format)

def middle := ((P.m:ℤ) - 1) / 2

structure Numerics : Prop where
  mpos : 0 < P.m
  gap : 1 ≤ P.canDeg + P.m
  curve : P.m = 1 → 0 < P.canDeg
  threshold : ∃ d : ℤ, 0 ≤ d ∧ (∀ i, d ≤ (P.d i : ℤ)) ∧ 0 ≤ P.canDeg + middle P * d

lemma numerics (hm : 0 < P.m) (hr : 0 < P.r) (hP : ¬ P.Exceptional) :
    Numerics P := by
  have of_gap (h : 2 ≤ P.canDeg + P.m) : Numerics P := by
    refine ⟨hm,by omega, by omega, 2, by decide, fun i ↦ by exact_mod_cast P.two_le i,
      by unfold middle; omega⟩
  by_cases h : 2 ≤ P.canDeg + P.m
  · exact of_gap h
  have bound i :
      P.r + (P.d i : ℤ) ≤ P.canDeg + P.m + 3 := by
    have := Finset.single_le_sum (f := fun k ↦ (P.d k : ℤ) - 2)
      (fun k _ ↦ sub_nonneg.mpr (by exact_mod_cast P.two_le k)) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at this
    unfold Format.canDeg Format.M
    omega
  let i : P.I := ⟨0,hr⟩
  have low : P.r ≤ 2 := by have := bound i; have := P.two_le i; omega
  obtain ⟨j,hj⟩ : ∃ j, P.d j ≠ 2 := not_forall.mp fun H ↦ hP (.inl ⟨by omega,H⟩)
  have := P.two_le j
  have := bound j
  have h1 : P.r = 1 := by omega
  have h3 i : P.d i = 3 := by
    rw [show i = j by apply Fin.ext; omega]
    omega
  have : ¬ P.m ≤ 2 := fun h ↦ hP (.inr ⟨h1,h3,h⟩)
  refine ⟨hm, by omega, by omega, 3, by decide, fun i ↦ by simp [h3],
    by unfold middle; omega⟩

variable {X : Type} [TopologicalSpace X] {R : RingSh.{_,0} (TopSite X)}
  (L : LineBundle R) (C Ω : ShM R)

def lineMul {s : R.Raw} (hs : (L^(1:ℤ)).Reg s) (t u : ℤ) (e : t+1 = u) :
    (L.powMod t).Hom (L.powMod u) :=
  L.powMap t u s (by rwa [show u-t = 1 by omega])

lemma lineMul_apply {s : R.Raw} (hs : (L^(1:ℤ)).Reg s) (t u : ℤ) (e) (y : X) (a : R y) :
    lineMul L hs t u e y a = s y * a := LineBundle.powMap_apply ..

structure Cone where
  num : Numerics P
  jac : Jac P L C
  incl : Ω.Hom C
  eta : C.Hom R.self
  ses : ShortExact incl eta
  vb : Ω.VBOfRank P.m
  coord : P.J → R.Raw
  reg_coord (j) : (L^(1:ℤ)).Reg (coord j)
  eta_dx (j x) : eta x (jac.dx j x) = coord j x
  D (p : ℕ) (t : ℤ) : (W L C p t).ab.Hom (W L C (p+1) t).ab
  cartan (t x) (v : Wedge (R x) 1 (Ω x)) :
    Wedge.contract 1 (eta x) ((D 1 t).app x (Wedge.map 1 (incl x) v)) =
      t • Wedge.map 1 (incl x) v
  anti (j t x v) :
    Wedge.prepend 2 (jac.dx j x) ((D 1 t).app x v) =
      -(D 2 (t+1)).app x (Wedge.prepend 1 (jac.dx j x) v)
  α : ℂ →+* R.Sections
  van {t n : ℤ} (hn : 0 < n) (ht : n = P.m → P.canDeg < t) :
    Subsingleton ((L.powMod t).H n)
  generated (t u : ℤ) (e : t+1 = u) (hu : 0 < u) (a : (L.powMod u).H 0) :
    ∃ b : P.J → (L.powMod t).H 0,
      a = ∑ j, (lineMul L (reg_coord j) t u e).H 0 (b j)

variable {P L C Ω}
namespace Cone
variable (c : Cone P L C Ω) {p : ℕ} {t u n : ℤ}

lemma hasDetEquiv :
    (J : Jac P L C) → Nonempty ((C.exterior (P.m+1)).Equiv (L.powMod P.canDeg)) := by
  intro J
  apply det_quotient_powers J.j J.q J.ses.inj J.ses.exact J.ses.surj J.vb.exists_basis
  · simp [Format.I, Format.J, Format.M]; omega
  · simp [Format.canDeg, weightN, weightA, Format.J]; ring

def detTw (t : ℤ) :
    (W L C (P.m+1) t).Equiv (L.powMod (P.canDeg + t)) :=
  ((Classical.choice (hasDetEquiv c.jac)).twist (L^t)).trans (shiftLine L _ _ _ rfl)

include c

/-- High vanishing: n > m+1-p, with extra cost if n ≥ m. -/
theorem high (hp : p ≤ P.m+1)
    (hn : (P.m:ℤ)+1 < n+p) (ht : (P.m:ℤ) ≤ n → (p:ℤ) < t+n+1) :
    Subsingleton (T L C p t n) := by
  induction hp using Nat.decreasingInduction generalizing t n with
  | self =>
    have hv := c.van (t := P.canDeg + t) (n := n) (by omega) (by omega)
    exact ((c.detTw t).bijective_toHom_H n).1.subsingleton
  | of_succ p hp ih =>
    have := ih (t := t+1) (n := n) (by omega) (by omega)
    refine (subsingleton_iff_forall_eq 0).mpr fun x ↦ ?_
    obtain ⟨y,rfl⟩ := c.jac.step c.α hp (sub_add_cancel n 1) x
      (fun _ ↦ Subsingleton.elim (α := T L C _ (t+1) n) ..)
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have := ih (t := t+P.d i) (n := n-1) (by omega) (by have := P.two_le i; omega)
    rw [Subsingleton.elim (y i) 0,map_zero]

/-- κ-generation on diagonal. -/
theorem diagonal (hp : p < P.m+1)
    (hn : n < P.m) (hdiag : n+p = (P.m:ℤ)+1)
    (x : T L C p t n) :
    ∃ y : ∀ i, T L C (p+1) (t+P.d i) (n-1),
      x = ∑ i, c.jac.kappa (.id C) i p (t := t) rfl (sub_add_cancel n 1) (y i) := by
  have := c.high hp (t := t+1) (n := n) (by omega) (by omega)
  exact c.jac.step c.α hp _ x fun _ ↦ Subsingleton.elim ..

/-- Generation by coordinates on the diagonal in sufficiently positive degree. -/
theorem generate {d : ℤ} (hd : ∀ i, d ≤ P.d i) (hp : p ≤ P.m+1)
    (hn : n < P.m) (hdiag : n+p = (P.m:ℤ)+1)
    (e : 1+t = u) (hpos : 0 < P.canDeg + u + n*d)
    (x : T L C p u n) :
    ∃ y : P.J → T L C p t n,
      x = ∑ j, ((C.exterior p).twistMul L t u (c.reg_coord j) e).H n (y j) := by
  induction hp using Nat.decreasingInduction generalizing t u n with
  | self =>
    obtain rfl : n = 0 := by omega
    obtain ⟨y,hy⟩ := c.generated (P.canDeg+t) (P.canDeg+u) (by omega) (by simpa using hpos)
      ((c.detTw u).toHom.H 0 x)
    choose z hz using fun j ↦ ((c.detTw t).bijective_toHom_H 0).2 (y j)
    refine ⟨z, ((c.detTw u).bijective_toHom_H 0).1 ?_⟩
    rw [map_sum,hy]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hz j]
    refine Hom.H_square_of_stalk (fun p a ↦ ?_) _
    rw [lineMul_apply,twistMul_apply,map_smul]
    rfl
  | of_succ p hp ih =>
    obtain ⟨y,rfl⟩ := c.diagonal hp hn hdiag x
    have e' i : 1+(t+(P.d i:ℤ)) = u+P.d i := by omega
    choose z hz using fun i ↦ ih (by omega) (by omega) (e' i)
      (by rw [sub_mul, one_mul]; have := hd i; omega) (y i)
    refine ⟨fun j ↦ ∑ i, c.jac.kappa (.id C) i p (t := t) rfl (sub_add_cancel n 1) (z i j), ?_⟩
    simp only [hz,map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      (c.jac.kappa_twistMul _ _ _ _ _ e (e' i) ..).symm

variable {E : ShM R}

/-- Good at (p+1,t,n): every contraction image lifts from E. -/
def Good (f : E.Hom C) (p : ℕ) (t n : ℤ) : Prop :=
  ∀ x : T L C (p+1) t n, ∃ y : T L E p t n,
    ((f.exterior p).tw L t).H n y =
      ((c.eta.contract p).tw L t).H n x

variable {f : E.Hom C}

omit c in
lemma commuteMul {M N : ShM R} (f : M.Hom N)
    {s : R.Raw} (hs : (L^(1:ℤ)).Reg s) (e : 1+t = u) (x) :
    (f.tw L u).H n ((M.twistMul L t u hs e).H n x) =
    (N.twistMul L t u hs e).H n ((f.tw L t).H n x) := by
  refine Hom.H_square_of_stalk (fun y w ↦ ?_) _
  exact map_smul (f y) (s y) w

theorem good_up {d : ℤ} (hd : ∀ i, d ≤ P.d i) (hp : p ≤ P.m)
    (hn : n < P.m) (hdiag : n+p = P.m)
    (e : 1+t = u) (hpos : 0 < P.canDeg + u + n*d)
    (hg : c.Good f p t n) : c.Good f p u n := by
  intro x
  obtain ⟨z,rfl⟩ := c.generate hd (by omega) hn (by omega) e hpos x
  choose y hy using fun j ↦ hg (z j)
  refine ⟨∑ j, ((E.exterior p).twistMul L t u (c.reg_coord j) e).H n (y j), ?_⟩
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [commuteMul,hy,commuteMul]

theorem good_down (hp : p < P.m)
    (hn : n < P.m) (hdiag : n+p = P.m)
    (hg : ∀ i, c.Good f (p+1) (t+P.d i) (n-1)) :
    c.Good f p t n := by
  intro x
  obtain ⟨z,rfl⟩ := c.diagonal (by omega) hn (by omega) x
  choose y hy using fun i ↦ hg i (z i)
  refine ⟨∑ i, -c.jac.kappa f i p (t := t) rfl (sub_add_cancel n 1) (y i), ?_⟩
  simp [map_sum,c.jac.kappa_map,c.jac.kappa_contract,hy]


theorem good_canonical
    (hg : ∀ p : ℕ, c.Good f p 0 (P.m-p)) :
    c.Good f 1 P.canDeg (P.m-1) := by
  have hm := c.num.mpos
  obtain ⟨d,hd,hlow,hth⟩ := c.num.threshold
  suffices H : ∀ n, middle P ≤ n → n < P.m → ∀ (p : ℕ), n+p = P.m →
      ∀ t, 0 ≤ t + (n-middle P)*d → c.Good f p t n by
    apply H _ (by unfold middle; omega) (by omega) _ (by omega)
    exact le_trans hth <| add_le_add le_rfl <| mul_le_mul_of_nonneg_right (by unfold middle; omega) hd
  intro n hn
  have hmid : 0 ≤ middle P := by unfold middle; omega
  induction n, hn using Int.leInduction with
  | base =>
    intro hn p hp t ht
    rw [sub_self, zero_mul, add_zero] at ht
    induction t, ht using Int.leInduction with
    | base =>
      simpa only [show (P.m:ℤ)-p = middle P by omega] using hg p
    | succ t ht ih =>
      exact c.good_up hlow (by omega) hn hp (add_comm 1 t) (by omega) ih
  | succ n hn ih =>
    intro hn' p hp t ht
    apply c.good_down (by omega) hn' hp
    intro i
    rw [add_sub_cancel_right]
    apply ih (by omega) _ (by omega)
    rw [add_sub_right_comm, add_mul, one_mul] at ht
    have := hlow i
    omega

/-! ## Cartan consequence -/

theorem via_D (ht : t ≠ 0) (x : T L Ω 1 t n) :
    ∃ y : T L C 1 t n,
      ((c.incl.exterior 1).tw L t).H n x =
        ((c.eta.contract 1).tw L t).H n ((c.D 1 t).H n y) := by
  let i := (c.incl.exterior 1).tw L t
  let f := (c.eta.contract 1).tw L t
  let z := t • Hom.id (W L Ω 1 t)
  have hz a w : z a w = t • w := by
    change Hom.stalkAddHom a (t • Hom.id (W L Ω 1 t)) w = _
    rw [map_zsmul]; rfl
  have h : (f.ab.comp (c.D 1 t)).comp i.ab = i.ab.comp z.ab :=
    AbSh.Hom.ext (funext fun a ↦ AddMonoidHom.ext fun w ↦ by
      change _ = i a (z a w)
      rw [hz,map_zsmul]
      exact c.cartan t a w)
  obtain ⟨y,rfl⟩ := (zsmul_H_bijective c.α ht _ _).2 x
  refine ⟨i.H n y, ?_⟩
  beta_reduce
  rw [← H_eq_zsmul t hz]
  have := congrArg (fun g => g.H n y) h.symm
  simp only [AbSh.Hom.comp_H, AddMonoidHom.comp_apply] at this
  exact this

theorem D_canonical_zero (x : T L C 1 P.canDeg P.m) :
    (c.D 1 P.canDeg).H P.m x = 0 := by
  have := c.num.gap
  have := c.num.mpos
  by_cases hm : P.m = 1
  · have := c.num.curve hm
    have := c.high (p := 2) (t := P.canDeg) (n := P.m) (by omega) (by omega) (by omega)
    exact Subsingleton.elim (α := T L C 2 _ _) _ _
  have kill (j : P.J) :
      (c.jac.dxW j 2 P.canDeg).H P.m ((c.D 1 P.canDeg).H P.m x) = 0 := by
    have h : (c.jac.dxW j 2 P.canDeg).ab.comp (c.D 1 P.canDeg) =
        (-c.D 2 (P.canDeg+1)).comp (c.jac.dxW j 1 P.canDeg).ab :=
      AbSh.Hom.ext (funext fun a ↦ AddMonoidHom.ext (c.anti j P.canDeg a))
    have := congrArg (fun g => g.H P.m x) h
    simp only [AbSh.Hom.comp_H, AddMonoidHom.comp_apply] at this
    refine this.trans ?_
    have := c.high (p := 2) (t := P.canDeg+1) (n := P.m) (by omega) (by omega) (by omega)
    rw [Subsingleton.elim (α := T L C 2 _ _) ((c.jac.dxW j 1 P.canDeg).ab.H _ x) 0, map_zero]
  obtain ⟨y,hy⟩ := c.jac.step c.α (by omega) (sub_add_cancel _ 1) _ kill
  rw [hy]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have := c.high (p := 3) (t := P.canDeg+P.d i) (n := P.m-1) (by omega) (by omega) (by omega)
  rw [Subsingleton.elim (y i) 0,map_zero]

/-- Further vanishing when s=0. -/
theorem high_omega (hs : P.canDeg = 0) (hp : p ≤ P.m+1) (hpos : 0 < p)
    (hn : n = (P.m:ℤ) + p - 1)
    (x : T L Ω p P.canDeg n) : x = 0 := by
  have := c.num.curve
  have := c.num.mpos
  induction hp using Nat.decreasingInduction generalizing n with
  | self =>
    have hid : Hom.id (W L Ω (P.m+1) P.canDeg) = 0 := by
      refine Hom.ext <| funext fun a ↦ LinearMap.ext fun y ↦ ?_
      obtain ⟨b⟩ := c.vb.exists_basis a
      have := Wedge.subsingleton_of_basis_lt b (Nat.lt_succ_self _)
      exact Subsingleton.elim (α := Wedge (R a) (P.m+1) (Ω a)) _ _
    simpa using congrArg (fun g => g.H n x) hid
  | of_succ p hp ih =>
    obtain ⟨r,hr,_⟩ := c.ses.exists_residue p
    obtain ⟨y,rfl⟩ := ((hr.tw L P.canDeg).les.right (rfl : n+1 = _) x).mp
      (ih (n := n+1) (by omega) (by omega) _)
    have := c.high (p := p+1) (t := P.canDeg) (n := n) (by omega) (by omega) (by omega)
    rw [Subsingleton.elim y 0,map_zero]

omit c in
def straighten (L : LineBundle R) (M : ShM R) (t : ℤ) :
    (W L M 1 t).Equiv (M.twistBy L t) :=
  M.exteriorOne.twist (L^t)

omit c in
lemma straighten_map {M N : ShM R} (f : M.Hom N) (x : T L M 1 t n) :
    (f.tw L t).H n ((straighten L M t).toHom.H n x) =
      (straighten L N t).toHom.H n (((f.exterior 1).tw L t).H n x) := by
  refine Hom.H_square_of_stalk (fun a w ↦ ?_) _
  obtain ⟨v,rfl⟩ := (Wedge.oneEquiv (R a) (M a)).symm.surjective w
  change f a (Wedge.oneEquiv _ _ _) =
    Wedge.oneEquiv _ _ (Wedge.map 1 (f a) _)
  rw [LinearEquiv.apply_symm_apply, Wedge.map_oneEquiv_symm,
    LinearEquiv.apply_symm_apply]

theorem eta_injective :
    Injective ((c.eta.tw L P.canDeg).H P.m) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,rfl⟩ := ((c.ses.tw L P.canDeg).les.mid _ x).mp hx
  obtain ⟨v,rfl⟩ := ((straighten L Ω _).bijective_toHom_H _).2 y
  rw [straighten_map]
  by_cases hs : P.canDeg = 0
  · rw [c.high_omega hs (by omega) (by omega) (by omega) v,map_zero,map_zero]
  · obtain ⟨_,h⟩ := c.via_D hs v
    rw [h, c.D_canonical_zero,map_zero,map_zero]

/-! ## Detector -/

/-- Condition on an extension of C (by another sheaf of forms, say).
The intrinsic forms/classes on the middle-dimensional diagonal lift. -/
def Lifts (f : E.Hom C) : Prop :=
  ∀ (p : ℕ) (n : ℤ), n = (P.m:ℤ) - p →
    ∀ x : (Ω.exterior p).H n, ∃ y,
      (f.exterior p).H n y = (c.incl.exterior p).H n x

omit c in
lemma untwist_map {M N : ShM R} (f : M.Hom N) (x : (M.twistBy L 0).H n) :
    (N.untwistZero L).toHom.H n ((f.tw L 0).H n x) =
      f.H n ((M.untwistZero L).toHom.H n x) := by
  refine Hom.H_square_of_stalk (fun _ _ ↦ ?_) _
  rfl

lemma lifts_zero (hf : c.Lifts f) (hn : n = (P.m:ℤ)-p)
    (x : T L Ω p 0 n) :
    ∃ y, ((f.exterior p).tw L 0).H n y = ((c.incl.exterior p).tw L 0).H n x := by
  obtain ⟨y,hy⟩ := hf p n hn (((Ω.exterior p).untwistZero L).toHom.H n x)
  obtain ⟨z,rfl⟩ := (((E.exterior p).untwistZero L).bijective_toHom_H n).2 y
  refine ⟨z, (((C.exterior p).untwistZero L).bijective_toHom_H n).1 ?_⟩
  rw [untwist_map,hy,untwist_map]

lemma lifts_good (hf : c.Lifts f) :
    c.Good f 1 P.canDeg (P.m-1) := by
  apply c.good_canonical
  intro p x
  obtain ⟨r,_,hr⟩ := c.ses.exists_residue p
  obtain ⟨y,hy⟩ := c.lifts_zero hf rfl ((r.tw L 0).H (P.m-p) x)
  refine ⟨y,?_⟩
  rw [hy,Hom.H_comp_apply, ← hr]
  rfl

lemma lifts_of_eta_zero (hf : c.Lifts f)
    (x : (C.twistBy L P.canDeg).H (P.m-1))
    (hx : (c.eta.tw L P.canDeg).H (P.m-1) x = 0) :
    ∃ y, (f.tw L P.canDeg).H (P.m-1) y = x := by
  obtain ⟨y,rfl⟩ := ((c.ses.tw L P.canDeg).les.mid _ x).mp hx
  obtain ⟨y,rfl⟩ := ((straighten L Ω _).bijective_toHom_H _).2 y
  rw [straighten_map]
  have : ∃ z, ((f.exterior 1).tw L P.canDeg).H (P.m-1) z =
      ((c.incl.exterior 1).tw L P.canDeg).H (P.m-1) y := by
    by_cases hs : P.canDeg = 0
    · clear hx
      revert y
      rw [hs]
      exact c.lifts_zero hf (by simp)
    · obtain ⟨v,hv⟩ := c.via_D hs y
      rw [hv]
      exact c.lifts_good hf _
  obtain ⟨z,hz⟩ := this
  exact ⟨_, (straighten_map f z).trans (congrArg _ hz)⟩

lemma gen_mid (n : ℤ) (hn : n = P.m-1)
    (x : (L.powMod P.canDeg).H n) :
    ∃ y : P.J → (L.powMod (P.canDeg-1)).H n,
      x = ∑ j, (lineMul L (c.reg_coord j) _ _ (sub_add_cancel P.canDeg 1)).H n (y j) := by
  by_cases h1 : P.m = 1
  · obtain rfl : n = 0 := by omega
    exact c.generated _ _ _ (c.num.curve h1) x
  · have := c.van (t := P.canDeg) (n := n) (by have := c.num.mpos; omega) (by omega)
    exact ⟨0, Subsingleton.elim _ _⟩

lemma eta_q_surjective (n : ℤ) (hn : n = P.m-1)
    (x : (R.self.twistBy L P.canDeg).H n) :
    ∃ y, (c.eta.tw L P.canDeg).H n ((c.jac.q.tw L P.canDeg).H n y) = x := by
  let e := selfTwLine L P.canDeg
  obtain ⟨z,hz⟩ := c.gen_mid n hn (e.toHom.H n x)
  let u (j : P.J) : (L.powMod (P.canDeg-1)).Hom ((A P L).twistBy L P.canDeg) :=
    ((single (fun k ↦ L.powMod (-weightA P k)) j).tw L P.canDeg).comp
      (shiftLine L (-1) P.canDeg (P.canDeg-1) (by omega)).symm.toHom
  refine ⟨∑ j, (u j).H n (z j), (e.bijective_toHom_H _).1 ?_⟩
  rw [hz,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Hom.H_comp_apply]
  apply Hom.H_eq_of_stalk
  intro x
  refine LinearMap.congr_fun (LinearMap.ext_ring ?_)
  rw [lineMul_apply,mul_one]
  exact c.eta_dx j x

theorem lifts_surjective (hf : c.Lifts f)
    (v : (A P L).Hom E) (hv : f.comp v = c.jac.q) :
    Surjective ((f.tw L P.canDeg).H (P.m-1)) := by
  intro x
  obtain ⟨y,hy⟩ := c.eta_q_surjective _ rfl ((c.eta.tw L P.canDeg).H (P.m-1) x)
  obtain ⟨a,ha⟩ := c.lifts_of_eta_zero hf (x - (c.jac.q.tw L P.canDeg).H (P.m-1) y)
    (by rw [map_sub,hy,sub_self])
  refine ⟨a + (v.tw L P.canDeg).H (P.m-1) y, ?_⟩
  rw [map_add,ha,Hom.H_comp_apply,← hv]
  exact sub_add_cancel ..

/-! ## Duality conclusions -/

theorem rigidity (ht : L.HasDuality c.α P.m P.canDeg)
    (g : (A P L).Hom R.self) (hg : g.comp c.jac.j = 0) :
    ∃ z : R.self.Hom R.self, z.comp (c.eta.comp c.jac.q) = g := by
  refine DualTwist.factor (DualTwist.pi (fun _ ↦ DualTwist.pow _)) DualTwist.self
    ht (c.eta.comp c.jac.q) g ?_
  intro x hx
  have h : (c.jac.q.tw L P.canDeg).H P.m x = 0 := by
    apply c.eta_injective
    rw [map_zero,Hom.H_comp_apply]
    exact hx
  obtain ⟨y,rfl⟩ := ((c.jac.ses.tw L P.canDeg).les.mid _ _).mp h
  have : (g.tw L P.canDeg).comp (c.jac.j.tw L P.canDeg) = 0 :=
    congrArg (fun k ↦ k.tw L P.canDeg) hg
  rw [Hom.H_comp_apply,this,Hom.zero_H]; rfl

theorem detect (ht : L.HasDuality c.α P.m P.canDeg)
    {i : R.self.Hom E} (h : ShortExact i f)
    (hf : c.Lifts f)
    (u : (N P L).Hom R.self) (v : (A P L).Hom E)
    (hu : i.comp u = v.comp c.jac.j) (hv : f.comp v = c.jac.q) :
    ∃ z : (A P L).Hom R.self, z.comp c.jac.j = u := by
  refine DualTwist.factor (DualTwist.pi (fun _ ↦ DualTwist.pow _))
    (DualTwist.pi (fun _ ↦ DualTwist.pow _)) ht c.jac.j u ?_
  intro x hx
  obtain ⟨y,rfl⟩ := ((c.jac.ses.tw L P.canDeg).les.left (sub_add_cancel _ 1) _).mp hx
  rw [← (c.jac.ses.tw L P.canDeg).conn_natural (h.tw L P.canDeg) (u.tw L P.canDeg) (v.tw L P.canDeg)
      (Hom.id _) (congrArg (fun k ↦ Hom.tw k L P.canDeg) hu)
      (congrArg (fun k ↦ Hom.tw k L P.canDeg) hv)]
  exact ((h.tw L P.canDeg).les.right _ _).mpr (c.lifts_surjective hf v hv _)

end Cone
end OAI.NumberTheory.Transcendence.MumfordTate.H.CI.Torelli
