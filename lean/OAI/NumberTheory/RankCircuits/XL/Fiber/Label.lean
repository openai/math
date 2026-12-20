module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Local

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Nat (Primes)
open Auto GL2

/-- Lattice of columns at q. -/
abbrev Vec (q : Primes) := ℤ_[q] × ℤ_[q]

variable {q : Primes}

def e₁ : Vec q := (1,0)
def e₂ : Vec q := (0,1)

/-- Action on columns (not registered to avoid instance clashes). -/
def act (g : Kq q) (x : Vec q) : Vec q :=
  (g.a*x.1 + g.b*x.2, g.c*x.1 + g.d*x.2)

@[simp] lemma act_one (x : Vec q) : act 1 x = x := by simp [act]

lemma act_mul (g h : Kq q) (x) : act (g*h) x = act g (act h x) := by
  apply Prod.ext <;> simp [act] <;> ring

@[simp] lemma act_inv_act (g : Kq q) (x) : act g⁻¹ (act g x) = x := by
  rw [←act_mul,inv_mul_cancel,act_one]

@[simp] lemma act_act_inv (g : Kq q) (x) : act g (act g⁻¹ x) = x := by
  rw [←act_mul,mul_inv_cancel,act_one]

lemma act_e₁ (g : Kq q) : act g e₁ = (g.a,g.c) := by simp [act,e₁]
lemma act_e₂ (g : Kq q) : act g e₂ = (g.b,g.d) := by simp [act,e₂]

/-- Finite-level vertical label as sublattice. -/
def line (n : ℕ) (g : Kq q) : Set (Vec q) :=
  {x | residue q n (act g⁻¹ x).2 = 0}

variable {n : ℕ} {g h : Kq q}

lemma mem_line {x} : x ∈ line n g ↔ residue q n (act g⁻¹ x).2 = 0 := Iff.rfl

lemma act_mem_line (k : Kq q) (x) : act k x ∈ line n (k*g) ↔ x ∈ line n g := by
  simp [mem_line, act_mul]

@[simp] lemma col_mem_line (x : Vec q) : act g x ∈ line n g ↔ residue q n x.2 = 0 := by
  simp [mem_line]

lemma col_in_line : act g e₁ ∈ line n g := by
  rw [col_mem_line]
  exact map_zero _

lemma line_mul_cancel (k : Kq q) :
    line n (k*g) = line n (k*h) ↔ line n g = line n h := by
  simp only [Set.ext_iff]
  rw [Function.Surjective.forall (f := act k)
    (show Function.Surjective (act k) from fun x => ⟨_, act_act_inv _ _⟩)]
  simp [act_mem_line]

lemma line_one {x} : x ∈ line n (1 : Kq q) ↔ residue q n x.2 = 0 := by
  simp [mem_line]

lemma line_eq_one : line n g = line n 1 ↔ residue q n g.c = 0 := by
  constructor
  · intro e
    have h := col_in_line (n := n) (g := g)
    rwa [e,line_one,act_e₁] at h
  · intro hc
    ext x
    constructor
    · intro h
      let y := act g⁻¹ x
      have hy : residue q n y.2 = 0 := h
      rw [←act_act_inv g x]
      change act g y ∈ _
      simp [line_one, act, hc, hy]
    · intro h
      simp [mem_line, act, inv_c, hc, line_one.mp h]

lemma line_eq : line n h = line n g ↔ residue q n (g⁻¹*h).c = 0 := by
  rw [←line_mul_cancel g⁻¹,inv_mul_cancel,line_eq_one]

lemma line_eq_iff : line n h = line n g ↔ act h e₁ ∈ line n g := by
  rw [line_eq,mem_line,←act_mul,act_e₁]

lemma line_eq_of_res (hh : Kq.res q n g = Kq.res q n h) : line n g = line n h := by
  rw [line_eq,←Kq.res_c,map_mul,map_inv,hh,inv_mul_cancel,one_c]

/-- Labels at depth n. -/
def Labels (q : Primes) (n : ℕ) : Type :=
  Set.range (line (q := q) n)

def label (n : ℕ) (g : Kq q) : Labels q n := ⟨_,g,rfl⟩

lemma label_eq : label n g = label n h ↔ line n g = line n h :=
  Subtype.ext_iff

namespace Labels

lemma exists_rep (x : Labels q n) : ∃ g : Kq q, label n g = x ∧ g.det = 1 := by
  obtain ⟨_,g,rfl⟩ := x
  change ∃ k, label n k = label n g ∧ _
  refine ⟨g * diagD g.det⁻¹, ?_, by simp⟩
  rw [label_eq,line_eq,inv_mul_cancel_left,diagD_c,map_zero]

def rep (x : Labels q n) : Kq q := (exists_rep x).choose

@[simp] lemma label_rep (x : Labels q n) : label n x.rep = x := (exists_rep x).choose_spec.1
lemma det_rep (x : Labels q n) : x.rep.det = 1 := (exists_rep x).choose_spec.2

instance instFinite : Finite (Labels q n) :=
  Finite.of_injective (fun x => Kq.res q n x.rep) fun x y h => by
    simpa using label_eq.mpr (line_eq_of_res h)

instance : Fintype (Labels q n) := Fintype.ofFinite _

end Labels

abbrev Dig (q : Primes) (n : ℕ) := ZMod (q.val^n)

lemma a_unit (hc : residue q n g.c = 0) : IsUnit (residue q n g.a) := by
  have u := g.unit.map (residue q n)
  simp only [map_sub,map_mul,hc,mul_zero,sub_zero] at u
  exact isUnit_of_mul_isUnit_left u

lemma res_trace (hc : residue q n g.c = 0) (hg : g.det = 1) :
    residue q n g.a * residue q n g.d = 1 := by
  simpa [val_det,hc] using congrArg (residue q n) (congrArg Units.val hg)

lemma res_eq_of_upper (gc : residue q n g.c = 0) (hc : residue q n h.c = 0)
    (gd : g.det = 1) (hd : h.det = 1)
    (ha : residue q n g.a = residue q n h.a)
    (hb : residue q n g.b = residue q n h.b) :
    Kq.res q n g = Kq.res q n h := by
  apply GL2.ext ha hb (gc.trans hc.symm)
  rw [Kq.res_d,Kq.res_d]
  apply (a_unit gc).mul_left_cancel
  rw [res_trace gc gd,ha,res_trace hc hd]

lemma rep_upper : residue q n ((label n g).rep⁻¹ * g).c = 0 := by
  rw [← line_eq,← label_eq]
  simp

/-- Elementary coding; designed so the code-space size also occurs
in our colength *lower* bound computation at supersingular points. -/
def encode (n : ℕ) (g : Kq q) : Labels q n × (Dig q n)ˣ × Dig q n :=
  (label n g,(a_unit (rep_upper (g := g))).unit,residue q n ((label n g).rep⁻¹ * g).b)

lemma encode_separates (gd : g.det = 1) (hd : h.det = 1) (e : encode n g = encode n h) :
    Kq.res q n g = Kq.res q n h := by
  obtain ⟨l,a,b⟩ := Prod.mk.inj e |>.imp_right Prod.mk.inj
  let k := (label n h).rep
  have dg : (k⁻¹*g).det = 1 := by simp [k, Labels.det_rep, gd]
  have dh : (k⁻¹*h).det = 1 := by simp [k, Labels.det_rep, hd]
  have gc : residue q n (k⁻¹*g).c = 0 := by unfold k; rw [←l]; exact rep_upper
  have ha : residue q n (k⁻¹*g).a = residue q n (k⁻¹*h).a := by
    have a' := congrArg Units.val a
    simp only [IsUnit.unit_spec,l] at a'
    exact a'
  rw [l] at b
  have h := res_eq_of_upper gc rep_upper dg dh ha b
  rw [map_mul,map_mul] at h
  exact mul_left_cancel h

/-- Labels transverse to the two standard axes, parametrized by
a digit which is a unit. -/
def third (u : (Dig q n)ˣ) : Kq q := upper ((u : Dig q n).val : ℤ_[q]) * turn

lemma third_c (u : (Dig q n)ˣ) : (third u).c = 1 := by simp [third]
lemma third_digit (u : (Dig q n)ˣ) : residue q n (third u).a = u := by simp [third]

lemma third_unit_a (hn : n ≠ 0) (u : (Dig q n)ˣ) : IsUnit (third u).a := by
  rw [←isUnit_residue q n hn,third_digit]
  exact u.isUnit

lemma third_distinct {u v : (Dig q n)ˣ}
    (h : line n (third u) = line n (third v)) : u = v := by
  rw [line_eq] at h
  unfold third at h
  have det : (third v).det = 1 := by simp [third]
  unfold third at det
  rw [mul_c,inv_c,inv_d,det] at h
  apply Units.ext
  simp at h
  linear_combination -h

/-- A vanishing subgroup which is a union of lines, containing the
standard line, has only two possibilities. -/
lemma line_or_all (H : Set (Vec q))
    (sub : ∀ ⦃x y⦄, x ∈ H → y ∈ H → x-y∈H)
    (e : line n 1 ⊆ H)
    (covered : ∀ x∈H, ∃ g, x ∈ line n g ∧ line n g ⊆ H) :
    H ⊆ line n 1 ∨ (∀ x, x ∈ H) := by
  have fst (a : ℤ_[q]) : (a,0) ∈ H := e (line_one.mpr (map_zero _))
  classical
  refine or_iff_not_imp_left.mpr ?_
  rw [Set.not_subset]
  rintro ⟨⟨a,b⟩,x,y⟩
  have nb : residue q n b ≠ 0 := fun h => y (line_one.mpr h)
  obtain ⟨g,hg,incl⟩ := covered (0,b) (by simpa using sub x (fst a))
  -- (g⁻¹).d * b =0 mod qⁿ ⇒ nonunit d ⇒ c unit
  rw [mem_line] at hg
  simp [act] at hg
  let k := g⁻¹
  have kc : IsUnit k.c := by
    rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add
      (show IsUnit (k.a*k.d + -(k.b*k.c)) from by simpa [←sub_eq_add_neg] using k.unit)
      with u|u
    · exact absurd (((isUnit_of_mul_isUnit_right u).map (residue q n)).mul_left_cancel
        (hg.trans (mul_zero _).symm)) nb
    exact isUnit_of_mul_isUnit_right (show IsUnit (k.b*k.c) by simpa using u.neg)
  obtain ⟨v,hv⟩ := kc.exists_right_inv
  rintro ⟨s,t⟩
  let z := -v * (k.d*t)
  have : (z,t) ∈ H := by
    apply incl
    rw [mem_line]
    have : k.c*z + k.d*t = 0 := by dsimp [z]; linear_combination -(k.d*t)*hv
    change residue q n (k.c*z + k.d*t) = 0
    rw [this,map_zero]
  simpa using sub this (fst (z-s))

lemma exists_upper_turn (g : Kq q) (h : IsUnit g.c) :
    ∃ z : ℤ_[q], ((upper z * turn)⁻¹ * g).c = 0 := by
  obtain ⟨v,hv⟩ := h.exists_right_inv
  refine ⟨g.a*v, ?_⟩
  rw [mul_c,inv_c,inv_d]
  simp
  linear_combination g.a*hv

lemma exists_upper_conj (gd : g.det = 1) (hc : residue q n g.c = 0) (x : ℤ_[q]) :
    ∃ y : ℤ_[q], Kq.res q n (upper x * g) = Kq.res q n (g * upper y) := by
  refine ⟨g.d * (x*g.d), ?_⟩
  ext <;> simp only [Kq.res_a,Kq.res_b,Kq.res_c,Kq.res_d,
    mul_a,mul_b,mul_c,mul_d,upper_a,upper_b,upper_c,upper_d] <;> simp [hc]
  linear_combination -(residue q n x * residue q n g.d)*(res_trace hc gd)

/-- Ordinary-point coding. -/
lemma res_is_upper (gd : g.det = 1) (hc : residue q n g.c = 0)
    (hd : residue q n (g.d-1) = 0) :
    Kq.res q n g = upper (residue q n g.b) := by
  rw [map_sub,map_one,sub_eq_zero] at hd
  refine GL2.ext ?_ rfl hc hd
  change residue q n g.a = 1
  simpa [hd] using res_trace hc gd

lemma fixed_upper_line (gd : g.det = 1)
    (h : line (2*n) (upper 1 * g) = line (2*n) g) :
    residue q n g.c = 0 := by
  rw [line_eq] at h
  have e : (g⁻¹*(upper 1 * g)).c = -(g.c ^ 2) := by
    rw [mul_c,inv_c,inv_d,gd]
    simp
    ring
  rw [e, map_neg, neg_eq_zero, residue_eq_zero_iff, mul_comm 2 n, pow_mul] at h
  rw [residue_eq_zero_iff]
  exact (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd (by decide)).mp h

end OAI.NumberTheory.RankCircuits.XL.Fiber
