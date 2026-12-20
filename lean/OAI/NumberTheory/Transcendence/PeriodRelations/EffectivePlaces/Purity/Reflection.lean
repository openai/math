module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Moments

/-!
# Reflection variant of profile identities

We derive the second moment inequality via the
central coefficient. No hard Lefschetz!
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity

open Deep.Weil Profile SpecCycle

abbrev SC := SpecCycle ℂ

def dual : SC →+* SC := mapAtoms (invMonoidHom : ℂ →* ℂ)

lemma dual_mono : Monotone dual := mapAtoms_mono _

lemma dual_atom (z : ℂ) : dual (eAtom z) = eAtom z⁻¹ := mapAtoms_eAtom (invMonoidHom : ℂ →* ℂ) z

lemma dual_dual (A : SC) : dual (dual A) = A := by
  induction A using atom_induction with
  | atom => rw [dual_atom,dual_atom,inv_inv]
  | add x y a b => rw [map_add,map_add,a,b]
  | zsmul n x a => rw [map_zsmul,map_zsmul,a]

open AddMonoidAlgebra

def reflect (d : ℤ) (X : Profile) : Profile :=
  ofCoeff ((X.coeff.comapDomain (2*d - ·)
    (by intro i _ j _ h; dsimp at h; omega)).mapRange dual (map_zero _))

lemma reflected (d) (X) (i) :
    pc i (reflect d X) = dual (pc (2*d-i) X) := by
  change (reflect _ _).coeff i = _
  rw [reflect,coeff_ofCoeff]
  rfl

def Symm (d : ℤ) (X : Profile) := ∀ i, dual (pc i X) = pc (2*d-i) X

variable {d e i : ℤ} {X Y : Profile} {q : ℕ}

lemma Symm.eqn (hx : Symm d X) (i) : dual (pc (2*d-i) X) = pc i X := by
  rw [hx,sub_sub_cancel]

lemma Symm.sub (hx : Symm d X) (hy : Symm d Y) : Symm d (X-Y) := by
  intro i; rw [map_sub,map_sub,hx,hy,map_sub]

lemma Symm.add (hx : Symm d X) (hy : Symm d Y) : Symm d (X+Y) := by
  intro i; rw [map_add,map_add,hx,hy,map_add]

lemma Symm.multiple (hx : Symm d X) (n : ℕ) : Symm d (n*X) := by
  intro i; rw [pc_natCast_mul,map_mul,map_natCast,hx,pc_natCast_mul]

lemma symmetrize (d) (X) : Symm d (X + reflect d X) := by
  intro i
  rw [map_add,reflected,map_add,dual_dual,map_add,reflected,sub_sub_cancel,add_comm]

-- As in Profile.IsPal.mul.
lemma Symm.mul (hx : Symm d X) (hy : Symm e Y) : Symm (d+e) (X*Y) := by
  intro i
  rw [pc_mul,pc_mul,map_sum]
  have mem (j) (hj : j ∈ X.coeff.support) : 2*d-j ∈ X.coeff.support := by
    have h : pc j X ≠ 0 := Finsupp.mem_support_iff.mp hj
    rw [← hx.eqn] at h
    exact Finsupp.mem_support_iff.mpr (fun eq => h (by
      rw [show pc _ _ = _ from eq,map_zero]))
  refine Finset.sum_nbij' _ _ mem mem (fun _ _ => sub_sub_cancel _ _)
    (fun _ _ => sub_sub_cancel _ _) ?_
  intro j _
  rw [map_mul,hx,hy, show 2*e-(i-j)=2*(d+e)-i-(2*d-j) by omega]

lemma symm_projective (hx : IsProj d X) : Symm d X := by
  intro i
  rw [hx.isPal,hx]; split <;> simp

/-- Boundary correction: pairs with shifted normalization. -/
def echo (q : ℕ) (D : Profile) : Profile :=
  D + D * stamp 1 (eAtom (amp q 1)⁻¹)

lemma echo_pc (q) (D) (i) :
    pc i (echo q D) = pc i D + pc (i-1) D * eAtom (amp q 1)⁻¹ := by
  rw [echo,map_add,pc_mul_stamp]

lemma echo_euler (q) (D) : euler q (echo q D) = 0 := by
  rw [echo,map_add,map_mul,euler_stamp]
  simp [← map_mul,amp_ne]

lemma echo_reflect (q) (D) (d) : euler q (reflect d (echo q D)) = 0 := by
  rw [show reflect d (echo q D) = reflect d D + reflect d D * stamp (-1) (eAtom (amp q 1)) by
    apply pc_ext; intro i
    rw [reflected,echo_pc,map_add,map_mul,dual_atom,inv_inv,map_add,pc_mul_stamp,
      reflected,reflected,show 2*d-(i - -1) = 2*d-i-1 by omega]]
  rw [map_add,map_mul,euler_stamp,amp_neg]
  simp [← map_mul,amp_ne]

def low (d : ℤ) (X : Profile) : Profile :=
  ofCoeff (X.coeff.filter (· < d))

lemma low_pc (d) (X) (i) :
    pc i (low d X) = if i < d then pc i X else 0 :=
  Finsupp.filter_apply (· < d) X.coeff i

/-- Blowup excision data. Dimension of Z is z=2d−1. -/
structure Blow (q d n : ℕ) (Z W Q Pz D : Profile) : Prop where
  smooth : Symm (2*(d:ℤ)-1) W
  quad : Symm (2*(d:ℤ)-2) Q
  proj : IsProj (2*(d:ℤ)-1) Pz
  quadWL : ∀ i < 2*(d:ℤ)-2, pc i Q = pc i Pz
  seq : Z = W - n*(Q-1) + echo q D
  nonneg : ∀ i, 0 ≤ pc i D
  quotient : ∀ i, pc i D ≤ (n : SC)*pc i Q

local notation "P" => lineClass

section Blow

variable {d n : ℕ} {Z W Q Pz D : Profile}

lemma Blow.resolve (g : Blow q d n Z W Q Pz D) :
    ∃ T, Symm (2*(d:ℤ)-1) T ∧
      euler q T = euler q (W - n*(P*Q-Pz)) ∧
      (∀ i < 2*(d:ℤ)-1, pc i Z = pc i T) ∧
      pc (2*(d:ℤ)-1) Z ≤ pc (2*(d:ℤ)-1) T := by
  let z : ℤ := 2*d-1
  let H := echo q (low z D)
  let R := W - n*(P*Q-Pz)
  have pq : Symm z (P*Q) := by
    rw [show z = 1+(2*d-2) by omega]
    exact (symm_projective isProj_lineClass).mul g.quad
  have zw : pc z D = 0 := by
    apply le_antisymm _ (g.nonneg z)
    apply (g.quotient z).trans
    rw [← g.quad.eqn,g.quadWL _ (by omega),g.proj _,ite_eq_right (by rw [Int.even_iff]; omega),map_zero,mul_zero]
  have lowD (i) (hi : i ≤ z) : pc i (low z D) = pc i D := by
    rcases hi.eq_or_lt with rfl|h
    · rw [low_pc,zw,ite_self]
    rw [low_pc,ite_eq_left h]
  have lo (i) (hi : i ≤ z) : pc i Z = pc i R + pc i H := by
    have quad : pc i (P*Q-Pz) = pc i (Q-1) := by
      rw [map_sub,pc_line_mul,map_sub,g.quadWL (i-2) (by omega),g.proj,g.proj,pc_one]
      simp only [Int.even_iff]
      split_ifs <;> first | omega | simp
    unfold R H
    rw [g.seq,map_add,map_sub,map_sub,pc_natCast_mul,pc_natCast_mul,quad,echo_pc,echo_pc,
      lowD i hi,lowD _ (by omega)]
  refine ⟨R + (H + reflect z H), ?_, ?_, ?_, ?_⟩
  · exact (g.smooth.sub ((pq.sub (symm_projective g.proj)).multiple n)).add (symmetrize z H)
  · rw [map_add,map_add,echo_reflect,echo_euler,add_zero,add_zero]
  · intro i hi
    rw [lo i hi.le,map_add,map_add,reflected,echo_pc q _ (2*z-i),low_pc,low_pc,
      ite_eq_right (by omega),ite_eq_right (by omega),zero_mul,zero_add,map_zero,add_zero]
  · have hn : 0 ≤ pc z H := by
      rw [echo_pc,lowD _ le_rfl,lowD _ (by omega),zw,zero_add]
      exact mul_nonneg (g.nonneg _) (eAtom_nonneg _)
    rw [lo z le_rfl,map_add,map_add,reflected,show 2*z-z=z by omega]
    exact add_le_add le_rfl (le_add_of_nonneg_right (by simpa using dual_mono hn))

end Blow

/-- Expected WL profile match up through the middle. -/
structure SectionWL (d : ℤ) (X Y : Profile) : Prop where
  x : Symm d X
  y : Symm d Y
  through : ∀ i < d, pc i Y = pc i (P*X)
  middle : pc d (P*X) ≤ pc d Y

/-- A test pencil: the section comparison,
arm comparison (union MV), blowup comparison;
and two point count conditions. -/
structure Test (q d n : ℕ) (X Y : Profile) : Prop
    extends SectionWL d X Y where
  rest : ∃ Z W Q Pz D,
    (∀ i < 2*(d:ℤ)-1, pc i (arms X Y) = pc i Z) ∧
    pc (2*(d:ℤ)-1) (arms X Y) ≤ pc (2*(d:ℤ)-1) Z ∧
    Blow q d n Z W Q Pz D ∧
    (∀ m > 0, ∃ a : ℕ,
      count q m (P * (W - n*(Q-1)) - Y^2) = a) ∧
    (∀ m > 0, (q : ℂ)^m * count q m Q - count q m Pz + 1 = ((q : ℂ)^m)^d)

def B (d : ℤ) (X Y : Profile) := pc d Y - pc (d-2) X - pc (d+2) X
def C (d : ℤ) (X : Profile) := pc (d+1) X - pc (d-1) X

lemma SectionWL.high (s : SectionWL d X Y) (hi : d < i) :
    pc i Y = pc i X + pc (i+2) X := by
  rw [← s.y.eqn,s.through _ (by omega),pc_line_mul,map_add,s.x.eqn,
    show 2*d-i-2=2*d-(i+2) by omega,s.x.eqn]

lemma SectionWL.opposite (s : SectionWL d X Y) :
    pc d X + pc (d+2) X ≤ pc d Y := by
  have h := dual_mono s.middle
  rwa [pc_line_mul,map_add,s.x,s.x,s.y,show 2*d-d=d by omega,show 2*d-(d-2)=d+2 by omega] at h

lemma SectionWL.pinch (s : SectionWL d X Y) :
    ∃ A, Y - P*A = stamp d (B d X Y) + stamp (d+1) (C d X) := by
  let A := low d X + (X-low (d+2) X) * stamp (-2) 1
  have a (i) : pc i A = if i < d then pc i X else pc (i+2) X := by
    rw [map_add,low_pc,pc_mul_stamp,map_sub,low_pc,sub_neg_eq_add,mul_one]
    split_ifs <;> first | omega | simp
  refine ⟨A,pc_ext fun i => ?_⟩
  rw [map_sub,pc_line_mul,a,a,map_add,pc_stamp,pc_stamp]
  rcases lt_trichotomy i d with h|rfl|h
  · rw [s.through _ h,pc_line_mul]
    split_ifs <;> first | omega | abel
  · unfold B
    split_ifs <;> first | omega | abel
  · rw [s.high h, sub_add_cancel]
    by_cases e : i = d+1
    · unfold C
      subst i
      rw [show d+1-2 = d-1 by omega]
      split_ifs <;> first | omega | abel
    · split_ifs <;> first | omega | abel

lemma center (d : ℤ) (U : Profile) (h : ∀ i, (i < d-1 ∨ d+2 < i) → pc i (P*U) = 0) :
    pc d (P*U) = pc (d+2) (P*U) := by
  have lo : pc (d-2) U = 0 := by
    by_contra ne
    have w := Finsupp.mem_support_iff.mpr (show U.coeff (d-2) ≠ 0 from ne)
    obtain ⟨k,hk,min⟩ := Finset.exists_min_image _ id ⟨_,w⟩
    have le : k ≤ d-2 := min _ w
    have z : pc (k-2) U = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => (show k-2 < k by omega).not_ge (min _ h))
    have eq := h k (.inl (by omega))
    rw [pc_line_mul,z,add_zero] at eq
    exact Finsupp.mem_support_iff.mp hk eq
  have hi : pc (d+2) U = 0 := by
    by_contra ne
    have w := Finsupp.mem_support_iff.mpr (show U.coeff (d+2) ≠ 0 from ne)
    obtain ⟨k,hk,max⟩ := Finset.exists_max_image _ id ⟨_,w⟩
    have le : d+2 ≤ k := max _ w
    have z : pc (k+2) U = 0 :=
      Finsupp.notMem_support_iff.mp (fun h => (show k < k+2 by omega).not_ge (max _ h))
    have eq := h (k+2) (.inr (by omega))
    rw [pc_line_mul,z,add_sub_cancel_right,zero_add] at eq
    exact Finsupp.mem_support_iff.mp hk eq
  rw [pc_line_mul,pc_line_mul,lo,hi,add_sub_cancel_right,add_zero,zero_add]

lemma central (d : ℤ) (B C : SC) (Δ U : Profile)
    (out : ∀ i, (i < 2*d-1 ∨ 2*d+1 < i) → pc i Δ = 0)
    (eq : P*U = Δ + (stamp d B + stamp (d+1) C)^2) :
    pc (2*d) Δ = C^2 - B^2 := by
  rw [sq (stamp d B + _), add_mul,mul_add,mul_add,
    stamp_mul,stamp_mul,stamp_mul,stamp_mul,
    show d+d=2*d by omega,show d+1+(d+1)=2*d+2 by omega] at eq
  have h (i) (hi : i < 2*d-1 ∨ 2*d+2 < i) : pc i (P*U) = 0 := by
    rw [eq]
    simp only [map_add,pc_stamp,out i (by omega)]
    split_ifs <;> first | omega | simp
  have c := center (2*d) U h
  rw [eq, show d+(d+1)=2*d+1 by omega, show d+1+d=2*d+1 by omega] at c
  rw [eq_sub_iff_add_eq,sq,sq]
  simpa [out (2*d+2) (by omega),
    show 2*d+2 ≠ 2*d+1 by omega] using c

lemma variance_loss {T : Profile} (s : SectionWL d X Y)
    (sym : Symm (2*d-1) T)
    (lo : ∀ i < 2*d-1, pc i (arms X Y) = pc i T)
    (mid : pc (2*d-1) (arms X Y) ≤ pc (2*d-1) T) :
    euler q (P*T - Y^2) ≤ euler q (stamp (2*d) ((C d X)^2-(B d X Y)^2)) := by
  let Δ := P*T - Y^2
  have symm : Symm (2*d) Δ := by
    refine Symm.sub ?_ ?_
    · rw [show 2*d = 1+(2*d-1) by omega]
      exact (symm_projective isProj_lineClass).mul sym
    · rw [sq,two_mul]
      exact s.y.mul s.y
  have gap (i) (hi : i < d) : pc i (Y-P*X) = 0 := by
    rw [map_sub,s.through _ hi,sub_self]
  have approx (i) (hi : i ≤ 2*d-1) : pc i Δ = pc i T - pc i (arms X Y) := by
    rw [show Δ = P*(T-arms X Y)-(Y-P*X)*(Y-P*X) by unfold Δ arms; ring,
      map_sub,pc_mul_zero gap gap (by omega),sub_zero,pc_line_mul,map_sub,map_sub,
      lo (i-2) (by omega),sub_self,add_zero]
  have under (i) (hi : i < 2*d-1) : pc i Δ = 0 := by
    rw [approx i hi.le,lo i hi,sub_self]
  have out (i) (hi : i < 2*d-1 ∨ 2*d+1 < i) : pc i Δ = 0 := by
    rcases hi with h|h
    · exact under _ h
    rw [← symm.eqn,under _ (by omega),map_zero]
  obtain ⟨A,e⟩ := s.pinch
  rw [← central _ _ _ Δ (T-arms A Y) out (by rw [← e]; unfold Δ arms; ring),
    ← sub_nonneg, ← map_sub]
  change 0 ≤ euler q (stamp _ _ - Δ)
  apply euler_nonneg
  · intro i hi
    rw [map_sub,pc_stamp]
    split
    · subst i; rw [sub_self]
    · rw [out i (by rw [Int.even_iff] at hi;omega),sub_self]
  · intro i hi
    rw [map_sub,pc_stamp,ite_eq_right (by rw [Int.odd_iff] at hi;omega),sub_nonpos]
    have h : 0 ≤ pc (2*d-1) Δ := by rw [approx _ le_rfl]; exact sub_nonneg.mpr mid
    rw [Int.odd_iff] at hi
    by_cases e : i = 2*d-1
    · exact e ▸ h
    by_cases e' : i = 2*d+1
    · rw [← symm.eqn,show 2*(2*d)-i=2*d-1 by omega]
      simpa using dual_mono h
    rw [out i (by omega)]

/-- Variance certificate from a test pencil. -/
lemma Test.certificate {d n : ℕ} (g : Test q d n X Y) (hq : 0 < q) :
    ∃ S : SC, B d X Y^2 - C d X^2 ≤ S ∧
      ∀ m > 0, (moment m S).re ≤ (2*n : ℝ)*q^m := by
  obtain ⟨Z,W,Q,Pz,D,lo,mid,b,varc,quad⟩ := g.rest
  obtain ⟨T,sym,e,lo',mid'⟩ := b.resolve
  have loss := variance_loss (q:=q) g.toSectionWL sym
    (fun i h => (lo i h).trans (lo' i h)) (mid.trans mid')
  rw [euler_stamp,amp_twice hq,zpow_natCast,
    Int.negOnePow_even _ (even_two_mul _),Units.val_one,Int.cast_one,mul_one] at loss
  have nz : (q : ℂ)^d ≠ 0 := by exact_mod_cast pow_ne_zero d hq.ne'
  let Δ := P*T-Y^2
  refine ⟨-(euler q Δ * eAtom ((q:ℂ)^d)⁻¹), ?_, ?_⟩
  · have ineq := mul_le_mul_of_nonneg_right loss (eAtom_nonneg ((q:ℂ)^d)⁻¹)
    rw [mul_assoc, ← map_mul,mul_inv_cancel₀ nz,map_one,mul_one] at ineq
    rw [← neg_sub]
    exact neg_le_neg ineq
  intro m hm
  obtain ⟨a,ha⟩ := varc m hm
  have point : count q m Δ + (1+(q:ℂ)^m)*(n*((q:ℂ)^m)^d) = a := by
    have changeT : count q m T = _ := congrArg (moment m) e
    rw [← ha,← quad m hm,map_sub,map_mul,changeT, ← count_def]
    simp only [map_sub,map_mul,map_natCast,map_one,count_line hq]
    ring
  rw [map_neg,map_mul,moment_eAtom, ← count_def,eq_sub_of_add_eq point,inv_pow,
    pow_right_comm (q:ℂ) d m]
  let L := (q:ℝ)^m
  have hl : 1 ≤ L := one_le_pow₀ (by exact_mod_cast hq)
  have hL := pow_pos (one_pos.trans_le hl) d
  rw [show -((a-(1+(q:ℂ)^m)*(n*((q:ℂ)^m)^d))*(((q:ℂ)^m)^d)⁻¹) =
      ((-((a-(1+L)*(n*L^d))*(L^d)⁻¹) : ℝ) : ℂ) by unfold L; push_cast; rfl,
    Complex.ofReal_re, ← neg_mul,neg_sub,mul_inv_le_iff₀ hL]
  apply (sub_le_self _ (by positivity)).trans
  calc
    _ ≤ (L+L)*(n*L^d) := mul_le_mul_of_nonneg_right (add_le_add_left hl _) (by positivity)
    _ = 2*n*L*L^d := by ring

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity
