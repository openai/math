module
public import OAI.NumberTheory.ShaFiniteness.Jets.Coordinates
public import OAI.NumberTheory.ShaFiniteness.Jets.Interpolation
public import OAI.NumberTheory.ShaFiniteness.Jets.Based

/-!

Approximate a regular bounded function in the coordinate by a
polynomial with coefficients simultaneously in the field of
definition and in the local integers. Use finite interpolation
with multiplicities throughout (instead of convergent power
series).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC FF Filter Polynomial Classical

variable {E : Geo} {K : Amb} {p : Nat.Primes} {e : ℂ ≃+* Cp p}
    {P Q : Pt} {f g : FF E}

namespace Disk

variable {D : Disk E (World.fin e)}

structure Clean (D : Disk E (World.fin e)) (K : Amb) (f : FF E) : Prop where
  based : f.Based K
  holds : D.Holds f 1

lemma Clean.reg (h : D.Clean K f) (hp : P ∈ D) : f.Reg P := h.holds.reg hp

lemma Clean.le (h : D.Clean K f) (hp : P ∈ D) : (World.fin e).v (f.eval P) ≤ 1 := h.holds.le hp

lemma Clean.eval (h : D.Clean K f) (hp : P ∈ D) (hP : P ∈ Defined E K) :
    f.eval P ∈ slice K e := ⟨h.based.eval hP, h.le hp⟩

lemma clean_constant {c} (hc : c ∈ slice K e) : D.Clean K (constant c) :=
  ⟨based_constant hc.1, holds_constant hc.2⟩

lemma Clean.sub (h : D.Clean K f) (k : D.Clean K g) : D.Clean K (f-g) :=
  ⟨h.based.sub k.based, (h.holds.sub k.holds).mono (by simp)⟩

lemma Clean.mul (h : D.Clean K f) (k : D.Clean K g) : D.Clean K (f*g) :=
  ⟨h.based.mul k.based, (h.holds.mul k.holds).mono (by simp)⟩

lemma clean_zero : D.Clean K 0 := by simpa using clean_constant (zero_mem _)

lemma Clean.neg (h : D.Clean K f) : D.Clean K (-f) := by simpa using clean_zero.sub h

def algebra (D : Disk E (World.fin e)) (K : Amb) : Subring (FF E) where
  carrier := Set.ofPred (D.Clean K)
  mul_mem' := Clean.mul
  one_mem' := show D.Clean K 1 by simpa using clean_constant (one_mem _)
  add_mem' := fun h k => by rw [← sub_neg_eq_add]; exact Clean.sub h (Clean.neg k)
  neg_mem' := Clean.neg
  zero_mem' := clean_zero

def read {R : Type*} [CommRing R] [Algebra ℂ R] (hp : P ∈ D)
    (A : Read E P R) : D.algebra K →+* R where
  toFun x := A.get x.val
  map_mul' x y := A.mul (Clean.reg x.property hp) (Clean.reg y.property hp)
  map_add' x y := A.add (Clean.reg x.property hp) (Clean.reg y.property hp)
  map_zero' := A.zero
  map_one' := A.one

def residue (E : Geo) (e : ℂ ≃+* Cp p) (P : Pt) : Disk E (.fin e) :=
  ⟨P,1,one_pos,by simp⟩

end Disk

/-- Residue disk with a shifted x coordinate. -/
structure Dial (E : Geo) (K : Amb) (e : ℂ ≃+* Cp p) where
  good : E.Good p
  center : Pt
  a : Pt
  defined : a ∈ Defined E K
  far : E.rho (.fin e) ((center+a)+(center+a)) = 1

namespace Dial

variable (L : Dial E K e)

def disk := Disk.residue E e L.center

lemma mem : L.center ∈ L.disk := L.disk.mem

lemma near (hp : P ∈ L.disk) : E.rho (World.fin e) (P-L.center) < 1 := hp

lemma sum_far (hp : P ∈ L.disk) (hq : Q ∈ L.disk) :
    E.rho (World.fin e) ((P+L.a)+(Q+L.a)) = 1 := by
  rw [show (P+L.a)+(Q+L.a) =
    ((L.center+L.a)+(L.center+L.a)) + ((P-L.center)+(Q-L.center)) by abel]
  mist only [L.far, L.near hp, L.near hq]

lemma rho (hp : P ∈ L.disk) : E.rho (World.fin e) (P+L.a) = 1 := by mist only [L.sum_far hp hp]

lemma ne (hp : P ∈ L.disk) : P+L.a ≠ 0 := by mist only [L.rho hp]

def coord := shift L.a (x E)

lemma eval (P) : L.coord.eval P = E.T.x (P+L.a) := by simp [coord]

lemma isometry (hp : P ∈ L.disk) (hq : Q ∈ L.disk) :
    (World.fin e).v (L.coord.eval P - L.coord.eval Q) = E.rho (World.fin e) (P-Q) := by
  rw [eval,eval]
  simpa [E.delta_good e L.good,L.rho hp,L.rho hq,L.sum_far hp hq] using
    E.chordal (World.fin e) (L.ne hp) (L.ne hq)

lemma clean : L.disk.Clean K L.coord := by
  refine ⟨(based_x K).shift L.defined, ?_, ?_⟩
  · exact fun hp => (reg_shift ..).mpr (reg_x (L.ne hp))
  intro P hp
  rw [eval, ← eval_x]
  mist only [x_upper E (World.fin e) (P+L.a), L.rho hp, E.slack_good e L.good]

def chart (hp : P ∈ L.disk) : Chart E P := by
  refine ⟨L.coord - constant (L.coord.eval P), ?_⟩
  rw [eval, coord, ← FF.algebraMap_eq, ← (shift L.a).commutes, ← map_sub, jump_shift]
  exact jump_dx E (by mist only [L.sum_far hp hp])

lemma reg (hp : P ∈ L.disk) (hq : Q ∈ L.disk) : (L.chart hp).t.Reg Q :=
  (L.clean.reg hq).sub (reg_constant ..)

lemma dist (hp : P ∈ L.disk) (hq : Q ∈ L.disk) :
    (World.fin e).v ((L.chart hp).t.eval Q) = E.rho (.fin e) (Q-P) := by
  simp only [chart, eval_sub (L.clean.reg hq) (reg_constant ..), eval_constant]
  exact L.isometry hq hp

lemma based (hp : P ∈ L.disk) (hP : P ∈ Defined E K) : (L.chart hp).Based K :=
  ⟨hP,L.clean.based.sub (based_constant (L.clean.based.eval hP))⟩

lemma tail (hp : P ∈ L.disk) (hf : L.disk.Holds f 1) :
    L.disk.Holds ((L.chart hp).tail f) 1 := by
  rw [Chart.tail, show (1:ℝ) = (World.fin e).loss 2 * 1 / 1 by simp]
  apply (hf.sub (Disk.holds_constant (hf.le hp))).over _ one_pos
  · intro b hb
    filter_upwards [L.disk.near, L.disk.far hb, L.disk.far (L.near hp)] with Q hq h h'
    rw [L.dist hp hq]
    change b < E.rho (.fin e) (Q-L.center) at h
    change _ < E.rho (.fin e) (Q-L.center) at h'
    rw [show Q-L.center = Q-P+(P-L.center) by abel] at h h'
    mist only [h,h']
  · intro Q hq
    rcases eq_or_ne Q P with rfl|hne
    · exact (L.chart hp).tail_reg (hf.reg hp)
    · apply ((hf.reg hq).sub (reg_constant ..)).over
      rw [jump_zero_iff, ← (World.fin e).v.pos_iff, L.dist hp hq]
      exact E.rho_pos _ (sub_ne_zero.mpr hne)

lemma lipschitz (hp : P ∈ L.disk) (hq : Q ∈ L.disk) (hf : L.disk.Holds f 1) :
    (World.fin e).v (f.eval Q - f.eval P) ≤ E.rho (.fin e) (Q-P) := by
  have h := L.tail hp hf
  rw [← eval_constant (E := E) Q (f.eval P),
    ← eval_sub (hf.reg hq) (reg_constant ..), ← (L.chart hp).tail_eq,
    eval_mul (h.reg hq) (L.reg hp hq), map_mul, L.dist hp hq]
  mist only [h.le hq]

lemma unit {f : L.disk.algebra K} (h : (World.fin e).v (f.val.eval L.center) = 1) :
    IsUnit f := by
  have hf : L.disk.Clean K f.val := f.property
  have he (Q) (hq : Q ∈ L.disk) : (World.fin e).v (f.val.eval Q) = 1 := by
    mist only [h, L.near hq, L.lipschitz L.mem hq hf.holds]
  have hj (Q) (hq : Q ∈ L.disk) : f.val.Jump Q 0 :=
    jump_zero_iff.mpr ((World.fin e).v.pos_iff.mp (by rw [he Q hq]; exact one_pos))
  have hg : L.disk.Clean K f.val⁻¹ :=
    ⟨hf.based.inv, fun hq => (hj _ hq).inv.reg, fun hq => by simp [he _ hq]⟩
  exact IsUnit.of_mul_eq_one ⟨_,hg⟩ (Subtype.ext (mul_inv_cancel₀ (hj _ L.mem).ne))

lemma clean_tail (hp : P ∈ L.disk) (hP : P ∈ Defined E K) (hf : L.disk.Clean K f) :
    L.disk.Clean K ((L.chart hp).tail f) :=
  ⟨(hf.based.sub (based_constant (hf.based.eval hP))).div (L.based hp hP).t, L.tail hp hf.holds⟩

lemma newton (s : Multiset Pt)
    (hs : ∀ P ∈ s, P ∈ L.disk ∧ P ∈ Defined E K)
    (hf : L.disk.Clean K f) :
    ∃ g ∈ polys (slice K e), ∀ Q ∈ L.disk, (f - aeval L.coord g).Van Q (s.count Q) := by
  induction s using Multiset.induction generalizing f with
  | empty =>
    exact ⟨0,zero_mem _,fun Q hq => by simpa using hf.reg hq⟩
  | cons P s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hs
    obtain ⟨⟨hp,hP⟩,hs⟩ := hs
    obtain ⟨g,hg,h⟩ := ih hs (L.clean_tail hp hP hf)
    refine ⟨C (f.eval P) + g * (X-C (L.coord.eval P)),
      add_mem (polys.c (hf.eval hp hP)) (mul_mem hg (sub_mem polys.x
        (polys.c (L.clean.eval hp hP)))), ?_⟩
    intro Q hq
    rw [map_add, map_mul, map_sub, aeval_X, aeval_C, aeval_C, ← sub_sub,
      FF.algebraMap_eq, ← (L.chart hp).tail_eq]
    change (_ - _ * (L.chart hp).t).Van _ _
    rw [← sub_mul, Multiset.count_cons]
    split
    · subst Q
      simpa using (h P hp).mul (L.chart hp).van
    · simpa using (h Q hq).mul_left (L.reg hp hq)

variable {I : Type*} [Finite I] {z : I → Pt}

lemma through (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hf : L.disk.Clean K f) (k : ℕ) :
    ∃ g ∈ polys (slice K e), ∀ i, (f - aeval L.coord g).Van (z i) k := by
  let s := (Set.finite_range z).toFinset
  have mem (P) : P ∈ s.val ↔ P ∈ Set.range z := by simp [s]
  obtain ⟨g,hg,h⟩ := L.newton (k • s.val) (by
    intro P hp
    obtain ⟨i,rfl⟩ := (mem P).mp (Multiset.mem_nsmul.mp hp).2
    exact ⟨hz i,hd i⟩) hf
  refine ⟨g,hg,fun i => (h _ (hz i)).mono ?_⟩
  rw [Multiset.count_nsmul, Int.ofNat_le]
  exact Nat.le_mul_of_pos_right _ (Multiset.count_pos.mpr ((mem _).mpr ⟨i,rfl⟩))

lemma through_eval (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hf : L.disk.Clean K f) :
    ∃ g ∈ polys (slice K e), ∀ i, f.eval (z i) = g.eval (L.coord.eval (z i)) := by
  obtain ⟨g,hg,h⟩ := L.through hz hd hf 1
  refine ⟨g,hg,fun i => ?_⟩
  have hc := L.clean.reg (hz i)
  simpa only [eval_poly hc] using (eval_eq_iff (hf.reg (hz i)) (hc.poly g)).mpr (h i)

lemma through_read (hz : ∀ i, z i ∈ L.disk) (hd : ∀ i, z i ∈ Defined E K)
    (hf : L.disk.Clean K f) (k : ℕ) :
    ∃ g ∈ polys (slice K e), ∀ i (A : Read E (z i) (Jet k ℂ)),
      A.get f = aeval (A.get L.coord) g := by
  obtain ⟨g,hg,h⟩ := L.through hz hd hf k
  refine ⟨g,hg,fun i A => ?_⟩
  have hc := L.clean.reg (hz i)
  rw [← A.poly hc, ← sub_eq_zero, ← A.sub (hf.reg (hz i)) (hc.poly _)]
  exact A.vanish (h i)

end Dial

end OAI.NumberTheory.ShaFiniteness.Jets
