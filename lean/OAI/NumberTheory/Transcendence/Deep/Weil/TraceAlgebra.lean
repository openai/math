module

public import OAI.NumberTheory.Transcendence.Deep.Weil.Coh

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Injective Surjective)

namespace OAI.NumberTheory.Transcendence.Deep.Weil.Coh

variable {A H : Coh} {n i j k : ℤ}

/-- Evaluate an equality of maps. -/
lemma action {f g : A ⟶ H} (e : f = g) (x : A.M i) :
    f.app i x = g.app i x := by rw [e]

lemma cancel {f : A ⟶ H} {g : H ⟶ A} (e : f ≫ g = 𝟙 A) (x : A.M i) :
    g.app i (f.app i x) = x := action e x

/-! ## Diagonal tensor -/

def basis (A : Coh) (i : ℤ) := Module.finBasis ℂ (A.M i)

namespace Orient

variable (o : Orient A n) (l r : A ⟶ H)

/-- Poincaré dual basis. -/
def dual (i : ℤ) (s : Fin (Module.finrank ℂ (A.M i))) : A.M (n-i) :=
  (o.right (by omega) ((A.basis i).coord s)).choose

lemma dual_spec (x : A.M i) (s) :
    o.vol (A.cup (by omega) x (o.dual i s)) = (A.basis i).repr x s :=
  (o.right _ ((A.basis i).coord s)).choose_spec x

lemma sum_dual (y : A.M (n-i)) :
    ∑ s, o.vol (A.cup (by omega) (A.basis i s) y) • o.dual i s = y := by
  refine o.ext (show i+(n-i)=n by omega) fun x => ?_
  simp only [map_sum, map_smul, dual_spec]
  conv => rhs; rw [← (A.basis i).sum_repr x]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def part (i : ℤ) : H.M n :=
  ∑ s, H.cup (by omega) (l.app _ (o.dual i s)) (r.app _ (A.basis i s))

def diagonal : H.M n := ∑ᶠ i, o.part l r i

lemma support : (Function.support (o.part l r)).Finite := by
  refine (Finset.finite_toSet A.degrees).subset fun i hi => ?_
  by_contra hn
  have := vanishes hn
  exact hi (Finset.sum_eq_zero fun s _ => by rw [Subsingleton.elim (A.basis i s) 0]; simp)

/-- Sliding a factor across the diagonal tensor. -/
lemma slide_part {a : ℤ} (h : k+n=a) (e : j+k=i) (x : A.M k) :
    H.cup h (l.app _ x) (o.part l r i) =
      H.cup (by omega) (o.part l r j) (r.app _ x) := by
  calc
    _ = ∑ s, ∑ u, (A.basis i).repr (A.cup e (A.basis j u) x) s •
        H.cup (by omega) (l.app _ (o.dual j u)) (r.app _ (A.basis i s)) := by
      rw [part, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [rassoc (show k+(n-i)=n-j by omega), ← Hom.map_cup,
        ← o.sum_dual (A.cup _ x (o.dual i s)), map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [rassoc e, dual_spec, map_smul, map_smul, LinearMap.smul_apply]
    _ = _ := by
      rw [Finset.sum_comm, part, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [H.assoc _ e, ← Hom.map_cup]
      conv => rhs; rw [← (A.basis i).sum_repr (A.cup e (A.basis j u) x)]
      simp only [map_sum, map_smul]

lemma slide (even : Even n) (h : k+n=i) (x : A.M k) :
    H.cup h (l.app _ x) (o.diagonal l r) =
      H.cup h (r.app _ x) (o.diagonal l r) := by
  rw [diagonal, map_finsum _ (support ..), map_finsum _ (support ..),
    ← finsum_comp_equiv (Equiv.addRight k)]
  exact finsum_congr fun j =>
    (o.slide_part l r h (show j+k=j+k from rfl) x).trans (comm_even even ..)

variable {l r}

/-- Multiplication by the diagonal tensor descends through pullback
to the diagonal. -/
lemma cup_diagonal (even : Even n) (p : Product l r)
    {Δ : H ⟶ A} (hl : l ≫ Δ = 𝟙 A) (hr : r ≫ Δ = 𝟙 A)
    (h : k+n=i) (x : H.M k) :
    H.cup h x (o.diagonal l r) =
      H.cup h (l.app _ (Δ.app _ x)) (o.diagonal l r) := by
  induction x using p.induction with
  | zero => simp
  | add _ _ h g => simp only [map_add, LinearMap.add_apply]; exact congrArg₂ _ h g
  | cup j x y =>
    rw [Hom.map_cup, cancel hl, cancel hr, Hom.map_cup,
      H.assoc _ rfl, ← slide _ _ _ even]
    exact rassoc _ _ _ _ _ _

lemma sign (even : Even n) : ((n-i)*i).negOnePow = i.negOnePow := by
  rcases Int.even_or_odd i with e|o
  · rw [Int.negOnePow_even _ e, Int.negOnePow_even _ (e.mul_left _)]
  · rw [Int.negOnePow_odd _ o, Int.negOnePow_odd _ ((even.sub_odd o).mul o)]

/-- Trace as pairing with the diagonal tensor. -/
lemma trace (even : Even n)
    {σ : H ⟶ A} {f : A ⟶ A} (hl : l ≫ σ = 𝟙 A) (hr : r ≫ σ = f) :
    o.vol (σ.app _ (o.diagonal l r)) = eTrace f := by
  rw [diagonal, ← LinearMap.comp_apply, map_finsum _ (support ..)]
  refine finsum_congr fun i => ?_
  rw [part, map_sum, LinearMap.trace_eq_matrix_trace ℂ (A.basis i), Matrix.trace,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have he : σ.app i (r.app i (A.basis i s)) = f.app i (A.basis i s) :=
    action hr _
  rw [LinearMap.comp_apply, Hom.map_cup, cancel hl, he,
    A.comm, sign even, map_zsmul, dual_spec, Matrix.diag_apply, LinearMap.toMatrix_apply]

end Orient

/-! ## Support -/

/-- A class supported on a subvariety (annihilates the restriction kernel). -/
def Supported (ρ : A ⟶ H) (x : A.M i) : Prop :=
  ∀ {j k : ℤ} (h : j+i=k) (y : A.M j), ρ.app _ y = 0 → A.cup h y x = 0

lemma Supported.pull {B E : Coh} {a : A ⟶ H} {b : A ⟶ B} {c : H ⟶ E} {d : B ⟶ E}
    (mv : ShortMV a b c d) {x : A.M i} (hx : Supported a x) :
    Supported d (b.app _ x) := by
  intro j k h y hy
  obtain ⟨y,hy₁,rfl⟩ := mv.pull y hy
  rw [← Hom.map_cup, hx h y hy₁, map_zero]

/-- A formal Gysin argument for divisors. -/
lemma factor (hA : A.PD n) (hH : H.PD (n-2))
    {ρ : A ⟶ H} (s : ∀ j, Surjective (ρ.app j))
    {x : A.M i} (hx : Supported ρ x) :
    ∃ (e : A.M 2) (u : A.M (i-2)), Supported ρ e ∧ x = A.cup (by omega) u e := by
  obtain ⟨o⟩ := hA
  obtain ⟨p⟩ := hH
  obtain ⟨e,he⟩ := o.right (sub_add_cancel n 2) (p.vol ∘ₗ ρ.app _)
  obtain ⟨t,ht⟩ := (ρ.app (n-i)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (s _))
  obtain ⟨u,hu⟩ := p.right (show (n-i)+(i-2)=n-2 by omega)
    (o.vol ∘ₗ (A.cup (by omega)).flip x ∘ₗ t)
  obtain ⟨u,rfl⟩ := s _ u
  refine ⟨e,u,?_,o.ext (sub_add_cancel n i) fun y => ?_⟩
  · intro j k h y hy
    refine o.zero (sub_add_cancel n k) fun z => ?_
    rw [rassoc (show (n-k)+j=n-2 by omega), he, LinearMap.comp_apply, Hom.map_cup,
      hy, map_zero, map_zero]
  · rw [rassoc (show (n-i)+(i-2)=n-2 by omega), he, LinearMap.comp_apply, Hom.map_cup,
      hu, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    apply congrArg o.vol
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    apply hx
    rw [map_sub, ← LinearMap.comp_apply (ρ.app _) t, ht, LinearMap.id_apply, sub_self]

/-! ## Trace configuration -/

/-- A graph and its lift to blowups. -/
structure Graph {B C : Coh} (l r : A ⟶ H) (b : H ⟶ B) (π : A ⟶ C)
    (f : A ⟶ A) where
  σ : H ⟶ A
  left : l ≫ σ = 𝟙 A
  right : r ≫ σ = f
  Γ : B ⟶ C
  lift : b ≫ Γ = σ ≫ π

/-- Algebraic configuration for a trace argument with fixed-point set ι. -/
structure TraceData (d : ℕ) (f : A ⟶ A) (ι : Type) where
  large : 5 ≤ d
  pA : A.PD (2*d)
  -- product
  H : Coh
  l : A ⟶ H
  r : A ⟶ H
  prod : Product l r
  Δ : H ⟶ A
  left : l ≫ Δ = 𝟙 A
  right : r ≫ Δ = 𝟙 A
  -- blowup of diagonal
  B : Coh
  E : Coh
  b : H ⟶ B
  a : A ⟶ E
  j : B ⟶ E
  mvΔ : ShortMV Δ b a j
  pB : B.PD (4*d)
  pE : E.PD (4*d - 2)
  -- blowup of fixed points
  N : Coh
  C : Coh
  J : Coh
  n : A ⟶ N
  π : A ⟶ C
  exc : N ⟶ J
  ρ : C ⟶ J
  mv : ShortMV n π exc ρ
  pN : N.PD 0
  hl : ∃ z, J.LClass (d-1) z
  part : ι → Coh
  res : ∀ P, J ⟶ part P
  union : DisjointUnion res
  -- graph
  g : Graph l r b π f
  h : A.M 2
  killed : f.app 2 h = 0
  detect (i : ℤ) : i ≤ 4 → Injective (A.cup (show 2+i=2+i from rfl) h)
  -- constant graphs
  pt : ι → (A ⟶ A)
  trace_pt (P) : eTrace (pt P) = 1
  pt_high (P) (i : ℤ) : 0 < i → (pt P).app i = 0
  G : ∀ P, Graph l r b π (pt P)
  here (P) : g.Γ ≫ ρ ≫ res P = (G P).Γ ≫ ρ ≫ res P
  away (P Q) : Q ≠ P → ((G P).Γ ≫ ρ ≫ res Q).app 2 = 0

namespace TraceData

variable {d : ℕ} {f : A ⟶ A} {ι : Type} (T : TraceData d f ι)

lemma factor_delta (o : Orient A (2*d)) :
    ∃ (e : T.B.M 2) (u : T.B.M (2*d-2)), Supported T.j e ∧
      T.b.app _ (o.diagonal T.l T.r) = T.B.cup (by omega) u e := by
  refine factor T.pB T.pE (fun i => T.mvΔ.onto fun x => ⟨_, cancel T.left x⟩)
    (Supported.pull T.mvΔ fun {i k} h y hy => ?_)
  rw [o.cup_diagonal (even_two_mul _) T.prod T.left T.right, hy, map_zero,
    map_zero, LinearMap.zero_apply]

lemma inj (i : ℤ) : Injective (T.π.app i) := by
  have := T.large
  exact T.mv.inj T.pA (T.pN.high (by omega)) i

lemma onto (hi : 0 < i) : Surjective (T.ρ.app i) := by
  have := T.pN.high hi
  exact T.mv.onto fun x => ⟨0, Subsingleton.elim _ _⟩

/-- Detect low-degree classes by restriction and multiplication by h. -/
lemma ext_low (hi : i ≤ 4) (x : T.C.M i)
    (he : T.C.cup rfl (T.π.app _ T.h) x = 0)
    (hr : ∀ P, (T.res P).app _ (T.ρ.app _ x) = 0) : x = 0 := by
  have hx : T.ρ.app _ x = 0 :=
    (T.union i).1 (funext fun P => (hr P).trans (map_zero ((T.res P).app i)).symm)
  obtain ⟨y,_,rfl⟩ := T.mv.pull x hx
  have : y = 0 := T.detect i hi (T.inj _ (by rw [Hom.map_cup, he, map_zero, map_zero]))
  rw [this, map_zero]

variable {e : T.B.M 2} (he : Supported T.j e)
include he

lemma kill {f' : A ⟶ A} (g' : Graph T.l T.r T.b T.π f') (w : i+2=k)
    (x : A.M i) (hx : f'.app _ x = 0) :
    T.C.cup w (T.π.app _ x) (g'.Γ.app _ e) = 0 := by
  -- e annihilates differences of the two factors.
  let y := T.l.app _ x - T.r.app _ x
  have hy : T.Δ.app _ y = 0 := by rw [map_sub, cancel T.left, cancel T.right, sub_self]
  have hz : g'.σ.app _ y = x := by
    have h : g'.σ.app _ (T.r.app _ x) = 0 := (action g'.right x).trans hx
    rw [map_sub, cancel g'.left, h, sub_zero]
  have hw : g'.Γ.app _ (T.b.app _ y) = T.π.app _ x :=
    (action g'.lift y).trans (congrArg _ hz)
  rw [← hw, ← Hom.map_cup, he w _ (by rw [← T.mvΔ.comm, hy, map_zero]), map_zero]

lemma kill_pt (P) (w : i+2=k) (x : A.M i) (hi : 0 < i) :
    T.C.cup w (T.π.app _ x) ((T.G P).Γ.app _ e) = 0 :=
  T.kill he _ w _ (by rw [T.pt_high P i hi, LinearMap.zero_apply])

omit he in
lemma off {P Q} (h : Q ≠ P) :
    (T.res Q).app _ (T.ρ.app _ ((T.G P).Γ.app _ e)) = 0 :=
  DFunLike.congr_fun (T.away _ _ h) e

lemma sum_exc [Fintype ι] :
    T.g.Γ.app _ e = ∑ P, (T.G P).Γ.app _ e := by
  refine sub_eq_zero.mp (T.ext_low (by decide) _ ?_ fun P => ?_)
  · rw [map_sub, T.kill he _ _ _ T.killed, map_sum,
      Finset.sum_eq_zero (fun P _ => T.kill_pt he P _ _ (by decide)), sub_self]
  · rw [map_sub, map_sub, map_sum, map_sum, Finset.sum_eq_single_of_mem P
      (Finset.mem_univ _) (fun Q _ h => T.off h.symm), sub_eq_zero]
    exact action (T.here P) e

lemma localized_low (P) (x : T.C.M 2)
    (hx : (T.res P).app _ (T.ρ.app _ x) = 0) :
    T.C.cup rfl x ((T.G P).Γ.app _ e) = 0 := by
  refine T.ext_low (by decide) _ ?_ fun Q => ?_
  · rw [rassoc rfl, comm_even (by decide : Even (2:ℤ)), T.C.assoc _ rfl,
      T.kill_pt he P _ _ (by decide), map_zero]
  · rw [Hom.map_cup, Hom.map_cup]
    by_cases h : Q = P
    · rw [h, hx, map_zero, LinearMap.zero_apply]
    · rw [T.off h, map_zero]

lemma localized (P) (x : T.C.M (2*d-2))
    (hx : (T.res P).app _ (T.ρ.app _ x) = 0) :
    T.C.cup (sub_add_cancel _ _) x ((T.G P).Γ.app _ e) = 0 := by
  classical
  have := T.large
  -- Factor the restriction into positives, first factor vanishing at P.
  obtain ⟨z,L⟩ := T.hl
  have w : 2+(2*d-4) = 2*(d:ℤ)-2 := by omega
  obtain ⟨y,hy⟩ := L.surj w (by omega) (T.ρ.app _ x)
  obtain ⟨y,rfl⟩ := T.onto (by omega) y
  obtain ⟨a,ha⟩ := (T.union 2).2 (fun Q => if Q = P then 0 else (T.res Q).app _ z)
  obtain ⟨a,rfl⟩ := T.onto (by decide) a
  have hz : (T.res P).app _ (T.ρ.app _ a) = 0 := by simpa using congrFun ha P
  have hr : T.ρ.app _ (T.C.cup w a y) = T.ρ.app _ x := by
    rw [Hom.map_cup]
    apply (T.union _).1
    funext Q
    rw [LinearMap.pi_apply, LinearMap.pi_apply]
    rw [Hom.map_cup]
    by_cases h : Q = P
    · subst Q
      rw [hz,hx,map_zero,LinearMap.zero_apply]
    · have heq : (T.res Q).app _ (T.ρ.app _ a) = (T.res Q).app _ z := by
        simpa [h] using congrFun ha Q
      rw [heq, ← Hom.map_cup, hy]
  -- Thus x is a factored term plus a pullback; both vanish against e at P.
  obtain ⟨v,_,hv⟩ := T.mv.pull (x - T.C.cup w a y) (by rw [map_sub, hr, sub_self])
  rw [← eq_sub_iff_add_eq.mp hv, map_add, LinearMap.add_apply,
    T.kill_pt he P _ _ (by omega), zero_add, comm_even (by decide : Even (2:ℤ)),
    T.C.assoc _ rfl, T.localized_low he P a hz, map_zero]

lemma local_delta [Fintype ι] (u : T.B.M (2*d-2)) :
    T.g.Γ.app _ (T.B.cup (sub_add_cancel _ _) u e) =
      ∑ P, (T.G P).Γ.app _ (T.B.cup (sub_add_cancel _ _) u e) := by
  rw [Hom.map_cup, T.sum_exc he, map_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Hom.map_cup, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
  refine T.localized he P _ ?_
  rw [map_sub,map_sub,sub_eq_zero]
  exact action (T.here P) u

omit he

lemma diagonal_eq [Fintype ι] (o : Orient A (2*d)) :
    T.g.σ.app _ (o.diagonal T.l T.r) = ∑ P, (T.G P).σ.app _ (o.diagonal T.l T.r) := by
  obtain ⟨e,u,he,hδ⟩ := T.factor_delta o
  apply T.inj
  rw [map_sum]
  have h := T.local_delta he u
  rw [← hδ] at h
  exact (action T.g.lift _).symm.trans (h.trans
    (Finset.sum_congr rfl fun P _ => action (T.G P).lift _))

include T in
theorem trace [Finite ι] : eTrace f = Nat.card ι := by
  let := Fintype.ofFinite ι
  obtain ⟨o⟩ := T.pA
  rw [← o.trace (even_two_mul _) T.g.left T.g.right, T.diagonal_eq, map_sum]
  calc
    _ = ∑ _ : ι, (1:ℂ) := Finset.sum_congr rfl fun P _ =>
      (o.trace (even_two_mul _) (T.G P).left (T.G P).right).trans (T.trace_pt P)
    _ = _ := by simp [Nat.card_eq_fintype_card]

end TraceData

end OAI.NumberTheory.Transcendence.Deep.Weil.Coh
