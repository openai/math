module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Projectivization

/-!
# Power-basis calculations for Newton classes

Here is the key algebra behind additivity. When adding a line of first
Chern class c to E, we have a restriction from the projective bundle
of the sum to the projective bundle of E; and a restriction to the
base along a section, sending the hyperplane class to c.

Taking the trace of multiplication by the i-th power of the hyperplane
class, it follows its expected additivity (difference = c^i) holds
upon multiplying by a resultant Δ, monic in c of degree rank(E).
Then use an auxiliary projective bundle of high enough rank for
Δ to cancel in low degrees.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Newton

section Frame

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

structure Frame (R S : Type*) [CommRing R] [CommRing S] (n : ℕ) where
  pb : R →+* S
  h : S
  bij : Function.Bijective (fun a : Fin n → R => ∑ j, h^j.val * pb (a j))

namespace Frame

variable (f : Frame R S n)

def equiv : (Fin n → R) ≃+ S where
  toEquiv := .ofBijective _ f.bij
  map_add' a b := by
    change (∑ j, f.h^j.val * f.pb ((a+b) j)) = _
    simp [mul_add, Finset.sum_add_distrib]

def pr (j : Fin n) : S →+ R where
  toFun x := f.equiv.symm x j
  map_zero' := by simp
  map_add' _ _ := by simp

lemma expansion (x : S) :
    ∑ j, f.h^j.val * f.pb (f.pr j x) = x :=
  f.equiv.apply_symm_apply x

lemma pr_eq (x : S) (a : Fin n → R) (e : ∑ j, f.h^j.val * f.pb (a j) = x) (j) :
    f.pr j x = a j :=
  congrFun (f.bij.injective ((f.expansion x).trans e.symm)) j

lemma pr_pb_mul (j : Fin n) (r : R) (x : S) :
    f.pr j (f.pb r * x) = r * f.pr j x := by
  refine f.pr_eq _ (fun k => r * f.pr k x) ?_ j
  nth_rw 2 [← f.expansion x]
  simp only [map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm ..

lemma pr_mul_pb (j : Fin n) (x : S) (r : R) :
    f.pr j (x * f.pb r) = f.pr j x * r := by
  rw [mul_comm, pr_pb_mul, mul_comm]

lemma pr_pow (j : Fin n) (m : ℕ) (hm : m < n) :
    f.pr j (f.h^m) = if j.val = m then 1 else 0 := by
  apply f.pr_eq _ (fun k => if k.val = m then 1 else 0)
  rw [Finset.sum_eq_single ⟨m,hm⟩] <;> simp_all
  intro b hb e
  exact (hb (Fin.ext e)).elim

/-- Trace of multiplication by a power. -/
def t (i : ℕ) : R := ∑ j, f.pr j (f.h^(i+j.val))

/-- Coefficients of the monic relation. -/
def b (j : Fin n) : R := f.pr j (f.h^n)

lemma nat {R' S' : Type*} [CommRing R'] [CommRing S']
    (g : Frame R' S' n) (u : R →+* R') (v : S →+* S')
    (h : v f.h = g.h) (sq : ∀ x, v (f.pb x) = g.pb (u x)) :
    (∀ i, u (f.t i) = g.t i) ∧ ∀ j, u (f.b j) = g.b j := by
  have H (a : ℕ) (j : Fin n) : u (f.pr j (f.h^a)) = g.pr j (g.h^a) := by
    refine (g.pr_eq _ (fun j => u (f.pr j (f.h^a))) ?_ j).symm
    simpa only [map_sum, map_mul, map_pow, sq, h] using congrArg v (f.expansion (f.h^a))
  simp only [t, map_sum, b, H, implies_true, and_self]

section Res

variable {T : Type*} [CommRing T]
  (g : Frame R T (n+1))
  (res : T →+* S) (hr : res g.h = f.h) (rp : ∀ x, res (g.pb x) = f.pb x)

def elt : T :=
  g.h^n - ∑ j, g.h^j.val * g.pb (f.b j)

include hr rp

lemma res_elt : res (f.elt g) = 0 := by
  simp only [elt, b, map_sub, map_sum, map_mul, map_pow, hr, rp]
  rw [f.expansion, sub_self]

lemma pr_res (j : Fin n) (x : T) :
    f.pr j (res x) = g.pr j.castSucc x + f.b j * g.pr (Fin.last _) x := by
  nth_rw 1 [← g.expansion x, Fin.sum_univ_castSucc]
  simp only [map_add, map_sum, map_mul, map_pow, hr, rp, Fin.val_castSucc, Fin.val_last,
    pr_mul_pb]
  rw [Finset.sum_eq_single j]
  · rw [pr_pow _ _ _ j.isLt, ite_eq_left rfl, one_mul]
    rfl
  · intro k _ h
    rw [pr_pow _ _ _ k.isLt, ite_eq_right (mt Fin.ext (Ne.symm h)), zero_mul]
  · simp

lemma kernel (x : T) (hx : res x = 0) :
    x = f.elt g * g.pb (g.pr (Fin.last _) x) := by
  have e (j : Fin n) : g.pr j.castSucc x = -(f.b j * g.pr (Fin.last _) x) := by
    rw [eq_neg_iff_add_eq_zero, ← f.pr_res g res hr rp, hx, map_zero]
  nth_rw 1 [← g.expansion x, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, e, map_neg, map_mul, mul_neg, ← mul_assoc,
    Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [add_comm, ← sub_eq_add_neg, ← sub_mul]
  rfl

lemma trace_diff (i : ℕ) :
    g.t i - f.t i = g.pr (Fin.last _) (g.h^i * f.elt g) := by
  have e (j : Fin n) :
      f.pr j (f.h^(i+j.val)) =
        g.pr j.castSucc (g.h^(i+j.val)) + g.pr (Fin.last _) (g.h^(i+j.val)) * f.b j := by
    rw [mul_comm, ← f.pr_res g res hr rp, map_pow res, hr]
  rw [t, t, Fin.sum_univ_castSucc]
  simp only [e, Finset.sum_add_distrib, Fin.val_castSucc, Fin.val_last, add_sub_add_left_eq_sub,
    elt, mul_sub, Finset.mul_sum, ← mul_assoc, ← pow_add, map_sub, map_sum, pr_mul_pb]

lemma annihilate (ev : T →+* R) (c : R)
    (he : ev g.h = c) (ep : ∀ x, ev (g.pb x) = x) (i : ℕ) :
    (c^n - ∑ j, c^j.val * f.b j) * (g.t i - f.t i - c^i) = 0 := by
  have e : ev (f.elt g) = c^n - ∑ j, c^j.val * f.b j := by
    simp [elt, he, ep]
  rw [← e, mul_sub, sub_eq_zero, mul_comm _ (c^i), ← he, ← map_pow, ← map_mul,
    trace_diff _ _ res hr rp, ← ep (g.pr _ _), ← map_mul]
  exact congrArg ev (f.kernel g res hr rp _ (by rw [map_mul, f.res_elt g res hr rp, mul_zero])).symm

end Res

/-- Cancellation in low degrees. -/
lemma cancel (x : S) (m : ℕ) (low : ∀ j : Fin n, n ≤ m + j.val → f.pr j x = 0)
    (b : Fin m → R)
    (hx : (f.h^m - ∑ j, f.h^j.val * f.pb (b j)) * x = 0) : x = 0 := by
  classical
  rw [sub_mul, sub_eq_zero, Finset.sum_mul] at hx
  by_contra e
  have nt : (Finset.univ.filter fun j => f.pr j x ≠ 0).Nonempty := by
    by_contra! z
    refine e ((f.expansion x).symm.trans (Finset.sum_eq_zero fun j _ => ?_))
    have : f.pr j x = 0 := by simpa using Finset.filter_eq_empty_iff.mp z (Finset.mem_univ j)
    rw [this, map_zero, mul_zero]
  obtain ⟨j,hj,last⟩ := Finset.exists_max_image _ Fin.val nt
  have nz := (Finset.mem_filter.mp hj).2
  have hlt : m+j.val < n := lt_of_not_ge (mt (low j) nz)
  let k : Fin n := ⟨m+j.val, hlt⟩
  have hk : k.val = m+j.val := rfl
  have move (i : ℕ) (hi : i ≤ m) :
      f.pr k (f.h^i * x) = if i = m then f.pr j x else 0 := by
    nth_rw 1 [← f.expansion x, Finset.mul_sum]
    simp only [← mul_assoc, ← pow_add, map_sum, pr_mul_pb]
    rw [Finset.sum_eq_single j]
    · rw [pr_pow _ _ _ (by omega)]
      split_ifs
      · rw [one_mul]
      · omega
      · omega
      · rw [zero_mul]
    · intro z hz h
      by_cases e : f.pr z x = 0
      · rw [e, mul_zero]
      have := last z (Finset.mem_filter.mpr ⟨hz,e⟩)
      rw [pr_pow _ _ _ (by omega), ite_eq_right (by omega), zero_mul]
    · simp
  have eq := congrArg (f.pr k) hx
  rw [move m le_rfl, ite_eq_left rfl, map_sum, Finset.sum_eq_zero] at eq
  · exact nz eq
  · intro i _
    rw [mul_right_comm, pr_mul_pb, move _ i.isLt.le, ite_eq_right i.isLt.ne, zero_mul]

end Frame

end Frame

open AlgebraicGeometry CategoryTheory

universe u
variable {k R : Type} [CommRing k] [CommRing R]
    {H : Coh.{u} k R} {c : H.C1} {good : SchFT k → Prop}
    {X X' : SchFT k} {n : ℕ}

structure ProjData (X : SchFT k) (E : SheafM X.X) (n : ℕ) where
  P : SchFT k
  π : P ⟶ X
  L : P.X.Line
  pb : SmoothProjectiveBundle E n π.hom L

namespace ProjData

variable {E : SheafM X.X} (p : ProjData X E n)
  (hb : H.Splitting c good) (hx : good X)

include hb hx

lemma ok : good p.P :=
  letI := p.pb.smooth
  letI := p.pb.proj
  hb.stable hx p.π

def frame : Frame (H.Ev X) (H.Ev p.P) n where
  pb := (hb.pullEvHom (p.ok hb hx) hx p.π).toRingHom
  h := H.inclEv _ 1 (c _ p.L)
  bij := hb.pbfEv_bijective hx (p.ok hb hx) p.π p.pb.family

/-- Trace in the indicated degree. -/
def tr (i : ℕ) : H.g X (2*i) :=
  H.projEv _ i ((p.frame hb hx).t i)

lemma total (x : H.Ev p.P) :
    H.pbfTotal p.π n (c _ p.L) (fun j => H.ofEv _ ((p.frame hb hx).pr j x)) =
      H.ofEv _ x := by
  rw [← H.ofEv_pbfEv]
  exact congrArg _ ((p.frame hb hx).expansion x)

lemma proj_pr (j : Fin n) {i : ℤ} (x : H.g p.P (2*i)) (d : ℤ) (hd : d+j.val ≠ i) :
    H.projEv X d ((p.frame hb hx).pr j (H.inclEv _ i x)) = 0 := by
  apply hb.pbfTotal_reflects hx (p.ok hb hx) p.π p.pb.family
    (fun j => H.ofEv X ((p.frame hb hx).pr j (H.inclEv _ i x))) j (2*d)
  rw [total, H.ofEv_inclEv, H.proj_incl_ne _ (by omega)]

lemma h_pow (i : ℕ) :
    (p.frame hb hx).h ^ i = H.inclEv _ i (H.pow _ (c _ p.L) i (by omega)) :=
  (H.inclEv_pow _ (i := 1) ..).symm

lemma incl_tr (i : ℕ) : H.inclEv X i (p.tr hb hx i) = (p.frame hb hx).t i := by
  apply Coh.Ev.ext
  intro d
  by_cases hd : ↑i = d
  · subst d
    rw [H.projEv_inclEv]
    rfl
  rw [H.projEv_inclEv_ne _ hd, Frame.t, map_sum, Finset.sum_eq_zero]
  intro j _
  rw [h_pow]
  exact p.proj_pr hb hx j _ _ (by omega)

lemma trace (i : ℕ) (a : Fin n → Fin n → H.Total X)
    (ha : ∀ j : Fin n,
      H.pbfTotal p.π n (c _ p.L) (a j) = (H.incl _ 2 (c _ p.L))^(i+j.val)) :
    H.incl X (2*i) (p.tr hb hx i) = ∑ j, a j j := by
  rw [← H.ofEv_inclEv, incl_tr, Frame.t, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let x := (p.frame hb hx).h ^ (i+j.val)
  suffices (fun k => H.ofEv X ((p.frame hb hx).pr k x)) = a j from congrFun this j
  apply (hb.pbfTotal_bijective hx (p.ok hb hx) p.π p.pb.family).injective
  dsimp only [x]
  rw [total, ha, map_pow]
  rfl

lemma cancel (i : ℕ) (x : H.g p.P (2*i)) {m : ℕ} (large : i+m < n) (b : Fin m → H.Ev X)
    (eq : let f := p.frame hb hx
          (f.h^m - ∑ j, f.h^j.val * f.pb (b j)) * H.inclEv _ i x = 0) :
    x = 0 := by
  apply H.inclEv_injective _ i
  rw [map_zero]
  refine (p.frame hb hx).cancel _ m ?_ b eq
  intro j hj
  apply Coh.Ev.ext
  intro d
  by_cases h : 2*d < 0
  · exact (hb.neg hx h).elim ..
  rw [map_zero]
  exact p.proj_pr hb hx j x d (by omega)

lemma pull_h (hx' : good X') (s : X' ⟶ p.P) {L : X'.X.Line}
    (hs : (s.hom.lineMap p.L).Isomorphic L) :
    H.pullEv s (p.frame hb hx).h = H.inclEv _ 1 (c _ L) := by
  change H.pullEv s (H.inclEv _ 1 (c _ p.L)) = _
  rw [H.pullEv_inclEv]
  exact congrArg _ ((hb.pull hx' (p.ok hb hx) s p.L).trans (hb.iso hx' hs))

lemma pull_pb (hx' : good X') (s : X' ⟶ p.P) (x : H.Ev X) :
    H.pullEv s ((p.frame hb hx).pb x) = H.pullEv (s ≫ p.π) x := by
  rw [hb.pullEv_comp hx' (p.ok hb hx) hx]
  rfl

lemma natural (hx' : good X') {E' : SheafM X'.X} (q : ProjData X' E' n)
    (f : X' ⟶ X) (g : q.P ⟶ p.P) (sq : g ≫ p.π = q.π ≫ f)
    (hg : (g.hom.lineMap p.L).Isomorphic q.L) :
    (∀ i, H.pull f _ (p.tr hb hx i) = q.tr hb hx' i) ∧
      ∀ j, H.pullEv f ((p.frame hb hx).b j) = (q.frame hb hx').b j := by
  have key : ∀ x, H.pullEv g ((p.frame hb hx).pb x) =
      (q.frame hb hx').pb (H.pullEv f x) := by
    intro x
    rw [p.pull_pb hb hx (q.ok hb hx'), sq, hb.pullEv_comp (q.ok hb hx') hx' hx]
    rfl
  obtain ⟨t,b⟩ := (p.frame hb hx).nat (q.frame hb hx') (hb.pullEvHom hx' hx f).toRingHom
    (hb.pullEvHom (q.ok hb hx') (p.ok hb hx) g).toRingHom
    (p.pull_h hb hx (q.ok hb hx') g hg) key
  refine ⟨fun i => H.inclEv_injective X' i ?_, b⟩
  rw [← H.pullEv_inclEv, incl_tr, incl_tr]
  exact t i

lemma annihilate {F : SheafM X.X} (q : ProjData X F (n+1))
    (r : p.P ⟶ q.P) (sq : r ≫ q.π = p.π) (hr : (r.hom.lineMap q.L).Isomorphic p.L)
    (L : X.X.Line)
    (s : X ⟶ q.P) (sec : s ≫ q.π = 𝟙 _) (hs : (s.hom.lineMap q.L).Isomorphic L) (i : ℕ) :
    let x := H.inclEv X 1 (c _ L)
    (x^n - ∑ j, x^j.val * (p.frame hb hx).b j) *
      H.inclEv X i (q.tr hb hx i - p.tr hb hx i - H.pow _ (c _ L) i (by omega)) = 0 := by
  dsimp only
  rw [map_sub, map_sub, incl_tr, incl_tr]
  have eq : H.inclEv X i (H.pow _ (c _ L) i (by omega)) = H.inclEv X 1 (c _ L)^i :=
    H.inclEv_pow (i := 1) ..
  rw [eq]
  refine (p.frame hb hx).annihilate (q.frame hb hx)
    (hb.pullEvHom (p.ok hb hx) (q.ok hb hx) r).toRingHom
    (q.pull_h hb hx (p.ok hb hx) r hr) (fun x => ?_)
    (hb.pullEvHom hx (q.ok hb hx) s).toRingHom _ (q.pull_h hb hx hx s hs)
    (fun x => ?_) i
  · refine (q.pull_pb hb hx (p.ok hb hx) r x).trans ?_
    rw [sq]
    rfl
  · refine (q.pull_pb hb hx hx s x).trans ?_
    rw [sec, hb.pullEv_id hx, LinearMap.id_apply]

end ProjData

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Newton
