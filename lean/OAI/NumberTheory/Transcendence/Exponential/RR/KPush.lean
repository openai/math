module

public import OAI.NumberTheory.Transcendence.Exponential.RR.KGraph
import OAI.NumberTheory.Transcendence.Curves.RCost.TaylorSplit
import OAI.NumberTheory.Transcendence.Curves.Cover.Branch
import OAI.NumberTheory.Transcendence.Curves.Cover.Frame

/-!
# Synchronized push to the original cover
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.RR.K

open Curves


open PowerSeries Real Function

variable {k : Type} [Field k] {L : Line k} {Y T : Cover L} {a : k}
open scoped Classical

variable (f : Y →ₐ[L.R] T)

/-- Dual push with respect to trace. -/
def send (x : T) : Y :=
  ∑ j, algebraMap L.R Y
    (Algebra.trace L.R T (x * f (Y.traceDual Y.basis j))) * Y.basis j

variable {Ω : Type} [CommRing Ω] [IsDomain Ω] {σ : k →+* Ω} {z : Ω}

lemma send_eval {I : Type} [Fintype I] {q : I → T.Fiber σ z} (h : T.IsSplitting q)
    (p : Y.Fiber σ z) (x : T) :
    p.val (send f x) = ∑ i, if p = Cover.pullFiber f (q i) then (q i).val x else 0 := by
  have map (t) : p.val (algebraMap L.R Y t) = L.eval σ z h.good t := by
    exact (Y.fiberEquiv z h.good p).commutes t
  simp only [send,map_sum,map_mul,map,h.trace,Finset.sum_mul]
  rw [Finset.sum_comm]

  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  let e := Y.fiberEquiv z h.good
  change (q i).val x * (∑ j, (e (Cover.pullFiber f (q i))) (Y.traceDual Y.basis j) *
    e p (Y.basis j)) = _
  split
  next eq =>
    rw [eq,(Y.dual Y.basis).symm.dot_self,mul_one]
  next ne =>
    rw [(Y.dual Y.basis).symm.dot_zero (e.injective.ne (Ne.symm ne)),mul_zero]

open LaurentSeries
variable [Algebra k qbar]
local notation "ι" => algebraMap k qbar

lemma joint (Y T : Cover L) (z : Option qbar) :
    ∃ e, Y.Unwinds ι z e ∧ T.Unwinds ι z e := by
  obtain ⟨r,hr⟩ := Y.exists_unwinds ι z
  obtain ⟨s,hs⟩ := T.exists_unwinds ι z
  exact ⟨r*s,hr.of_dvd (dvd_mul_right ..),hs.of_dvd (dvd_mul_left ..)⟩

lemma send_val {x : T} {i : ℤ} {w : Option qbar} {e} (ht : T.Unwinds ι w e)
    (hv : ∀ y : T.Branch ι w e, HasOrder (y.val x) i)
    (p : Y.Branch ι w e) :
    HasOrder (p.val (send f x)) i := by
  rw [send_eval f ht.isSplitting]
  apply hasOrder_sum
  intro y _
  split
  · exact hv y
  · simp

lemma send_W [CharZero k] {x : T} {n : ℤ} (h : x ∈ T.W n) :
    send f x ∈ Y.W n := by
  obtain ⟨e,hy,ht⟩ := joint Y T none
  refine hy.mem_W_iff.mpr ⟨?_, send_val f ht (fun p => p.hasOrder_none h)⟩
  apply Cover.reg_of_branch («ι» := ι) (IsAlgClosed.splits _)
  intro z _
  obtain ⟨e,hy,ht⟩ := joint Y T (some z)
  exact ⟨e,hy,send_val f ht (fun p => p.hasOrder_some h.1)⟩

lemma Tiny.zero (R) : Tiny R 0 := by intro v; simpa using (exp_pos _).le

lemma send_low {x : T} {l t} (h : LowJet a l t x) :
    LowJet a l (log T.deg + t) (send f x) := by
  intro y i hi
  have hz : L.d.eval₂ ι (ι a) ≠ 0 := y.property ▸ (Y.eval_isUnit y.val).ne_zero
  change Tiny _ (coeff i ((Cover.fiberTaylor y).val _))
  rw [send_eval f (T.isSplitting hz).taylor,map_sum,← T.card_fiber hz,← Finset.card_univ]
  apply Tiny.sum
  intro p _
  split
  · exact h p i hi
  · rw [map_zero]
    exact Tiny.zero _


@[expose] public def Diagonal {I : Type} [Fintype I] (f g : I → Y) (D : Polynomial k) : Prop :=
  ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (σ : k →+* Ω) (z : Ω) (y y' : Y.Fiber σ z),
    (∑ i, y.val (f i) * y'.val (g i)) = if y = y' then D.eval₂ σ z else 0

section
variable {I : Type} [Fintype I] {f₁ f₂ : I → Y} {D : Polynomial k} (h : Diagonal f₁ f₂ D)
include h

omit [Algebra k qbar] in
public lemma Diagonal.eval (p q : Y.Fiber σ z) :
    (∑ i, p.val (f₁ i) * q.val (f₂ i)) = if p = q then D.eval₂ σ z else 0 := by
  let F := FractionRing Ω
  let e := (algebraMap F (AlgebraicClosure F)).comp (algebraMap Ω F)
  have inj : Injective e := (algebraMap F _).injective.comp (IsFractionRing.injective ..)
  apply inj
  rw [map_sum,apply_ite e,map_zero,Polynomial.hom_eval₂]
  simp only [map_mul]
  let v (y : Y.Fiber σ z) : Y.Fiber (e.comp σ) (e z) :=
    ⟨y.val.map e, congrArg e y.property⟩
  have vi : Injective v := by
    intro y y' eq
    ext x
    exact inj (congrArg (fun p => p.val x) eq)
  have t := h _ _ (v p) (v q)
  simp only [vi.eq_iff] at t
  exact t

public lemma Diagonal.series (p q : Sheets Y a) :
    (∑ i, Y.taylor p.val (f₁ i) * Y.taylor q.val (f₂ i)) =
      if p = q then scal a D else 0 := by
  have eq : Cover.fiberTaylor p = Cover.fiberTaylor q ↔ p = q := by
    refine ⟨fun h => ?_, congrArg _⟩
    ext x
    rw [← Y.constantCoeff_taylor, ← Y.constantCoeff_taylor (p := q.val)]
    exact congrArg Subtype.val (congrArg (fun z => constantCoeff (z.val x)) h)
  have t := h.eval (Cover.fiberTaylor p) (Cover.fiberTaylor q)
  simp only [eq] at t
  rw [scal, Cover.coe_taylor_map]
  exact t

omit [Algebra k qbar] in
public lemma Diagonal.divide (c : k) :
    Diagonal (fun i => c • f₁ i) f₂ (Polynomial.C c * D) := by
  intro E _ _ σ z p q
  simp only [Sol.map_smul,mul_assoc, ← Finset.mul_sum,h σ z, mul_ite, mul_zero,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
end


omit [Algebra k qbar] in
lemma synchronized {I J : Type} [Fintype I] [Fintype J] [CharZero k]
    {F : J → Y →ₐ[L.R] T} (hs : Cover.Splits F)
    (hc : Cohesive T) (hr : Rich T 1)
    (g g' : I → T) (hreg : (∑ i, g i * g' i) ∈ T.reg)
    (h : ∀ e : Deck T, e ≠ 1 → ∑ i, e (g i) * g' i = 0) :
    Diagonal (fun v : J × I => send (F v.1) (g v.2))
      (fun v => send (F v.1) (g' v.2))
      (T.tracePoly (∑ i, g i * g' i)) := by
  intro E _ _ σ z p q
  let S := ∑ i, g i * g' i
  have hz : L.d.eval₂ σ z ≠ 0 := p.property ▸ (Y.eval_isUnit p.val).ne_zero
  have sp := T.isSplitting hz
  have entry (u v : T.Fiber σ z) :
      (∑ i, u.val (g i) * v.val (g' i)) = if u = v then v.val S else 0 := by
    split
    next eq => simp [eq,S]
    next ne =>
      obtain ⟨e,rfl⟩ := (hc.transitive hr v).surjective u
      have ne1 : e ≠ 1 := by rintro rfl; exact ne (Subtype.ext (by ext; rfl))
      simpa [turn] using congrArg v.val (h e ne1)

  have partialSum (j) (v : T.Fiber σ z) :
      (∑ i, p.val (send (F j) (g i)) * v.val (g' i)) =
        if p = Cover.pullFiber (F j) v then v.val S else 0 := by
    simp only [send_eval _ sp,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.ite_sum_zero,entry]
    rw [Finset.sum_eq_single v (by simp +contextual) (by simp)]
    simp
  have row (j) : (∑ i, p.val (send (F j) (g i)) * q.val (send (F j) (g' i))) =
      ∑ v, if q = Cover.pullFiber (F j) v then (if p = q then v.val S else 0) else 0 := by
    simp only [send_eval _ sp q, Finset.mul_sum,mul_ite,mul_zero]
    rw [Finset.sum_comm]
    simp only [← Finset.ite_sum_zero,partialSum]
    exact Finset.sum_congr rfl fun v _ => by split <;> simp [*]
  rw [Fintype.sum_prod_type,sp.eval₂_tracePoly T.frame hreg]
  simp only [row]
  rw [Finset.sum_comm,Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun v _ => ?_
  obtain ⟨j,hj⟩ := (hs v).surjective q
  rw [Finset.sum_eq_single j]
  · rw [ite_eq_left hj.symm]
  · intro i _ hij
    exact ite_eq_right (fun e => hij ((hs v).injective (e.symm.trans hj.symm)))
  · simp

/-- Unnormalized data. -/
public structure Draft (Y : Cover L) where
  I : Type
  [fin : Fintype I]
  [nonempty : Nonempty I]
  f : I → Y
  g : I → Y
  D : Polynomial k

attribute [instance] Draft.fin Draft.nonempty

public structure Sound (a : k) (n : ℕ) (d : Draft Y) (R : ℝ) : Prop where
  count : log (Fintype.card d.I) ≤ R
  left (i) : d.f i ∈ Y.W n ∧ LowJet a (n+1) R (d.f i)
  right (i) : d.g i ∈ Y.W n ∧ LowJet a (n+1) R (d.g i)
  ne : d.D.eval a ≠ 0
  diagonal : Diagonal d.f d.g d.D

public lemma Sound.mono {n : ℕ} {d : Draft Y} {R R' : ℝ} (h : Sound a n d R) (le : R ≤ R') :
    Sound a n d R' :=
  ⟨h.count.trans le, fun i => ⟨(h.left i).1,(h.left i).2.mono le⟩,
   fun i => ⟨(h.right i).1,(h.right i).2.mono le⟩,h.ne,h.diagonal⟩


public theorem draft [CharZero k] (ha : L.d.eval₂ ι (ι a) ≠ 0)
    (pos : 0 < Y.deg) (cl : Closure Y T)
    {n : ℕ} {R R' : ℝ} (b : log Y.deg + R ≤ R') (b' : log T.deg + R ≤ R')
    (pair : Pairing T a n R) :
    ∃ d : Draft Y, Sound a n d R' := by
  obtain ⟨I,fi,ni,count,f,g,hf,hg,off,ne⟩ := pair
  obtain ⟨F,split⟩ := cl.split
  have reg : (∑ i, f i * g i) ∈ T.reg := T.reg.sum_mem fun i _ =>
    T.reg.mul_mem (hf i).1.1 (hg i).1.1
  have := Fin.pos_iff_nonempty.mp pos
  refine ⟨{ I := Fin Y.deg × I
            f := fun i => send (F i.1) (f i.2)
            g := fun i => send (F i.1) (g i.2)
            D := T.tracePoly (∑ i, f i * g i) },?_,?_,?_,?_,
    synchronized split cl.cohesive cl.rich f g reg off⟩
  · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,log_mul (by positivity) (by positivity)]
    exact le_trans (by gcongr) b
  · exact fun i => ⟨send_W _ (hf _).1,(send_low _ (hf _).2).mono b'⟩
  · exact fun i => ⟨send_W _ (hg _).1,(send_low _ (hg _).2).mono b'⟩
  · change (T.tracePoly _).eval a ≠ _
    rw [← (T.isSplitting ha).eval₂_tracePoly T.frame reg] at ne
    intro h
    apply ne
    rw [Polynomial.eval₂_at_apply,h,map_zero]


public lemma Sound.center {n : ℕ} {d : Draft Y} {R : ℝ} (h : Sound a n d R)
    (p : Sheets Y a) :
    Tiny (3 * R) (ι (d.D.eval a)) := by
  have val := Diagonal.eval h.diagonal p p
  rw [ite_eq_left rfl,Polynomial.eval₂_at_apply] at val
  rw [← val]
  refine (Tiny.sum (t := R+R) ?_).mono ?_
  · intro i _
    apply Tiny.mul
    · simpa using (h.left i).2 p 0 (by omega)
    · simpa using (h.right i).2 p 0 (by omega)
  · rw [Finset.card_univ]
    linarith only [h.count]

end OAI.NumberTheory.Transcendence.Exponential.RR.K
