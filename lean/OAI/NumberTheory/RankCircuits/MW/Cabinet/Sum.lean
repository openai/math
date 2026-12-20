/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Cabinet.Act
public import OAI.NumberTheory.RankCircuits.MW.Past
public import OAI.NumberTheory.RankCircuits.HX.SumHom

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW.Cabinet

open Square NSA Growth
open scoped Igneous

set_option synthInstance.maxSize 4096

variable (C : Cabinet)

open HX HX.Obj Tariff IPred
variable {I : NSA.Obj.{0}}

@[internal] def join [n : HFinite I] (x : I ⟶ᵢ C.Line) : C.Line :=
  ★(letI := n; letI := Fintype.ofFinite I; ∑ i, x i)

theorem join_quiet [n : HFinite I] {g : Scale} (m : g.Mod (hcard I))
    (x : I ⟶ᵢ C.Line) (q : ∀ i, C.Quiet g (x i)) : C.Quiet g (C.join x) := by
  intro p
  by_cases e : Nonempty I
  · obtain ⟨i,h⟩ : ∃ i : I, logHt (C.join x p) ≤
        hcard I * (logHt (x i p) + 1) := by
      standardize with n e
      let := Fintype.ofFinite I
      obtain ⟨i,h⟩ := Finite.exists_max (fun i => ht (x i p))
      refine ⟨i,?_⟩
      rw [Finset.sum_apply,Nat.card_eq_fintype_card,mul_add,mul_one]
      refine (ht_sum_le _ _).trans (add_le_add ?_ ?_)
      · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
      · rw [Finset.card_univ]
        exact Real.log_le_self (by positivity)
    trop [q i p,logHt_nn (C.join x p)]
  · rw [show C.join x = 0 by standardize with e; have := not_nonempty_iff.mp e; simp]
    exact C.quiet_zero p


open Classical in
@[internal] private def sel (x : I ⟶ᵢ C.Line) (p : IPred I) : I ⟶ᵢ C.Line :=
  ★(fun i => if p i then x i else 0)

variable {C} [PlaceAPI]

theorem listen_join {s} (l : C.z.Live s)
    [n : HFinite I] [C.G.Small I] (m : C.u.Mod (hcard I))
    (x : I ⟶ᵢ C.Line) (q : ∀ i, C.Soft (x i)) :
    C.listen s (C.join x) = ∑ₕ i, C.listen s (x i) := by
  classical
  let f := fun p : IPred I => C.listen s (C.join (C.sel x p)) -
    ∑ₕ i, (if i ∈ p then C.listen s (x i) else 0)
  have step (i : I) (p : IPred I) (h : i ∉ p) : f (plus i p) = f p := by
    have a : C.join (C.sel x (plus i p)) = C.join (C.sel x p) + x i := by
      standardize with h
      let := Fintype.ofFinite I
      rw [show x i = ∑ j, if j = i then x j else 0 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases e : j = i <;> simp [e,h]
    have pq := C.join_quiet m (C.sel x p) (fun j => by
      rw [show C.sel x p j = if j ∈ p then x j else 0 by standardize; rfl]
      split
      · exact q j
      · exact C.quiet_zero)
    have b := Hom.sum_add (f := fun j => if j ∈ p then C.listen s (x j) else 0)
      (g := fun j => if j = i then C.listen s (x j) else 0)
    rw [Hom.sum_ite_eq] at b

    unfold f
    rw [a,listen_add l pq (q i),(Hom.sum_congr ?_).trans b]
    · abel
    · intro j
      by_cases e : j = i
      · simp [e,h]
      · simp [e]
  have bot : f emptyP = 0 := by
    unfold f
    rw [show C.join (C.sel x emptyP) = 0 by standardize; simp,listen_zero l]
    simp
  have t := telescope (fun p => (f p).range.dim) (by unfold f; legal)
  simp [fun i => step i (past i) (not_past i),bot] at t
  have zr : (0 : (C.z.X s).End).range = ⊥ := by ext; simp [hx_mem, eq_comm]
  rw [zr,Sub.dim_bot,sub_zero] at t
  have top : f fullP = 0 := by
    ext i
    have k := (f fullP).apply_mem_range i
    rw [Sub.dim_eq_zero.mp t.symm,Sub.mem_bot] at k
    simpa using k
  simpa [f, sub_eq_zero, show C.sel x fullP = x by standardize; simp] using top
