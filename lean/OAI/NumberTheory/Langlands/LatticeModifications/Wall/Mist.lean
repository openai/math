module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStage
public import OAI.AlgebraicGeometry.Langlands.CFF.FunctionField.PerfectBranch

/-! # Specialization of function-field branches through two-stage valuation -/

@[expose] public section

noncomputable section
open Filter Function Set Topology OAI.AlgebraicGeometry.Langlands.CFF

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped Ultra

variable {I : Type} {G : Ground} (U : UFrame I) (F : FieldOver G) (D : FunctionField G.k)
  (b : I → Branch F.K G.k D.F) (S : Set D.Places)

/-- Branches in S, if visited, only weakly on their incoming annulus. -/
def Mist : Prop := ∀ r < (1 : ℝ), ∀ᶠ i in U.f, (b i).w ∈ S → r < (b i).paramNorm

namespace Mist

variable {U F D b S}

lemma mono (m : Mist U F D b S) {S' : Set D.Places} (h : S' ⊆ S) : Mist U F D b S' :=
  fun r hr ↦ (m r hr).mono fun _ hi hv ↦ hi (h hv)

lemma valid (m : Mist U F D b S) : ∀ᶠ i in U.f, (b i).Valid S := m 0 zero_lt_one

lemma lift {R W : Type} [CommRing R] [Algebra G.k R] [CommRing W] [Algebra G.k W]
    (g : W →ₐ[G.k] U.H F.K) (inj : Injective g)
    (f : I → R → F.K)
    (alg : ∀ᶠ i in U.f, ∃ l : R →ₐ[G.k] F.K, ∀ x, l x = f i x)
    (mem : ∀ x, U.cls (fun i ↦ f i x) ∈ Set.range g) :
    ∃ l : R →ₐ[G.k] W, ∀ x, g (l x) = U.cls (fun i ↦ f i x) := by
  choose t ht using mem
  refine ⟨{ toFun := t, map_zero' := ?_, map_one' := ?_, map_add' := ?_, map_mul' := ?_,
             commutes' := ?_ }, ht⟩
  · apply inj
    rw [map_one, ht]
    apply (U.cls_eq (y := fun _ ↦ 1)).mpr
    filter_upwards [alg] with i hi; obtain ⟨_,h⟩ := hi
    rw [← h, map_one]
  · intro x y
    apply inj
    rw [map_mul, ht, ht, ht]
    apply (U.cls_eq (y := fun i ↦ f i x * f i y)).mpr
    filter_upwards [alg] with i hi; obtain ⟨_,h⟩ := hi
    rw [← h, ← h, ← h, map_mul]
  · apply inj
    rw [map_zero, ht]
    apply (U.cls_eq (y := fun _ ↦ 0)).mpr
    filter_upwards [alg] with i hi; obtain ⟨_,h⟩ := hi
    rw [← h, map_zero]
  · intro x y
    apply inj
    rw [map_add, ht, ht, ht]
    apply (U.cls_eq (y := fun i ↦ f i x + f i y)).mpr
    filter_upwards [alg] with i hi; obtain ⟨_,h⟩ := hi
    rw [← h, ← h, ← h, map_add]
  · intro x
    apply inj
    rw [g.commutes, ht]
    apply (U.cls_eq (y := fun _ ↦ algebraMap G.k F.K x)).mpr
    filter_upwards [alg] with i hi; obtain ⟨l,h⟩ := hi
    rw [← h, l.commutes]

lemma eval_le {x} {a : Branch F.K G.k D.F} (h : x ∈ D.localRing a.w) :
    ‖D.eval a x‖ ≤ 1 := by
  rw [D.eval_of_mem _ h]
  exact D.norm_evalLocal_le_one _ _

lemma soft (m : Mist U F D b S) (x : D.reg S) :
    F.soft U (U.cls fun i ↦ D.eval (b i) x) := by
  rw [F.soft_cls]
  intro c hc
  have fin := D.finite_support x.val
  have pole (w) (hw : D.ord w x < 0) : w ∈ S := by
    by_contra h
    exact (not_le.mpr hw) ((D.mem_localRing w).mp (D.mem_reg.mp x.property w h))
  have bound (w) : ∀ᶠ i in U.f, (b i).w = w → D.ord w x < 0 → ‖D.eval (b i) x‖ ≤ c := by
    have h : ContinuousAt (fun r : ℝ ↦ r ^ (D.ord w x : ℝ)) 1 :=
      continuousAt_id.rpow_const (.inl one_ne_zero)
    obtain ⟨r,hr,hpos,hrp⟩ := ((eventually_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)).and
      (((eventually_gt_nhds zero_lt_one).and
        (h.eventually (gt_mem_nhds (by simpa using hc)))).filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [m r hr] with i hi
    rintro rfl hn
    have hx : x.val ≠ 0 := by intro hzero; simp [hzero] at hn
    rw [D.norm_eval _ hx]
    exact (Real.rpow_le_rpow_of_nonpos hpos (hi (pole _ hn)).le (by exact_mod_cast hn.le)).trans
      (le_of_lt hrp)
  filter_upwards [(eventually_all_finite fin).mpr fun w _ ↦ bound w] with i hi
  rcases lt_or_ge (D.ord (b i).w x) 0 with hn|hn
  · exact hi _ (ne_of_lt hn) rfl hn
  · exact (eval_le ((D.mem_localRing _).mpr hn)).trans hc.le

variable (T : TwoStage F U)

lemma exReg (m : Mist U F D b S) :
    ∃ l : D.reg S →ₐ[G.k] T.W,
      ∀ x, T.generic (l x) = U.cls fun i ↦ D.eval (b i) x :=
  lift T.generic T.gen_inj _
    (m.valid.mono fun _ hi ↦ ⟨_, D.evalReg_apply _ hi⟩)
    (fun x ↦ (T.gen_mem _).mpr (m.soft x))

def reg (m : Mist U F D b S) : D.reg S →ₐ[G.k] T.W := (m.exReg T).choose

lemma generic_reg (m : Mist U F D b S) (x) :
    T.generic (m.reg T x) = U.cls fun i ↦ D.eval (b i) x := (m.exReg T).choose_spec x

variable (U F D b S)

def Off : Prop := ∀ᶠ i in U.f, (b i).w ∉ S

def Focus (w : D.Places) : Prop := ∀ᶠ i in U.f, (b i).w = w

variable {U F D b S}

lemma Off.mist (h : Off U F D b S) : Mist U F D b S := by
  intro r _
  filter_upwards [show ∀ᶠ i in U.f, (b i).w ∉ S from h] with i hi using fun e ↦ (hi e).elim

lemma Off.exists_v (h : Off U F D b S) :
    ∃ l : D.reg S →ₐ[G.k] F.V U,
      ∀ x, F.vIn U (l x) = U.cls fun i ↦ D.eval (b i) x := by
  refine lift _ (F.vIn_injective U) _
    (h.mist.valid.mono fun _ hi ↦ ⟨_, D.evalReg_apply _ hi⟩) (fun x ↦ (F.integral_iff U _).mp ?_)
  rw [F.integral_cls]
  unfold Off at h
  exact h.mono fun _ hi ↦ eval_le (D.mem_reg.mp x.property _ hi)

def Off.v (h : Off U F D b S) : D.reg S →ₐ[G.k] F.V U := h.exists_v.choose

lemma Off.vIn (h : Off U F D b S) (x) :
    F.vIn U (h.v x) = U.cls fun i ↦ D.eval (b i) x := h.exists_v.choose_spec x

lemma Off.coarsen (h : Off U F D b S) (x) :
    T.coarsen (h.v x) = h.mist.reg T x :=
  T.gen_inj (by rw [T.coarsen_eq, h.vIn, h.mist.generic_reg])

variable {w : D.Places}

lemma Focus.off (h : Focus U F D b w) (hw : w ∉ S) : Off U F D b S := by
  unfold Focus at h
  exact h.mono fun _ hi ↦ hi.symm ▸ hw

lemma Focus.full (h : Focus U F D b w) (hw : w ∈ S) (m : Mist U F D b S) :
    Mist U F D b univ := by
  unfold Focus at h
  intro r hr
  filter_upwards [h, m r hr] with i hi hmi using fun _ ↦ hmi (hi.symm ▸ hw)

lemma Focus.exists_loc (h : Focus U F D b w) :
    ∃ l : D.localRing w →ₐ[G.k] F.V U,
      ∀ x, F.vIn U (l x) = U.cls fun i ↦ D.eval (b i) x := by
  have ho := h.off (S := {w}ᶜ) (by simp)
  have le : D.localRing w ≤ D.reg {w}ᶜ := by
    intro x hx
    rw [D.mem_reg]
    intro v hv
    simp only [mem_compl_iff, mem_singleton_iff, not_not] at hv
    exact hv.symm ▸ hx
  exact ⟨ho.v.comp (Subalgebra.inclusion le), fun x ↦ ho.vIn (Subalgebra.inclusion le x)⟩

def Focus.loc (h : Focus U F D b w) : D.localRing w →ₐ[G.k] F.V U := h.exists_loc.choose

lemma Focus.vIn (h : Focus U F D b w) (x) :
    F.vIn U (h.loc x) = U.cls fun i ↦ D.eval (b i) x := h.exists_loc.choose_spec x

lemma exGen (m : Mist U F D b univ) :
    ∃ l : D.Generic →ₐ[G.k] T.W,
      ∀ x, T.generic (l x) = U.cls fun i ↦ D.eval (b i) x := by
  let r : D.Generic →ₐ[G.k] D.reg univ :=
    (AlgHom.id _ _).codRestrict _ fun x ↦ D.mem_reg.mpr (fun v hv ↦ (hv trivial).elim)
  exact ⟨(m.reg T).comp r, fun x ↦ m.generic_reg T (r x)⟩

def gen (m : Mist U F D b univ) : D.Generic →ₐ[G.k] T.W := (m.exGen T).choose

lemma generic_gen (m : Mist U F D b univ) (x) :
    T.generic (m.gen T x) = U.cls fun i ↦ D.eval (b i) x := (m.exGen T).choose_spec x

lemma gen_reg (m : Mist U F D b S) (m' : Mist U F D b univ) (x : D.reg S) :
    m'.gen T x = m.reg T x :=
  T.gen_inj (by rw [generic_gen, generic_reg])

lemma Focus.coarsen (h : Focus U F D b w) (m : Mist U F D b univ) (x) :
    T.coarsen (h.loc x) = m.gen T x :=
  T.gen_inj (by rw [T.coarsen_eq, h.vIn, generic_gen])

lemma cases (hs : S.Finite) : Off U F D b S ∨ ∃ w ∈ S, Focus U F D b w := by
  by_cases h : ∃ w ∈ S, Focus U F D b w
  · exact .inr h
  left
  push Not at h
  have hn w (hw : w ∈ S) : ∀ᶠ i in U.f, (b i).w ≠ w := Ultrafilter.eventually_not.mpr (h w hw)
  exact ((eventually_all_finite hs).mpr hn).mono fun _ hi hm ↦ hi _ hm rfl

end Mist

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
