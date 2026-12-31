module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagFlat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockDiag
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockLaw
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus
import OAI.NumberTheory.Langlands.Obs.Metric
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Uniqueness of a specialization tying two axes, by flat merges
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open WireSys Filter
open scoped Ac

section
variable {C : Ac} [Tensor C] {S T : WireSys C} {σ : S.Spec T}
    {H K : S.Sub} {X : C} {m : Merge H K X}

theorem Merge.Flat.spec_eq (f : m.Flat σ.sp) (τ : S.Spec T)
    (hl : σ.sp m.left = τ.sp m.left)
    (hr : σ.sp m.right = τ.sp m.right) :
    σ.sp m.out = τ.sp m.out := by
  have e : σ.sp (m.left ⊔ m.right) = τ.sp (m.left ⊔ m.right) :=
    eq_of_le_of_rk_ge (by rw [f.joint, hl, hr]; exact τ.le_sp_sup ..) (by simp)
  symm
  exact eq_of_le_of_rk_ge (by rw [f.final, ← f.joint, e]; exact τ.sp_pre_le ..)
    (by simp)

theorem FlatDense.spec_ext (d : FlatDense H K fun m => m.Flat σ.sp) (τ : S.Spec T)
    (hl : ∀ {X} {x : S.pred X}, H.mem x → σ.sp x = τ.sp x)
    (hr : ∀ {X} {x : S.pred X}, K.mem x → σ.sp x = τ.sp x) :
    σ = τ := by
  refine Spec.ext fun x ↦ ?_
  rw [← dist_le_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  obtain ⟨Q, hQ, m, f, hm⟩ := d.approx x _ (half_pos hε)
  have e := σ.rk_sp (⊤ : S.pred Q)
  rw [σ.sp_top] at e
  change T.mass Q = S.mass Q at e
  apply le_of_mul_le_mul_right _ hQ
  conv_lhs => rw [← e, ← T.dist_cyl, ← σ.sp_cyl, ← τ.sp_cyl]
  nth_rw 1 [show ε = ε/2+ε/2 by ring, add_mul]
  apply (dist_triangle _ (σ.sp m.out) _).trans
  refine add_le_add ((σ.dist_sp_le ..).trans hm) ?_
  rw [f.spec_eq τ (hl m.left_mem) (hr m.right_mem), dist_comm]
  exact (τ.dist_sp_le ..).trans hm

theorem Merge.Flat.comp (f : m.Flat σ.sp) {U : WireSys C} (u : T.Emb U) :
    m.Flat (u.spec.comp σ).sp where
  joint := by simp [f.joint]
  final := by simp [f.final]

end

namespace Tower.Lock
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Lock)
    {I J : Type} [Finite I] [Finite J]
    {X : B.R.N} {y : J}

lemma actAt_invariance (y : J) (x : (L.prod J).pred X) (h) (hh : h ∈ L.H) :
    T.actAt y (1,h) ((L.prodSub J).incl x) = (L.prodSub J).incl x := by
  classical
  let k j := if j = y then h else 1
  have ek : T.here y (1,h) = fun j => (1,k j) := by
    funext j; by_cases he : j = y
    · simp [he, k]
    · simp [he, k]; rfl
  rw [T.actAt_eq, ek]
  exact L.mem_prodSub.mp x.property k fun j => by unfold k; split <;> simp [hh]

lemma ladder_left_mem (l : T.Ladder y L.H) (x : (L.prod J).pred X) :
    (L.prodSub J).mem (l.left ((L.prodSub J).incl x)) := by
  classical
  rw [L.mem_prodSub]
  intro k hk
  let k' j := if j = y then 1 else k j
  let v : J → T.Z := fun j => (1,k' j)
  have hv : v y = 1 := by simp [v,k']
  have e : (fun j => (1,k j)) = v * T.here y (1,k y) := by
    funext j; by_cases h : j = y
    · simp [h,hv]
    · simp [h,v,k']
  have hx : T.act v ((L.prodSub J).incl x) = (L.prodSub J).incl x :=
    L.mem_prodSub.mp x.property k' (by intro j; unfold k'; split <;> simp [hk])
  rw [e, T.act_mul, l.passive hv, hx]
  exact (T.mem_const.mp (l.left_mem _)) _

variable [T.ProductLaws]

lemma ladder_K_mem (l : T.Ladder y L.H) :
    (L.prodSub J).mem l.K := by
  obtain ⟨x,hx⟩ := l.K_mem
  rw [← hx, L.mem_prodSub]
  intro k hk
  rw [T.act_axis, ← T.actAt_axis, hx]
  exact l.invariance (hk y)

variable [HaveDiagFlat] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

lemma tie_flat (e : I ↪ J) (y : J) (he : ∀ j, j ∈ Set.range e ↔ j ≠ y)
    {R : WireSys B.R.N} (u : R.Emb (T.prod J)) (σ : (L.prod J).Spec R)
    {i : J} (hi : i ≠ y) (z : T.Z)
    (h : ∀ {X} (x : (L.prod J).pred X),
      u (σ.sp x) = T.residue y i z ((L.prodSub J).incl x)) :
    FlatDense (L.reindex e).range (L.axis y).range fun m => m.Flat σ.sp := by
  obtain ⟨l,hl⟩ := T.diagLadders y L.H
  let a := (L.prodSub J).incl
  refine ⟨map (fun n => (l n).Q) atTop, inferInstance, ?_, ?_⟩
  · exact eventually_map.mpr (Eventually.of_forall fun n => (l n).pos)
  intro X x ε hε
  apply eventually_map.mpr
  filter_upwards [hl (a x) (L.actAt_invariance y x) ε hε] with n hn
  let m := (l n).merge (a x)
  have kh : (L.prodSub J).mem m.right :=
    (L.prodSub J).lcyl X (L.ladder_K_mem (l n))
  let m' : Merge (L.reindex e).range (L.axis y).range (X ⊗ₒ (l n).Q) :=
    ⟨_, m.f, ⟨m.left, L.ladder_left_mem (l n) x⟩,
      ⟨m.right, kh⟩,
      by
        refine (L.reindex_iff e _).mpr fun j hj => ?_
        simp [he] at hj
        rw [hj]
        exact m.left_mem,
      by
        obtain ⟨p,hp⟩ := m.right_mem
        rw [← hp, L.axis_mem] at kh
        exact ⟨⟨p,kh⟩, a.injective hp⟩⟩
  refine ⟨m', ?_, hn⟩
  have f := ((l n).flat (a x)).2 i hi z
  constructor
  · apply u.injective
    rw [u.app_sup, h,h,h]; exact f.joint
  · apply u.injective
    rw [u.app_pre,u.app_sup,h,h,h]; exact f.final

theorem tie_ext (e : I ↪ J) (y : J) (he : ∀ j, j ∈ Set.range e ↔ j ≠ y)
    (k : I) (z : T.Z) {S : WireSys B.R.N} (u : (L.prod I).Emb S)
    (σ τ : (L.prod J).Spec S)
    (hσ : ∀ (i : I) {X} (x : L.unary.pred X),
      σ.sp (L.axis (e i) x) = u (L.axis i x))
    (hσ' : ∀ {X} (x : L.unary.pred X),
      σ.sp (L.axis y x) = u (L.axis k (L.shift z x)))
    (h : ∀ j {X} (x : L.unary.pred X),
      σ.sp (L.axis j x) = τ.sp (L.axis j x)) :
    σ = τ := by
  have hi := (he (e k)).mp ⟨k,rfl⟩
  obtain ⟨g,hg,hl,hr⟩ := L.exists_tie hi z e he
  have d : FlatDense (L.reindex e).range (L.axis y).range
      fun m => m.Flat (u.spec.comp g).sp :=
    (L.tie_flat e y he ((L.prodSub J).incl.comp (L.reindex e)) g hi z hg).mono
      fun _ _ f => f.comp u
  suffices ∀ v : (L.prod J).Spec S,
      (∀ j {X} (x : L.unary.pred X), σ.sp (L.axis j x) = v.sp (L.axis j x)) →
      u.spec.comp g = v from
    (this σ fun _ _ _ => rfl).symm.trans (this τ h)
  intro v hv
  have vl : v.comp (L.reindex e).spec = u.spec := by
    refine L.spec_ext _ u fun i _ x => ?_
    rw [Spec.comp_sp,Emb.spec_sp,L.reindex_axis, ← hv, hσ]
  apply d.spec_ext
  · rintro X _ ⟨x,rfl⟩
    rw [Spec.comp_sp, hl, ← vl]; rfl
  · rintro X _ ⟨x,rfl⟩
    rw [Spec.comp_sp, hr k rfl, ← hv, hσ']; rfl

end Tower.Lock
end OAI.NumberTheory.Langlands.FundamentalCurve
