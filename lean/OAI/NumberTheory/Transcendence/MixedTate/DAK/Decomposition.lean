module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Symbols
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Splitting
import OAI.NumberTheory.Transcendence.Geo.Simplicial.Normalization

/-!
# Direct sum decomposition of the classifying space of the units

Uses symbol maps, normalization and skeletal filtration.
-/

noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory.Stable Words

public lemma Probe.weq_iso {D : Type*} [Category* D] (F : Probe D) {P Q : D ⥤ Cx}
    (f : P ⟶ Q) [IsIso f] : F.Weq f := by
  intro i
  exact bijective_iff_has_inverse.mpr ⟨F.map (inv f) i,
    fun x => by rw [← F.map_comp_apply, IsIso.hom_inv_id, F.map_id]; rfl,
    fun x => by rw [← F.map_comp_apply, IsIso.inv_hom_id, F.map_id]; rfl⟩

namespace Cube

variable {F : RingProbe} {d : ℤ} {n : ℕ}

/-! ## Reduction -/

lemma reduce (F : RingProbe) (n : ℕ) {B : Type*} [AddCommGroup B] (p : F.H (Q n) d →+ B)
    (hp : ∀ i x, p (F.push (reset i) _ _ x) = 0) (x) :
    ∃ y ∈ crossed F n d, p y = p x := by
  suffices h : ∀ s : Finset (Fin n), ∃ y, (∀ i ∈ s, F.push (reset i) (-n) d y = 0) ∧ p y = p x by
    simpa [mem_crossed] using h Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨x, by simp, rfl⟩
  | @insert i s _ ih =>
    obtain ⟨y,h,e⟩ := ih
    refine ⟨y - F.push (reset i) _ _ y, ?_, by rw [map_sub, hp, sub_zero, e]⟩
    intro j hj
    rw [map_sub, F.push_push]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [reset_idem, sub_self]
    · rw [reset_comm, ← F.push_push, h _ hj, map_zero, sub_self]

/-! ## Normalization -/

abbrev U := UnitsChains.{0}

def P : U ⟶ U where
  app R := SC.normal (SC.free ℚ (B Rˣ))
  naturality _ _ f := SC.normal_chainMap (nerveMap (Units.map f.hom.toMonoidHom).toFunctor)

lemma P_id (F : RingProbe) (d) : F.map P d = .id _ := by
  rw [← F.map_id]
  refine F.homotopic { app := fun _ => SC.normalHomotopy _, naturality := ?_ } _
  intro _ _ f _ x
  exact SC.normalHomotopy_chainMap (nerveMap (Units.map f.hom.toMonoidHom).toFunctor) x

abbrev pg (n : ℕ) : Gr n ⟶ Gr n := grade.map P (-n)

open Cx (single)

lemma pg_reset (i : Fin n) :
    qfree.map (reset i) _ ≫ toGr n ≫ pg n = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    refine qfree.ext fun R x => single.ext ?_
    rw [NatTrans.comp_app, Cx.comp_f, AddMonoidHom.comp_apply, qfree.map_gen,
      NatTrans.comp_app, Cx.comp_f, AddMonoidHom.comp_apply, toGr_gen]
    change (SC.normal _).f _ (vec _) = 0
    rw [vec, write_degenerate ((reset i).app R x) i (by simp [reset_apply]), SC.normal_σ]

def res (n : ℕ) : Gr n ⟶ Gr n :=
  inv (toGr n) ≫ graded n

lemma toGr_res (n : ℕ) : toGr n ≫ res n = graded n :=
  IsIso.hom_inv_id_assoc ..

lemma res_vec {R} (x : (Cube n).obj R) :
    ((res n).app R).f (-n) (single.mk _ (vec x)) = single.mk _ (symbol x) := by
  rw [← graded_gen, ← toGr_res, NatTrans.comp_app, Cx.comp_f, AddMonoidHom.comp_apply, toGr_gen]

lemma pg_res (n : ℕ) : pg n ≫ res n = res n := by
  refine NatTrans.ext (funext fun R => gr_ext fun x => ?_)
  rw [NatTrans.comp_app, Cx.comp_f, AddMonoidHom.comp_apply]
  let g := (((res n).app R).f (-n)).comp (single.mk (-n))
  change g ((SC.normal _).f _ (vec x)) = g (vec x)
  refine SC.fixed_chain_cochain _ ?_ _
  intro m h i s q
  obtain rfl : n = m+1 := by omega
  rw [single_vec, map_rat_smul, show g (vec _) = 0 from ?_, smul_zero]
  exact (res_vec _).trans (by rw [symbol_eq_zero _ i (σ_letter s i), map_zero])

lemma factorial_ne (n : ℕ) : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)

lemma grade_gen (G : Geometric F) (z : F.H (Gr n) d) :
    ∃ y ∈ crossed F n d, F.map (pg n) d (F.map (graded n) d y) = F.map (pg n) d z := by
  obtain ⟨x,rfl⟩ := (F.weq_iso (toGr n) d).2 z
  obtain ⟨y,hy,e⟩ := reduce F n (F.map (toGr n ≫ pg n) d)
    (fun i z => by rw [Probe.push, ← F.map_comp_apply, pg_reset]; simp) x
  rw [F.map_comp_apply, F.map_comp_apply] at e
  refine ⟨(n.factorial : ℚ)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [map_rat_smul, graded_crossed G hy, inv_smul_smul₀ (factorial_ne _), e]

lemma grade_free (G : Geometric F) {x} (hx : x ∈ crossed F n d)
    (h : F.map (pg n) d (F.map (graded n) d x) = 0) : x = 0 := by
  replace h := congrArg (F.map (res n) d) h
  rw [← F.map_comp_apply, pg_res, map_zero, graded_crossed G hx, map_rat_smul,
    ← F.map_comp_apply, toGr_res, graded_crossed G hx, smul_eq_zero_iff_right (factorial_ne _),
    smul_eq_zero_iff_right (factorial_ne _)] at h
  exact (F.weq_iso (toGr n) d).1 (h.trans (map_zero _).symm)

/-! ## Skeleta -/

abbrev C (j : ℤ) := cutF U j
abbrev pc (j : ℤ) : C j ⟶ C j := cutF.map P j

lemma pc_idem (j) (x : F.H (C j) d) : F.map (pc j) d (F.map (pc j) d x) = F.map (pc j) d x := by
  have h : P ≫ P = P := NatTrans.ext (funext fun _ => SC.normal_idem _)
  rw [← F.map_comp_apply, ← cutF.map_comp, h]

lemma pc_proj (n : ℕ) (x : F.H (C (-n)) d) :
    F.map (cutF.proj U (-n)) d (F.map (pc _) d x) =
      F.map (pg n) d (F.map (cutF.proj U (-n)) d x) := by
  rw [← F.map_comp_apply, cutF.map_proj, F.map_comp_apply]

lemma pc_step_ker (G : Geometric F) {j : ℤ} (e : -(n : ℤ)+1=j)
    (x : F.H (C j) d)
    (h : F.map (cutF.step U (by omega : -(n : ℤ) ≤ j)) d x = 0) :
    F.map (pc j) d x = 0 := by
  have s := cutF.rows U e
  have t : d-1+1=d := sub_add_cancel d 1
  obtain ⟨z,rfl⟩ := ((F.les s).left t x).mp h
  rw [← AddMonoidHom.comp_apply,
    ← F.δ_naturality s s (pc j) (pc _) (pg n) rfl (cutF.map_proj P _).symm,
    AddMonoidHom.comp_apply]
  obtain ⟨y, _, hy⟩ := grade_gen G z
  refine ((F.les s).right t _).mpr ⟨F.map (pc _) _ (F.map (cut n) _ y), ?_⟩
  rw [pc_proj, ← F.map_comp_apply (cut n), hy]

lemma pc_ker (G : Geometric F) (n : ℕ) (x : F.H (C (-n)) d)
    (h : F.map (cutF.incl U _) d x = 0) : F.map (pc _) d x = 0 := by
  let step {a b : ℕ} (hab : a ≤ b) := F.map (cutF.step U (by omega : -(b:ℤ) ≤ -a)) d
  have T := cutF.direct F U d
  obtain ⟨m,e,y⟩ := T.eq_zero h
  replace y : F.map (pc _) d (step e x) = 0 := by rw [show step e x = 0 from y, map_zero]
  induction e with
  | refl =>
    rw [show step le_rfl x = x from T.step_refl n x] at y
    exact y
  | @step m e ih =>
    apply ih
    rw [← pc_idem]
    apply pc_step_ker (n := m+1) G (by omega)
    rw [← F.map_comp_apply (pc _) (cutF.step ..), cutF.map_step, F.map_comp_apply]
    change F.map (pc _) d (step (Nat.le_succ _) (step e x)) = 0
    exact (congrArg _ (T.step_trans e (Nat.le_succ _) x)).symm.trans y

lemma incl_pc (j) (x : F.H (C j) d) :
    F.map (cutF.incl U _) d (F.map (pc _) d x) = F.map (cutF.incl U _) d x := by
  rw [← F.map_comp_apply, cutF.map_incl, F.map_comp_apply, P_id]; rfl

def filtration (F : RingProbe) (d j : ℤ) : AddSubgroup (F.H U d) :=
  (F.map (cutF.incl U j) d).range

lemma filtration_anti (F : RingProbe) (d) : Antitone (filtration F d) := by
  rintro _ _ h _ ⟨x,rfl⟩
  exact ⟨F.map (cutF.step U h) d x, (F.map_comp_apply ..).symm⟩

lemma lower (G : Geometric F) (n : ℕ) (x : F.H (C (-n)) d) :
    F.map (cutF.incl U _) d x ∈ filtration F d (-n+1) ↔
      F.map (pg n) d (F.map (cutF.proj U _) d x) = 0 := by
  have E := (F.les (cutF.rows U (rfl : -(n:ℤ)+1=_))).mid d
  constructor
  · rintro ⟨y,h⟩
    let z := F.map (cutF.step U (Int.le_add_one le_rfl)) d y
    have e : F.map (pc _) d x = F.map (pc _) d z := by
      rw [← sub_eq_zero, ← map_sub]
      refine pc_ker G n _ ?_
      rw [map_sub, sub_eq_zero]
      unfold z
      rw [← h, ← F.map_comp_apply]; rfl
    rw [← pc_proj, e, pc_proj, (E z).mpr ⟨y,rfl⟩, map_zero]
  · rw [← pc_proj]
    intro h
    obtain ⟨y,e⟩ := (E _).mp h
    use y
    rw [← incl_pc _ x, ← e, ← F.map_comp_apply]; rfl

@[expose] public def inclusion (F : RingProbe) (d : ℤ) (n : ℕ) :
    (crossed F n d) →+ F.H UnitsChains d :=
  (F.map (σ n) d).comp (crossed F n d).subtype.toAddMonoidHom

lemma inclusion_eq (y : crossed F n d) :
    inclusion F d n y = F.map (cutF.incl U _) d (F.map (cut n) d y) :=
  F.map_comp_apply (cut n) (cutF.incl U _) d y

/-- Canonical splitting under any geometric probe. -/
public theorem decomposition (G : Geometric F) (d : ℤ) : Splitting (inclusion F d) := by
  have step (n : ℕ) : -((n+1:ℕ):ℤ)+1 = -n := by omega
  refine Splitting.of_filtration _ (fun n => filtration F d (-n + 1)) ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨x,rfl⟩
    rw [(cutF.null F (P := U) (fun _ => chains_isLE _) (by decide) d).allEq x 0, map_zero]
    exact zero_mem _
  · intro n; exact filtration_anti _ _ (by omega)
  · intro z
    obtain ⟨n,x,rfl⟩ := (cutF.direct F U d).surj z
    exact ⟨n+1, by rw [step]; exact ⟨x,rfl⟩⟩
  · intro n y
    rw [step, inclusion_eq]
    exact ⟨_,rfl⟩
  · intro n z
    rw [step]
    rintro ⟨x,rfl⟩
    obtain ⟨y,hy,e⟩ := grade_gen G (F.map (cutF.proj U _) d x)
    refine ⟨⟨y,hy⟩, ?_⟩
    rw [inclusion_eq, ← map_sub, lower G, map_sub, map_sub, ← F.map_comp_apply (cut n)]
    exact sub_eq_zero.mpr e.symm
  · intro n y
    rw [inclusion_eq, lower G, ← F.map_comp_apply (cut n)]
    exact fun h => Subtype.ext (grade_free G y.2 h)

end Cube
end OAI.NumberTheory.Transcendence.MixedTate.DAK
