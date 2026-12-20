module

public import OAI.NumberTheory.RankCircuits.WBase
public import OAI.NumberTheory.RankCircuits.Spectrum.Model

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes}

instance (M : Model S (Cp p)) : WBase M.A where
  one_le := M.unit
  norm_pow x n h := M.power x n (Nat.pos_of_ne_zero h)

lemma Action.pow_support {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    (e : Action S K A) (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : e.e F U x = x) (n : ℕ) (hn : n ≠ 0) :
    e.e F ((n : ℝ) • U) (x ^ n) = x ^ n := by
  replace hn : 1 ≤ n := Nat.pos_of_ne_zero hn
  induction n, hn using Nat.le_induction with
  | base => simpa using hx
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    apply e.mul F (h.smul hn') h (h.smul (by positivity)) _ ih hx
    rw [h.convex.add_smul hn'.le zero_le_one, one_smul]

namespace Model

variable (M : Model S (Cp p))

lemma scale_pos (p : Nat.Primes) (j : ℤ) : 0 < (p.val : ℝ)^j :=
  zpow_pos (by exact_mod_cast p.property.pos) _

private def seqAct : Action S (Cp p) (ℤ → M.A) where
  e F U :=
    { toFun := fun x j => M.act.e F (((p.val : ℝ)^j) • U) (x j)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  univ F x := by ext j; simp [smul_set_univ₀ (scale_pos p j).ne', M.act.univ]
  empty F x := by ext j; simp [M.act.empty]
  cut F _ _ _ h x := by
    ext j
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne', half_smul _ _ t] using M.act.cut F (h.smul t) (x j)
  inter F _ _ h g x := by
    ext j
    have t := scale_pos p j
    simpa [smul_set_inter₀ t.ne'] using M.act.inter F (h.smul t) (g.smul t) (x j)
  one F _ h h₀ := by
    ext j
    have t := scale_pos p j
    apply M.act.one F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  one_zero F _ h h₀ := by
    ext j
    have t := scale_pos p j
    apply M.act.one_zero F (h.smul t)
    rwa [zero_mem_smul_set_iff t.ne']
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := by
    ext j
    have t := scale_pos p j
    apply M.act.mul F (h₁.smul t) (h₂.smul t) (h₃.smul t)
      _ (congrFun ha j) (congrFun hb j)
    rintro _ ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x+y,h ⟨_,hx,_,hy,rfl⟩,smul_add _ _ _⟩
  cross h _ ha := by
    ext j
    exact M.act.cross (h.smul (scale_pos p j)) (congrFun ha j)


open W

private lemma delta_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x} (hx : M.seqAct.e F U x = x) :
    M.seqAct.e F U (delta p x) = delta p x := by
  rw [delta, map_smul, map_sub, hx]
  congr 2
  ext j
  have t := scale_pos p (j + -1)
  have g := M.act.pow_support F (h.smul t)
    (show M.act.e F _ (x (j + -1)) = _ from congrFun hx (j + -1)) p.val p.property.ne_zero
  have pp : (p.val : ℝ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  have eq : (p.val : ℝ) * (p.val : ℝ)^(j + -1) = (p.val : ℝ)^j := by
    rw [mul_comm, ← zpow_add_one₀ pp]
    simp
  rw [smul_smul, eq] at g
  exact g

private lemma seq_valid (F : Frame S) {n} {U : Set F.M} (h : IsCell U)
    {x} (hx : Valid p n x) : Valid p n (M.seqAct.e F U x) := by
  induction n generalizing U x with
  | zero => simp [Valid]
  | succ n ih =>
    have old : Valid p n x := fun i hi => hx i (Nat.lt_succ_of_lt hi)
    induction h with
    | univ => rwa [M.seqAct.univ]
    | empty =>
      rw [M.seqAct.empty]
      exact (mem_finiteRing p).mp (finiteRing p _).zero_mem
    | @cut U h u b hu hb cutIH =>
      have H : IsCut U u b := ⟨h,hu,hb⟩
      rw [valid_succ]
      refine ⟨fun j => (M.contraction F (H.left.smul (scale_pos p j)) (x j)).trans
        (((valid_succ p).mp hx).1 j), ?_⟩
      let y := M.seqAct.e F (U ∩ half u b) x
      let z := M.seqAct.e F (U ∩ half (-u) (-b)) x
      have hv : Valid p n (delta p (y + z)) := by
        rw [show y + z = M.seqAct.e F U x from M.seqAct.cut F H x]
        exact ((valid_succ p).mp cutIH).2
      let R : Subring (ℤ → M.A) := finiteRing p n
      have hy : y ∈ R := (mem_finiteRing p).mpr (ih H.left old)
      have hz : z ∈ R := (mem_finiteRing p).mpr (ih H.flip.left old)
      have v : Valid p n (delta p y + delta p z) := by
        rw [← mem_finiteRing]
        rw [← mem_finiteRing, delta_add] at hv
        have c {x y} (h : x - y ∈ R) (h' : y ∈ R) : x ∈ R := by
          simpa using R.add_mem h h'
        exact c hv <| (mem_finiteRing p).mpr <| Valid.shift p _ <| (mem_finiteRing p).mp <|
          R.sum_mem fun _ _ => R.mul_mem (R.mul_mem (R.pow_mem hy _) (R.pow_mem hz _))
            (natCast_mem _ _)
      have dy := M.delta_support F H.left (M.seqAct.idempotent F H.left x)
      have dz := M.delta_support F H.flip.left (M.seqAct.idempotent F H.flip.left x)
      have disj : Disjoint (U ∩ half u b) (U ∩ half (-u) (-b)) :=
        disjoint_left.mpr (by simp; exact fun _ _ ht _ => ht.le)
      have g := ih H.left v
      rw [map_add, dy, M.seqAct.disjoint_range F H.left H.flip.left disj dz, add_zero] at g
      exact g

instance instWA : Algebra (Ainf p) (W p M.A) := (scalar M.A).toAlgebra

lemma algebraMap_apply (r : Ainf p) : algebraMap (Ainf p) (W p M.A) r = scalar M.A r := rfl

open Classical in
private def lift (F : Frame S) (U : Set F.M) :
    W p M.A →ₗ[Ainf p] W p M.A :=
  if h : IsCell U then
  { toFun := fun x => W.mk _ fun n => M.seq_valid F h (valid x n)
    map_add' := by intros; apply seq_inj; simp
    map_smul' := by
      intro r x
      apply seq_inj
      simp only [RingHom.id_apply, Algebra.smul_def, M.algebraMap_apply, seq_mk, map_mul]
      ext j
      change M.act.e F _ (seq (scalar M.A r) j * seq x j) = seq (scalar M.A r) j * _
      rw [← ghost_eq,ghost_scalar, ← Algebra.smul_def, ← Algebra.smul_def]
      exact map_smul _ _ _ }
  else 0

private lemma seq_lift (F : Frame S) {U : Set F.M} (h : IsCell U) (x) :
    seq (M.lift F U x) = M.seqAct.e F U (seq x) := by
  simp [lift,h]

/-- Lifted action. -/
def wact : Action S (Ainf p) (W p M.A) where
  e := M.lift
  univ F x := seq_inj (by rw [M.seq_lift F .univ, M.seqAct.univ])
  empty F x := seq_inj (by rw [M.seq_lift F .empty, M.seqAct.empty, map_zero])
  cut F _ _ _ h x := seq_inj (by
    rw [map_add,M.seq_lift F h.left,M.seq_lift F h.flip.left,M.seq_lift F h.cell]
    exact M.seqAct.cut F h _)

  inter F _ _ h g x := seq_inj (by
    rw [M.seq_lift F h,M.seq_lift F g,M.seq_lift F (h.inter g),M.seqAct.inter F h g])
  one F _ h g := seq_inj (by rw [M.seq_lift F h,map_one,M.seqAct.one F h g])
  one_zero F _ h g := seq_inj (by rw [M.seq_lift F h,map_one,map_zero,M.seqAct.one_zero F h g])
  mul F _ _ _ h₁ h₂ h₃ h a b ha hb := seq_inj (by
    rw [M.seq_lift F h₃,map_mul]
    apply M.seqAct.mul F h₁ h₂ h₃ h
    · rw [← M.seq_lift F h₁,ha]
    · rw [← M.seq_lift F h₂,hb])
  cross h _ hx := seq_inj (by
    rw [M.seq_lift _ h.symm.cell]
    apply M.seqAct.cross h
    rw [← M.seq_lift _ h.cell,hx])

lemma ghost_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (j : ℤ) :
    ghost j (M.wact.e F U x) = M.act.e F (((p.val : ℝ)^j) • U) (ghost j x) := by
  rw [ghost_eq,ghost_eq]
  exact congrFun (M.seq_lift F h x) j


lemma D_support (F : Frame S) {U : Set F.M} (h : IsCell U)
    {x : W p M.A} (hx : M.wact.e F U x = x) :
    M.wact.e F U (D x) = D x := by
  change M.lift F U x = x at hx
  apply seq_inj
  change seq (M.lift _ _ _) = _
  rw [M.seq_lift F h,seq_D]
  apply M.delta_support F h
  rw [← M.seq_lift F h,hx]

lemma phi_e (F : Frame S) {U : Set F.M} (h : IsCell U) (x : W p M.A) (i : ℤ) :
    phi i (M.wact.e F U x) = M.wact.e F (((p.val : ℝ)^i) • U) (phi i x) := by
  ext j
  rw [ghost_phi,M.ghost_e F h,M.ghost_e F (h.smul (scale_pos p i)),ghost_phi,
    smul_smul,zpow_add₀ (by exact_mod_cast p.property.ne_zero)]

namespace Symbol

variable {M} {α β : Type} (x : M.Symbol α)

def wval : (α → Ainf p) →ₐ[Ainf p] W p M.A where
  __ := W.eval x.val.toRingHom (fun _ h => x.bound _ zero_le_one h)
  commutes' r := by
    ext i
    change ghost i (W.eval _ _ _) = _
    rw [ghost_eval,algebraMap_apply,ghost_scalar]
    exact x.val.commutes (ghost i r)

lemma ghost_wval (f) (j : ℤ) :
    ghost j (x.wval f) = x.val (fun a => ghost j (f a)) := by
  simp [wval]

lemma wval_map (f : α → β) (g) :
    (x.map f).wval g = x.wval (g ∘ f) := by
  ext i
  rw [ghost_wval,ghost_wval,val_map]
  rfl


lemma phi_wval (f) (i : ℤ) :
    phi i (x.wval f) = x.wval (fun a => phi i (f a)) := by
  ext j
  rw [ghost_phi,ghost_wval,ghost_wval]
  simp

end Symbol
end Model

end OAI.NumberTheory.RankCircuits.Spectrum
