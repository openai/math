module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Augmentation quotients

Here we record simultaneous coinvariants for a set of operators `S`,
keeping the residue action of one distinguished `g`. Projective
presentations are unique and persist through scalar extension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away

open Module

variable {G K : Type} [Group G] [Field K]

def aug (X : FRep K G) (S : Set G) : Submodule K X :=
  Submodule.span K {z | ∃ g ∈ S, ∃ x, z = X.ρ g x - x}

theorem diff_mem_aug {X : FRep K G} {S : Set G} {g} (hg : g ∈ S) (x : X) :
    X.ρ g x - x ∈ aug X S :=
  Submodule.subset_span ⟨g,hg,x,rfl⟩

variable {V W : Type} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- `T` presents the residual action after quotient by the augmentation. -/
def Presents (X : FRep K G) (S : Set G) (g : G) (T : End K V) : Prop :=
  ∃ p : X →ₗ[K] V, Function.Surjective p ∧ LinearMap.ker p = aug X S ∧
    ∀ x, p (X.ρ g x) = T (p x)

namespace Presents

variable {X Y : FRep K G} {S : Set G} {g : G} {T : End K V}

theorem mk (p : X →ₗ[K] V) (i : V →ₗ[K] X)
    (act : ∀ x, p (X.ρ g x) = T (p x))
    (kill : ∀ a ∈ S, ∀ x, p (X.ρ a x) = p x)
    (pi : ∀ x, p (i x) = x)
    (ip : ∀ x, x - i (p x) ∈ aug X S) :
    Presents X S g T := by
  refine ⟨p, fun x ↦ ⟨_,pi x⟩, le_antisymm ?_ ?_, act⟩
  · intro x hx
    simpa [LinearMap.mem_ker.mp hx] using ip x
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,rfl⟩
    exact LinearMap.mem_ker.mpr (by rw [map_sub, kill a ha, sub_self])

theorem split (h : Presents X S g T) :
    ∃ (p : X →ₗ[K] V) (i : V →ₗ[K] X), (∀ x, p (X.ρ g x) = T (p x)) ∧
      (∀ a ∈ S, ∀ x, p (X.ρ a x) = p x) ∧ (∀ x, p (i x) = x) ∧
      (∀ x, x - i (p x) ∈ aug X S) := by
  obtain ⟨p,hp,k,act⟩ := h
  obtain ⟨i,hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have pi (x) : p (i x) = x := LinearMap.congr_fun hi x
  refine ⟨p,i,act,?_,pi,?_⟩
  · intro a ha x
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, k]
    exact diff_mem_aug ha x
  · intro x
    rw [← k, LinearMap.mem_ker, map_sub, pi, sub_self]

theorem unique (h : Presents X S g T) {U : End K W} (k : Presents X S g U) :
    ∃ e : V ≃ₗ[K] W, ∀ x, e (T x) = U (e x) := by
  obtain ⟨p,hp,kp,ap⟩ := h
  obtain ⟨q,hq,kq,aq⟩ := k
  obtain ⟨i,hi⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have pi (x) : p (i x) = x := LinearMap.congr_fun hi x
  let f := q.comp i
  have eq {x y} : q x = q y ↔ p x = p y := by
    simp_rw [← sub_eq_zero (a := q x), ← sub_eq_zero (a := p x),
      ← map_sub, ← LinearMap.mem_ker, kq, kp]
  have fp (x) : f (p x) = q x := eq.mpr (pi _)
  have inj : Function.Injective f := fun x y h ↦ (pi x).symm.trans ((eq.mp h).trans (pi y))
  have sur : Function.Surjective f := by
    intro w; obtain ⟨x,rfl⟩ := hq w
    exact ⟨_,fp x⟩
  refine ⟨LinearEquiv.ofBijective f ⟨inj,sur⟩, ?_⟩
  intro x; obtain ⟨x,rfl⟩ := hp x
  change f (T (p x)) = U (f (p x))
  rw [← ap, fp, fp, aq]

open scoped TensorProduct

theorem base (h : Presents X S g T) (L : Type) [Field L] [Algebra K L] :
    Presents (X.baseChange L) S g (T.baseChange L) := by
  obtain ⟨p,i,act,kill,pi,ip⟩ := h.split
  have acteq (a) : (X.baseChange L).ρ a = (X.ρ a).baseChange L := rfl
  let A : Submodule L (L ⊗[K] X) := aug (X.baseChange L) S
  have map (c : L) : aug X S ≤ Submodule.comap (TensorProduct.mk K L X c) (A.restrictScalars K) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,rfl⟩
    change c ⊗ₜ[K] (X.ρ a x - x) ∈ A
    rw [TensorProduct.tmul_sub, ← LinearMap.baseChange_tmul]
    exact diff_mem_aug (X := X.baseChange L) ha _
  refine mk (p.baseChange L) (i.baseChange L) ?_ ?_ ?_ ?_
  · rw [acteq]
    intro x
    exact LinearMap.congr_fun
      (show (p.baseChange L).comp ((X.ρ g).baseChange L) =
        (T.baseChange L).comp (p.baseChange L) by
        rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp, show p.comp _ = T.comp p from LinearMap.ext act]) x
  · intro a ha
    rw [acteq]
    exact fun x ↦ LinearMap.congr_fun
      (show (p.baseChange L).comp ((X.ρ a).baseChange L) = p.baseChange L by
        rw [← LinearMap.baseChange_comp, show p.comp _ = p from LinearMap.ext (kill a ha)]) x
  · intro x
    induction x with
    | tmul => rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, pi]
    | add _ _ hx hy => rw [map_add, map_add, hx, hy]
  · change ∀ x : L ⊗[K] X, x - (i.baseChange L) ((p.baseChange L) x) ∈ A
    intro x
    induction x with
    | tmul c x =>
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, ← TensorProduct.tmul_sub]
      exact map c (ip x)
    | add _ _ hx hy =>
      rw [map_add, map_add, add_sub_add_comm]
      exact A.add_mem hx hy

theorem move_aug (e : X →ₗ[K] Y) (he : ∀ a x, e (X.ρ a x) = Y.ρ a (e x))
    {x : X} (hx : x ∈ aug X S) : e x ∈ aug Y S := by
  have : aug X S ≤ (aug Y S).comap e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,x,rfl⟩
    change e _ ∈ aug Y S
    rw [map_sub, he]
    exact diff_mem_aug ha _
  exact this hx

theorem iso (h : Presents X S g T) (e : X.Iso Y) : Presents Y S g T := by
  obtain ⟨e⟩ := e
  let f := e.toLinearEquiv
  have act (a x) : f (X.ρ a x) = Y.ρ a (f x) := e.isIntertwining _ _ a x
  have rev (a y) : f.symm (Y.ρ a y) = X.ρ a (f.symm y) :=
    f.injective (by rw [act, f.apply_symm_apply, f.apply_symm_apply])
  obtain ⟨p,i,ap,kill,pi,ip⟩ := h.split
  refine mk (p.comp f.symm.toLinearMap) (f.toLinearMap.comp i) ?_ ?_ ?_ ?_
  · intro y
    change p (f.symm _) = _
    rw [rev, ap]
    rfl
  · intro a ha y
    change p (f.symm _) = _
    rw [rev, kill a ha]
    rfl
  · intro v
    change p (f.symm (f _)) = _
    rw [f.symm_apply_apply, pi]
  · intro y
    have := move_aug f.toLinearMap act (ip (f.symm y))
    rw [map_sub, LinearEquiv.coe_coe, f.apply_symm_apply] at this
    exact this

theorem copies (h : Presents X S g T) (n : ℕ) :
    Presents (X.copies n) S g (LinearMap.piMap (fun _ : Fin n ↦ T)) := by
  let L (j : Fin n) : X →ₗ[K] X.copies n := LinearMap.single K (fun _ ↦ X) j
  have hm (j) (a : G) (x : X) : L j (X.ρ a x) = (X.copies n).ρ a (L j x) := by
    funext k
    change (Pi.single j (X.ρ a x) : Fin n → X) k = X.ρ a ((Pi.single j x : Fin n → X) k)
    by_cases hk : k = j <;> simp [hk]
  obtain ⟨p,i,ap,kill,pi,ip⟩ := h.split
  refine mk (LinearMap.piMap (fun _ ↦ p)) (LinearMap.piMap (fun _ ↦ i))
    (fun x ↦ funext fun j ↦ ap _) (fun a ha x ↦ funext fun j ↦ kill a ha _)
    (fun x ↦ funext fun j ↦ pi _) ?_
  intro x
  have : (fun j ↦ x j - i (p (x j))) = ∑ j : Fin n, (Pi.single j (x j - i (p (x j))) : Fin n → X) := by
    funext j
    simp
  change (fun j ↦ x j - i (p (x j))) ∈ aug (X.copies n) S
  rw [this]
  exact (aug (X.copies n) S).sum_mem fun j _ ↦ move_aug (L j) (hm j) (ip _)

/-- If `X` here becomes a sum of copies of `Y`, then `T` becomes conjugate
to the same number of copies of `U`. -/
theorem compare (h : Presents X S g T)
    {L Z : Type} [Field L] [Algebra K L] [AddCommGroup Z] [Module L Z]
    {Y : FRep L G} {U : End L Z} (k : Presents Y S g U)
    {n} (e : (X.baseChange L).Iso (Y.copies n)) :
    ∃ f : (L ⊗[K] V) ≃ₗ[L] (Fin n → Z), ∀ x,
      f (T.baseChange L x) = LinearMap.piMap (fun _ ↦ U) (f x) :=
  ((h.base L).iso e).unique (k.copies _)

end Presents
end OAI.NumberTheory.Langlands.WeightMonodromy.Away
