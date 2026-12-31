module

public import OAI.NumberTheory.Langlands.FundamentalCurve.VTape.ScalarOverlap

/-! Matrix overlap laws from the scalar projection inequality. -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [Arith.Ambient R]

open Ctx
open Arith hiding width
open scoped Analysis.Langlands.Frobenius

open MatrixVolume
open scoped BlockNorm
variable {ι : Type} {S : Finset ι} {P Q : ι → ι → LProfile G}
  {k w : ι → ℝ}
variable {κ : Type}

namespace Model

variable {t : VTape R G} {p : TimeMode G} {W : LProfile G → Prop} {a : ℝ}
  (h : Model t p W a)
include h

open Finset Classical

variable [ChargeTensorAPI] [Fintype ι] {D : Sq p.dim ι}

private lemma principal (hp : Presents p W univ P D)
    [Fintype κ] (E : Sq p.dim κ) (f : κ → ι) (hf : Set.BijOn f Set.univ S)
    (he : ∀ i j, D (f i) (f j) = E i j) :
    t.vol S (width a D) P = h.V.v E := by
  obtain rfl : E = D.submatrix f f := Matrix.ext (fun i j => (he i j).symm)
  exact (h.V_submatrix (hp.mono (subset_univ _)) hf).symm

private lemma change_principal (hp : Presents p W univ P D)
    [Fintype κ] (E : Sq p.dim κ) (f : κ → ι) (hf : Set.BijOn f Set.univ S)
    (he : ∀ i j, D (f i) (f j) = E i j) (i : κ) (r : ℝ) :
    t.delta S (width a D) P (f i) r = h.V.delta a E i r := by
  have we : width a D + Pi.single (f i) r = width a (bump a D (f i) r) := by
    funext j
    rw [Pi.add_apply, Pi.single_apply, h.width_bump]
  have e (j l) : bump a D (f i) r (f j) (f l) = bump a E i r j l := by
    simp [bump,Matrix.single,he,(Set.injOn_univ.mp hf.2.1).eq_iff]
  rw [delta,we,h.principal (hp.bump ..) _ f hf e,h.principal hp E f hf he]
  rfl

lemma projection (hD : Herm p.alg D) (i : ι)
    (x : ι → Mat p.dim) (hx : ∀ j, x j ∈ p.alg)
    {s u T : ℝ} (hs : 0 < s) (hu : 0 < u) (hT : u < T) :
    h.V.delta a (augment a D x T) (.inl i) s ≤
      (T-u) * h.V.delta a D i s +
        s * h.V.v (augment a (delete D i) (fun j => x j.val) u) := by
  let D' := augment a D x T
  let E := augment a D x u
  let k := width a D'
  let : DecidableEq (ι ⊕ Unit) := fun _ _ => Classical.propDecidable _
  let z : ι ⊕ Unit := .inr ()
  let d : ι ⊕ Unit → ℝ := Pi.single z (T-u)
  have hD' : Herm p.alg D' := hD.augment hx a T
  obtain ⟨P,hp⟩ := h.present (S := univ) hD'
  have kz : k z = T := by simp [k,D',h.probe_width,z]
  have h0 : 0 ≤ d := by
    intro j
    by_cases hj : j = z <;> simp [d,hj,hT.le]
  have bnd := h.scalar_overlap (A := ∅) (B := {z}) (i := .inl i) hD' hp
    (by simp) (by simp [z]) (by simp) hs.le h0
    (k := k) (by simp [kz,d,hu.le]) (by simp [d,z,Pi.single_apply])
  rw [empty_union, prod_empty, one_mul, prod_singleton, prod_singleton, kz,
    show T - d z = u by simp [d]] at bnd
  have hp' : Presents p W univ P E := hp.of_off (by
    rintro (_|⟨⟩) _ (_|⟨⟩) _ h' <;> first | rfl | contradiction)
  have wk : k - d = width a E := by
    funext j
    rcases j with _|⟨⟩ <;> simp [k,d,z,D',E,h.probe_width]
  let f := Sum.map (fun j : Without i => j.val) (@id Unit)
  have hf : Set.BijOn f Set.univ (univ.erase (Sum.inl i : ι ⊕ Unit)) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨j,hj⟩|_) h; simp [f,hj]; simp [f]
    · rintro (_|_) _ (_|_) _ <;> simp [f,Subtype.ext_iff]
    · rintro (j|j) hj
      · simp at hj
        exact ⟨.inl ⟨j,hj⟩,trivial,rfl⟩
      · exact ⟨.inr j,trivial,rfl⟩
  have full : t.delta ∅ᶜ k P (.inl i) s = h.V.delta a D' (.inl i) s :=
    h.change_principal hp D' id (by simp) (fun _ _ => rfl) (.inl i) s
  have hl : Set.BijOn (Sum.inl : ι → ι ⊕ Unit) Set.univ (({z} : Finset _)ᶜ : Finset (ι ⊕ Unit)) := by
    simp [Set.BijOn,Set.InjOn,Set.MapsTo,Set.SurjOn, Set.subset_def, z]
  rw [wk,full, h.principal hp' (augment a (delete D i) (fun j => x j.val) u) f hf
      (by rintro (_|_) (_|_) <;> rfl),
    h.change_principal hp D _ hl (fun _ _ => rfl) i] at bnd
  unfold D' at bnd
  linarith

lemma overlap {τ : Type} [Fintype κ] [Fintype τ]
    (hD : Herm p.alg D) (i : ι)
    (B : Rect p.dim ι κ) (C : Rect p.dim ι τ)
    (hB : ∀ j l, B j l ∈ p.alg) (hC : ∀ j l, C j l ∈ p.alg) {s : ℝ} (hs : 0 < s) :
    h.V.delta a (hidden a D B) (.inl i) s + h.V.delta a (hidden a D C) (.inl i) s ≤
      h.V.delta a D i s +
        s * h.V.v (hidden a (hidden a (delete D i) (cut B i)) (pad (cut C i))) := by
  let : DecidableEq ((ι ⊕ κ) ⊕ τ) := fun _ _ => Classical.propDecidable _
  let E := hidden a (hidden a D B) (pad C)
  let i' : (ι ⊕ κ) ⊕ τ := .inl (.inl i)
  have baseH (α : Type) : Herm p.alg (base a α) := by
    constructor
    · simp [Matrix.IsHermitian,base,diagVal]
    · intro j l
      by_cases e : j = l
      · subst j; rw [base,Matrix.diagonal_apply_eq]
        exact p.alg.toSubmodule.smul_mem _ p.alg.one_mem
      rw [base,Matrix.diagonal_apply_ne _ e]
      exact p.alg.zero_mem
  have hE : Herm p.alg E := by
    refine (hD.attach hB (baseH κ)).attach ?_ (baseH τ)
    rintro (j|_) l
    · exact hC j l
    · exact p.alg.zero_mem
  let L : Finset ((ι ⊕ κ) ⊕ τ) := univ.image fun j => .inl (.inr j)
  let N : Finset ((ι ⊕ κ) ⊕ τ) := univ.image Sum.inr
  have hz : ∀ j ∈ N ∪ L, ∀ l ∈ N ∪ L, j ≠ l → E j l = 0 := by
    simp [N,L,E,MatrixVolume.hidden,MatrixVolume.attach,pad,base,Matrix.diagonal_apply]
    exact ⟨fun _ _ h e => (h e).elim, fun _ _ h e => (h e).elim⟩
  have hw : ∀ j ∈ N ∪ L, width a E j = 1 := by
    simp [N,L,width,E,MatrixVolume.hidden,MatrixVolume.attach,base,width_diag p.dim_pos h.pos.ne']
  obtain ⟨P,hp⟩ := h.present (S := univ) hE
  have bnd := h.scalar_overlap (k := width a E) (d := 0) (A := N) (B := L) (i := i') hE hp
    (by simp [disjoint_left,N,L]) (by simp [i',N,L]) hz hs.le le_rfl
    (fun j hj => by rw [hw j hj]; exact zero_le_one) (fun _ _ => rfl)
  simp only [Pi.zero_apply, sub_zero] at bnd
  have hprod (X : Finset _) (hx : X ⊆ N ∪ L) := prod_eq_one
    (s := X) (f := width a E) (fun j hj => hw _ (hx hj))
  let f := Sum.map (Sum.map (fun j : Without i => j.val) (@id κ)) (@id τ)
  have hf : Set.BijOn f Set.univ (univ.erase i') := by
    simp [f,i',Set.BijOn,Set.InjOn,Set.MapsTo,Set.SurjOn, Set.subset_def, Subtype.ext_iff]
  rw [hprod _ subset_union_left, hprod _ subset_union_right, hprod _ Subset.rfl,
    one_mul, one_mul, one_mul] at bnd
  rw [← h.change_principal (S := Nᶜ) hp (hidden a D B) Sum.inl (by
        simp [N,Set.BijOn,Set.InjOn,Set.MapsTo,Set.SurjOn])
        (fun _ _ => rfl) (.inl i),
    ← h.change_principal (S := Lᶜ) hp (hidden a D C) (Sum.map Sum.inl id) (by
        simp [L,Set.BijOn,Set.InjOn,Set.MapsTo,Set.SurjOn,Set.subset_def])
        (by rintro (_|_) (_|_) <;> rfl) (.inl i),
    ← h.change_principal (S := (N ∪ L)ᶜ) hp D (fun j => .inl (.inl j)) (by
        simp [L,N,Set.BijOn,Set.InjOn,Set.MapsTo,Set.SurjOn,Set.subset_def])
        (fun _ _ => rfl) i,
    ← h.principal hp (hidden a (hidden a (delete D i) (cut B i)) (pad (cut C i))) f hf (by rintro ((_|_)|_) ((_|_)|_) <;> rfl)]
  exact bnd

private lemma dummy (hD : Herm p.alg D) :
    h.V.delta a (augment a D 0 0) (.inr ()) 1 = h.V.v D := by
  have be : bump a (augment a D 0 0) (.inr ()) 1 = augment a D 0 1 := by
    ext x y : 1
    cases x <;> cases y <;>
      simp [bump, augment, MatrixVolume.attach, Matrix.single, diagVal]
  rw [Volume.delta, be, h.split hD zero_le_one, h.split hD le_rfl]
  ring

lemma two (hD : Herm p.alg D)
    (x y : ι → Mat p.dim) (hx : ∀ i, x i ∈ p.alg) (hy : ∀ i, y i ∈ p.alg)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    v * h.V.v (augment a D x u) + u * h.V.v (augment a D y v) ≤
      u * v * h.V.v D +
        h.V.v (augment a (augment a D x u) (Sum.elim y 0) v) := by
  let : DecidableEq (((ι ⊕ Unit) ⊕ Unit) ⊕ Unit) := fun _ _ => Classical.propDecidable _
  let F := augment a (augment a D x u) (Sum.elim y 0) v
  let E := augment a F 0 0
  have hE : Herm p.alg E :=
    ((hD.augment hx a u).augment (fun i => by
      cases i; exact hy _; exact p.alg.zero_mem) a v).augment (fun _ => p.alg.zero_mem) a 0
  let j : ((ι ⊕ Unit) ⊕ Unit) ⊕ Unit := .inl (.inl (.inr ()))
  let l : ((ι ⊕ Unit) ⊕ Unit) ⊕ Unit := .inl (.inr ())
  have kj : width a E j = u := by simp [E,F,j,h.probe_width]
  have kl : width a E l = v := by simp [E,F,l,h.probe_width]
  have hz : ∀ j' ∈ ({l} : Finset _) ∪ {j}, ∀ l' ∈ ({l} : Finset _) ∪ {j},
      j' ≠ l' → E j' l' = 0 := by
    simp [j,l,E,F,augment,MatrixVolume.attach]
  obtain ⟨P,hp⟩ := h.present (S := univ) hE
  have bnd := h.scalar_overlap (k := width a E) (d := 0) (A := {l}) (B := {j})
    (i := .inr ()) hE hp (by simp [j,l]) (by simp [j,l]) hz zero_le_one le_rfl
    (by simp [kj,kl,hv.le,hu.le]) (fun _ _ => rfl)
  rw [prod_union (by simp [j,l]), prod_singleton, prod_singleton,
    prod_singleton, prod_singleton, kj, kl, mul_comm v u] at bnd
  simp only [Pi.zero_apply, sub_zero, one_mul] at bnd
  rw [← h.dummy (hD.augment hx a u), ← h.dummy (hD.augment hy a v), ← h.dummy hD]
  rw [← h.change_principal (S := {l}ᶜ) hp (augment a (augment a D x u) 0 0)
        (Sum.map Sum.inl id) (by
          simp [l, Set.BijOn, Set.InjOn, Set.MapsTo, Set.SurjOn, Set.subset_def])
        (by rintro (_|_) (_|_) <;> rfl) (.inr ()),
    ← h.change_principal (S := {j}ᶜ) hp (augment a (augment a D y v) 0 0)
        (Sum.map (Sum.map Sum.inl id) id) (by
          simp [j, Set.BijOn, Set.InjOn, Set.MapsTo, Set.SurjOn, Set.subset_def])
        (by rintro ((_|_)|_) ((_|_)|_) <;> rfl) (.inr ()),
    ← h.change_principal (S := ({l} ∪ {j})ᶜ) hp (augment a D 0 0)
        (Sum.map (fun i => .inl (.inl i)) id) (by
          simp [l,j, Set.BijOn, Set.InjOn, Set.MapsTo, Set.SurjOn, Set.subset_def])
        (by rintro (_|_) (_|_) <;> rfl) (.inr ())]
  rw [h.principal hp F Sum.inl (by
        simp [Set.BijOn, Set.InjOn, Set.MapsTo, Set.SurjOn, Set.subset_def])
        (fun _ _ => rfl)] at bnd
  exact bnd

end Model

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape
