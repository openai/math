module

public import OAI.NumberTheory.Transcendence.Curves.Paths.GalMatrix
public import OAI.NumberTheory.Transcendence.Curves.Algebra
public import OAI.NumberTheory.Transcendence.Curves.Paths.Monodromy

/-! # Finite path sheets

Interfaces for arithmetic covers carrying concrete monodromy labels.

* `Cover.FrameSheets`: fibers labeled by full frames of truncated path
  modules (modulo any positive integer).
* `Line.PathSheets`: the characteristic path cover itself, with fibers
  identified with the actual images.

These are schemes over the original number field, with markings at all
complex points compatible with arbitrary Galois conjugation. Also includes
arithmetic splitting covers of polynomially bounded degree.

Both interfaces are assembly nodes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Series Matrix Function

variable {k : Type} [Field k] {L : Line k}

namespace Cover

/-- A finite étale cover over A, presented as a cover of the line and
a map. The tags label fibers over A as full sets of linear frames on
the truncated path module from a fixed basepoint. -/
structure FrameSheet (A : Cover L) (a : Sol (RingHom.id k) A) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  proj : A →ₐ[L.R] E
  tag {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (u : E.Pt ι) : GL (Word α n) (ZMod m)
  bijective {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) :
    Bijective fun u => (pull proj u, tag b u)
  tag_tr {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α) {u v : E.Pt ι} (p : ProPath u v) :
    tag b v = labelGL (b.proLabel (ZMod m) n (p.map (pullC proj ι))) * tag b u
  tag_conj {ι ι' : k →+* ℂ} (b : PathBasis (A.Pt ι) α) (b' : PathBasis (A.Pt ι') α)
      {σ : Gal(ℂ/ℚ)} {u : E.Pt ι} {u' : E.Pt ι'} (h : Sol.Conj σ u u') :
    tag b' u' = GeneralLinearGroup.map (ZHat.mod m)
      (b.galMatrix n b' (a.extend ι) (pull proj u) (a.extend ι') (pull proj u') σ) * tag b u
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ A.deg.factorial * m ^ (Nat.card (Word α n) ^ 2 * A.deg)

class FrameSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {A : Cover L} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (A.Pt ι) α)
    (a : Sol (RingHom.id k) A) (n m : ℕ) [NeZero m] :
    Nonempty (A.FrameSheet a α n m)

namespace FrameSheet

variable {A : Cover L} {a : Sol (RingHom.id k) A} {α : Type}
  [Finite α] [DecidableEq α] {n m : ℕ} [NeZero m]

variable (s : A.FrameSheet a α n m)
  {ι : k →+* ℂ} (b b' : PathBasis (A.Pt ι) α)

def label (z : ℂ) :
    s.E.Fiber ι z ≃ A.Fiber ι z × GL (Word α n) (ZMod m) :=
  Equiv.ofBijective (fun u => (pullFiber s.proj u, s.tag b u.val)) (by
    constructor
    · intro u v h
      exact Subtype.ext ((s.bijective b).1 (congrArg (fun t => (t.1.val, t.2)) h))
    · rintro ⟨x, g⟩
      obtain ⟨u, h⟩ := (s.bijective b).2 (x.val, g)
      have hx : pull s.proj u = x.val := congrArg Prod.fst h
      have hz : s.E.z u = z := by rw [← z_pull s.proj, hx, x.property]
      have hg : s.tag b u = g := congrArg Prod.snd h
      exact ⟨⟨u, hz⟩, Prod.ext (Subtype.ext hx) hg⟩)

@[simp] theorem label_apply (z) (u : s.E.Fiber ι z) :
    s.label b z u = (pullFiber s.proj u, s.tag b u.val) := rfl

@[simp] theorem pullFiber_label_symm (z) (xg) :
    pullFiber s.proj ((s.label b z).symm xg) = xg.1 :=
  congrArg Prod.fst ((s.label b z).apply_symm_apply xg)

@[simp] theorem tag_label_symm (z) (xg) :
    s.tag b ((s.label b z).symm xg).val = xg.2 :=
  congrArg Prod.snd ((s.label b z).apply_symm_apply xg)

include b in
theorem deg_eq :
    s.E.deg = A.deg * Nat.card (GL (Word α n) (ZMod m)) := by
  have hz := (A.eval_isUnit (a.extend ι)).ne_zero
  have h := Nat.card_congr (s.label b (A.z (a.extend ι)))
  rw [Nat.card_prod, Nat.card_eq_fintype_card, s.E.card_fiber hz,
    Nat.card_eq_fintype_card, A.card_fiber hz] at h
  exact h

theorem tag_proMonodromy {x y : U (L.poles ι)} (p : ProPath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.proMonodromy p u).val =
      labelGL (b.proLabel (ZMod m) n (A.proLift p (pullFiber s.proj u))) * s.tag b u.val := by
  rw [s.tag_tr b (s.E.proLift p u), proLift_pull]
  congr 2
  exact Subtype.ext (b.proBetti_cast ..).symm

theorem tag_change [ProGalois] (u : s.E.Pt ι) :
    s.tag b' u =
      b.transportGL (ZMod m) n b' (a.extend ι) (.refl (pull s.proj u)) * s.tag b u := by
  have h := s.tag_conj b b' (.one u)
  rwa [PathBasis.galMatrix_change, PathBasis.map_transportGL] at h

theorem tag_monodromy_same {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [← proMonodromy_of, tag_proMonodromy, proLift_of, PathBasis.transportGL_same_eq]
  congr 2
  apply Subtype.ext
  simp

theorem tag_monodromy [ProGalois]
    {x y : U (L.poles ι)} (p : πpath x y) (u : s.E.Fiber ι x) :
    s.tag b' (s.E.monodromy p u).val =
      b.transportGL (ZMod m) n b' (a.extend ι) (A.lift p (pullFiber s.proj u)) * s.tag b u.val := by
  rw [tag_monodromy_same, s.tag_change b b', ← mul_assoc]
  erw [PathBasis.transportGL_mul, Path.Homotopic.Quotient.refl_trans]
  rfl

end FrameSheet
end Cover

abbrev Cover.asFinEt (E : Cover L) : FinEt k L.R where
  carrier := E

namespace Cover

variable (E : Cover L)

section
variable {M : Type} [CommRing M] {ι : k →+* M}

def fiberOfSolEq (x : Sol ι L.R) (z : M) (e : x L.t = z) :
    Sol x.toRingHom E ≃ E.Fiber ι z :=
  (Sol.restrictFiberEquiv E x).symm.trans <| Equiv.subtypeEquiv (.refl _) <|
    fun _ => ⟨fun h => (congrArg (fun v : Sol ι L.R => v L.t) h).trans e,
      fun h => L.sol_ext (h.trans e.symm)⟩

def fiberOfSol (x : Sol ι L.R) :
    Sol x.toRingHom E ≃ E.Fiber ι (x L.t) :=
  E.fiberOfSolEq x (x L.t) rfl

@[simp] theorem fiberOfSolEq_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e u).val a = u a := rfl

@[simp] theorem fiberOfSolEq_symm_apply (x : Sol ι L.R) (z e u a) :
    (E.fiberOfSolEq x z e).symm u a = u.val a := rfl

@[simp] theorem fiberOfSol_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x u).val a = u a := rfl

@[simp] theorem fiberOfSol_symm_apply (x : Sol ι L.R) (u a) :
    (E.fiberOfSol x).symm u a = u.val a := rfl

end

variable {ι : k →+* ℂ} {x y : Sol ι L.R} {z w : U (L.poles ι)}

theorem fiberOfSolEq_tr (hx : x L.t = z) (hy : y L.t = w)
    (p : ProPath x y) (q : ProPath z w)
    (h : q = (p.map (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι)))).cast
      (Subtype.ext hx.symm) (Subtype.ext hy.symm))
    (u : E.asFinEt.Fiber x) :
    E.fiberOfSolEq y w hy (E.asFinEt.tr p u) =
      E.proMonodromy q (E.fiberOfSolEq x z hx u) := by
  obtain ⟨r, hr⟩ := (E.asFinEt.tr_eq_iff p u _).mp rfl
  refine (E.proMonodromy_eq q _ _ r ?_).symm
  erw [ProPath.map_comp r (E.asFinEt.proj ι) (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι))),
    hr, ProPath.map_cast, h, ProPath.cast_cast]
  rfl

theorem fiberOfSol_tr (p : ProPath x y) (u : E.asFinEt.Fiber x) :
    E.fiberOfSol y (E.asFinEt.tr p u) =
      E.proMonodromy (p.map (L.solEquiv ι : C(Sol ι L.R, U (L.poles ι)))) (E.fiberOfSol x u) :=
  E.fiberOfSolEq_tr (z := L.solEquiv ι x) (w := L.solEquiv ι y) rfl rfl p _ rfl u

theorem card_asFinEt_fiber (x : Sol ι L.R) :
    Nat.card (E.asFinEt.Fiber x) = E.deg := by
  exact (Nat.card_congr (E.fiberOfSol x)).trans (by
    rw [Nat.card_eq_fintype_card, E.card_fiber (L.eval_isUnit x).ne_zero])

end Cover

namespace Line

/-- Path sheet. Connected geometric monodromy is precisely the
truncated path image in the specified coefficients. -/
structure PathSheet (L : Line k) (a : Sol (RingHom.id k) L.R) (α : Type)
    [Finite α] [DecidableEq α] (n m : ℕ) [NeZero m] where
  E : Cover L
  label {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) (x : Sol ι L.R) :
    E.asFinEt.Fiber x ≃ magnusImage (ZMod m) α n
  label_tr {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) {x y : Sol ι L.R}
      (p : ProPath x y) (u : E.asFinEt.Fiber x) :
    label b y (E.asFinEt.tr p u) = b.proLabel (ZMod m) n p * label b x u
  label_conj {ι ι' : k →+* ℂ} (b : PathBasis (Sol ι L.R) α)
      (b' : PathBasis (Sol ι' L.R) α)
      {x : Sol ι L.R} {x' : Sol ι' L.R} {σ : Gal(ℂ/ℚ)}
      {u : E.asFinEt.Fiber x} {u' : E.asFinEt.Fiber x'} (h : Sol.Conj σ u u') :
    (label b' x' u').val.coeff =
      (GeneralLinearGroup.map (ZHat.mod m)
        (b.galMatrix n b' (a.extend ι) x (a.extend ι') x' σ)).val *ᵥ (label b x u).val.coeff
  regular {K : Type} [Field K] [IsAlgClosed K] (ι : k →+* K) : (E.map ι).Regular
  split : ∃ T : Cover L, T.Regular ∧ E.SplitBy T ∧
    T.deg ≤ m ^ (Nat.card (Word α n) ^ 2)

class PathSheets : Prop where
  nonempty {k : Type} [Field k] [NumberField k] {L : Line k} {α : Type}
    [Finite α] [DecidableEq α] {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α)
    (a : Sol (RingHom.id k) L.R) (n m : ℕ) [NeZero m] :
    Nonempty (L.PathSheet a α n m)

namespace PathSheet

variable {a : Sol (RingHom.id k) L.R} {α : Type} [Finite α] [DecidableEq α]
  {n m : ℕ} [NeZero m] (s : L.PathSheet a α n m)
  {ι : k →+* ℂ} (b : PathBasis (Sol ι L.R) α) {x y : Sol ι L.R}

include b

theorem deg_eq :
    s.E.deg = Nat.card (magnusImage (ZMod m) α n) :=
  (s.E.card_asFinEt_fiber (a.extend ι)).symm.trans (Nat.card_congr (s.label b _))

theorem deg_dvd : s.E.deg ∣ m ^ Nat.card (Word α n) := by
  rw [s.deg_eq b]
  simpa only [Nat.card_eq_fintype_card, ZMod.card] using
    card_magnusImage_dvd (R := ZMod m) (α := α) (n := n)

theorem exists_tr (u : s.E.asFinEt.Fiber x) (v : s.E.asFinEt.Fiber y) :
    ∃ p, s.E.asFinEt.tr p u = v := by
  obtain ⟨p, hp⟩ := b.proLabel_surjective (x := x) (y := y)
    (s.label b y v * (s.label b x u)⁻¹)
  exact ⟨p, (s.label b y).injective (by rw [s.label_tr, hp]; simp)⟩

theorem tr_eq_tr_iff (p q : ProPath x y) (u : s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = s.E.asFinEt.tr q u ↔
      b.proBetti (ZMod m) n p = b.proBetti (ZMod m) n q := by
  rw [← (s.label b y).injective.eq_iff, s.label_tr, s.label_tr, mul_left_inj]
  exact Subtype.val_injective.eq_iff.symm

theorem tr_eq_self_iff (p : ProPath x x) (u : s.E.asFinEt.Fiber x) :
    s.E.asFinEt.tr p u = u ↔ b.proBetti (ZMod m) n p = 1 := by
  simpa using s.tr_eq_tr_iff b p (.refl _) u

end PathSheet
end Line

end OAI.NumberTheory.Transcendence.Curves
