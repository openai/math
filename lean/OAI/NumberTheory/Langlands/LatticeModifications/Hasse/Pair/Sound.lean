module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair.Wind
public import OAI.NumberTheory.Langlands.AG.Lang

import OAI.NumberTheory.Langlands.AG.Cartesian
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.Smooth

/-! # From a fitted frame to an adapted frame -/
public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
open AG _root_.OAI.NumberTheory.Langlands.Witt Lat _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {b n D : ℕ}
    {A B : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
    [CommRing B] [ZeroCast B p] [PerfectRing B p]
    {x : Pair p D n A} {s : Sig b n}

open _root_.CategoryTheory Space

variable {d : ℕ} {I : Type} [DecidableEq I] [Fintype I]

private def Solves (q : ℕ) (M : Matrix I I A) : Prop :=
  ∃ z : (Matrix I I A)ˣ, M * z.val.map (· ^ q) = z.val

private lemma Solves.map {q} {M : Matrix I I A} (w : Solves q M) (φ : A →+* B) :
    Solves q (M.map φ) := by
  obtain ⟨z,e⟩ := w
  let F := (φ.mapMatrix (m:=I))
  refine ⟨Units.map F.toMonoidHom z, ?_⟩
  change F M * (F z.val).map _ = F z.val
  rw [show (F z.val).map (· ^ q) = F (z.val.map (· ^ q)) from
    Matrix.ext fun _ _ => (map_pow φ _ _).symm, ← map_mul, e]

variable [LangMatrixAPI]

private lemma solve_single (hd : 0 < d) {M : Matrix I I A} (hu : IsUnit M) :
    ∃ (B : Type) (_ : CommRing B) (_ : ZeroCast B p) (_ : PerfectRing B p)
      (φ : A →+* B), φ.Etale ∧ Function.Surjective (PrimeSpectrum.comap φ) ∧
        Solves (p ^ d) (M.map φ) := by
  let R := CommAlgCat.of A A
  have : PerfectRing R p := inferInstanceAs (PerfectRing A p)
  obtain ⟨S,φ,z,-,et,sur,e⟩ := LangMatrixAPI.trivialize (R:=R) p d
    (ZeroCast.eq_zero _ _) hd hu.unit

  have iso := (et.rootProj p).isIso_snd_of_isIso
  have hp : IsPerfect p (Spec S) := ⟨(Space.isIso_iff_bijective _).mp iso⟩
  have := (isPerfect_spec p S).mp hp
  refine ⟨S, inferInstance, inferInstance, inferInstance, φ.hom.toRingHom, locally_spec.mp et,
    ?_, z,e⟩
  change Function.Surjective (primeMap φ)
  intro q
  obtain ⟨t,rfl⟩ := (ptSpec R).surjective q
  obtain ⟨u,rfl⟩ := sur t
  exact ⟨_,(ptSpec_ptMap _ _).symm⟩


private lemma solve_all (hd : 0 < d)
    (m : ∀ a : s.Jump, Matrix a.Block a.Block A) (hu : ∀ a, IsUnit (m a))
    (S : Finset s.Jump) :
    ∃ (B : Type) (_ : CommRing B) (_ : ZeroCast B p) (_ : PerfectRing B p)
      (φ : A →+* B), φ.Etale ∧ Function.Surjective (PrimeSpectrum.comap φ) ∧
        ∀ a ∈ S, Solves (p ^ d) ((m a).map φ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨A,inferInstance,inferInstance,inferInstance,RingHom.id _,
      RingHom.Etale.of_bijective Function.bijective_id,
      by rw [PrimeSpectrum.comap_id]; exact Function.surjective_id, by simp⟩
  | @insert a S _ ih =>
    obtain ⟨B,_,_,_,φ,e,u,v⟩ := ih
    obtain ⟨C,_,_,_,ψ,e',u',w⟩ := solve_single (p:=p) hd ((hu a).map φ.mapMatrix)
    refine ⟨C,inferInstance,inferInstance,inferInstance,ψ.comp φ,
      RingHom.Etale.stableUnderComposition _ _ e e',
      by rw [PrimeSpectrum.comap_comp]; exact u.comp u', ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact w
    · exact (v j hj).map ψ

omit [LangMatrixAPI] in
private lemma assemble (z : ∀ a : s.Jump, (Matrix a.Block a.Block A)ˣ) :
    ∃ u : MatUnit n A, s.Upper u ∧
      ∀ a, ∀ i j : a.Block, u.val i j = (z a).val i j := by
  classical
  let send (i : (a : s.Jump) × a.Block) := i.2.val
  have bij : Function.Bijective send := by
    refine ⟨?_,fun i => ⟨⟨_,i,s.in_idx i⟩,rfl⟩⟩
    rintro ⟨a,i⟩ ⟨b,j⟩ (h : i.val = j.val)
    have e : a = b := i.property.idx_eq.symm.trans (by rw [h,j.property.idx_eq])
    subst b
    have := Subtype.ext h
    subst j; rfl
  let e := Equiv.ofBijective send bij
  let F := (Matrix.reindexRingEquiv A e).toRingHom.comp
    (Matrix.blockDiagonal'RingHom _ A)
  let v : (∀ a : s.Jump, Matrix a.Block a.Block A)ˣ :=
    ⟨fun a => (z a).val,fun a => (z a).inv,
      funext fun a => (z a).val_inv,funext fun a => (z a).inv_val⟩
  let u : MatUnit n A := Units.map F.toMonoidHom v
  have entry (a b) (i : Sig.Jump.Block a) (j : Sig.Jump.Block b) :
      u.val i j = Matrix.blockDiagonal' v.val ⟨a,i⟩ ⟨b,j⟩ := by
    change Matrix.blockDiagonal' v.val (e.symm (e ⟨a,i⟩)) (e.symm (e ⟨b,j⟩)) = _
    rw [e.symm_apply_apply,e.symm_apply_apply]

  refine ⟨u,?_,fun a i j => (entry _ _ i j).trans (Matrix.blockDiagonal'_apply_eq ..)⟩
  intro d i j hj hi
  have ne : s.idx i ≠ s.idx j := by
    intro eq
    have w := ((s.in_idx j).lt d).mp hj
    rw [← eq] at w
    exact hi.not_gt (((s.in_idx i).lt d).mpr w)
  exact (entry _ _ ⟨i,s.in_idx i⟩ ⟨j,s.in_idx j⟩).trans
    (Matrix.blockDiagonal'_apply_ne _ _ _ ne)

lemma Fit.sound {g : x.Graph s} {f : MatUnit n A} (hf : Fit g f) (hg : g.Full)
    (hx : x.M = Lat.std p n A) (h : s.Stable) (hd : 0 < D) :
    ∃ (B : Type) (_ : CommRing B) (_ : ZeroCast B p) (_ : PerfectRing B p)
      (φ : A →+* B), φ.Etale ∧ Function.Surjective (PrimeSpectrum.comap φ) ∧
        ∃ z, Ringing (g.map φ) z := by
  choose m w using hf.wind hg hx h
  obtain ⟨B,_,_,_,φ,e,u,v⟩ := solve_all (p:=p) (Nat.mul_pos hd s.turns_pos)
    m (fun a => (w a).unit hf hg hx) Finset.univ
  choose z eq using fun a => v a (Finset.mem_univ a)
  obtain ⟨t,r,j⟩ := assemble z
  refine ⟨B,inferInstance,inferInstance,inferInstance,φ,e,u,MatUnit.map φ f * t, ?_⟩
  rw [(hf.map φ).ring_mul (hg.mapped φ) (std_change hx φ) (fun a => (w a).change φ)]

  refine ⟨r, ?_⟩
  intro a i
  simp only [j]
  exact funext fun k => congrArg (fun M => M k i) (eq a)

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
