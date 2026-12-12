module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.CoordinateChange
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector.Statement
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Reduction to three tasks

* Primitives from geometry
* Tensor kits
* Extract hardware
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector

open Polynomial Matrix Path.Homotopic.Quotient Filter
open scoped Topology

variable {A : Base} {L : Line A} {T y : Type}
  [DecidableEq T] [Fintype T] [DecidableEq y] [Fintype y]
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

abbrev triv : Pack Unit := fun _ _ => 1
abbrev plus (P : Pack n) : Pack (n ⊕ Unit) := Pack.sum P triv

def Primitives : Prop :=
  Wide (plus triv) ∧
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (D) (P : Pack n),
    P.Generic D → Wide (plus P) ∧ Wide (plus P.dual)

def TensorKits : Prop :=
  ∀ ⦃n m : Type⦄ [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    ⦃P : Pack n⦄ ⦃Q : Pack m⦄, Sniffs P → Sniffs Q → Sniffs (P.kronecker Q)

def HardwareRule : Prop :=
  ∀ ⦃n : Type⦄ [DecidableEq n] [Fintype n] (P : Pack n), Sniffs P → Detects P

namespace Sniffs

variable {P : Pack n} {Q : Pack m}

lemma quotient (h : Sniffs P)
    (hv : A.Valid) (F : Matrix m n A.B) (hf : Onto P Q F) : Sniffs Q := by
  intro σ
  obtain ⟨B,hb,H⟩ := h σ
  let bv := hv.meet hb
  let d : A.D ∣ (A.meet B).D := dvd_mul_right _ _
  let e : B.D ∣ (A.meet B).D := dvd_mul_left _ _
  have h : Benched P (bv.pt σ) := by
    apply (Switch.shrink e).bench (Switch.shrink_rel e _)
    rw [Switch.shrink_valid e hb]; exact H
  refine ⟨_,bv,h.onto (F := F.map (Switch.shrink d).φ) (fun b => ?_)⟩
  have g := hf ((Switch.shrink d).pt b)
  rw [Switch.shrink_emb,Switch.shrink_coord] at g
  exact g

lemma twist (h : Sniffs P) (τ : qbar →+* qbar) : Sniffs (P.twist τ) := by
  intro σ
  obtain ⟨A,hv,H⟩ := h (σ.comp τ)
  let B : Base := ⟨A.D.map τ,Polynomial.map_ne_zero A.ne⟩
  have hb : B.Valid := by
    change (A.D.map τ).eval 1 ≠ 0
    rw [← map_one τ,eval_map,eval₂_at_apply]
    exact (_root_.map_ne_zero τ).mpr hv
  let s : Switch A B := Switch.along τ X (by rw [comp_X])
  refine ⟨_,hb,s.bench (P:=P) ?_ ?_⟩
  · intro b
    unfold s; rw [Switch.along_emb,Switch.along_coord,eval₂_X]; rfl
  · have eq : s.pt (hb.pt σ) = hv.pt (σ.comp τ) := by
      unfold s Base.Valid.pt
      apply Base.Pt.ext
      · rw [Switch.along_emb,Base.pt_emb,Base.pt_emb]
      · rw [Switch.along_coord,eval₂_X,Base.pt_coord,Base.pt_coord]
    rwa [eq]

end Sniffs

lemma Wide.focus {P : Pack n} (h : Wide P) :
    ∀ᶠ t in (cofinite : Filter qbar), ∀ a, Sniffs (P.focus t a) := by
  obtain ⟨A,h⟩ := h
  have hev : ∀ᶠ t in (cofinite : Filter qbar), A.D.eval t ≠ 0 := by
    apply mem_cofinite.mpr
    classical
    exact A.D.roots.toFinset.finite_toSet.subset (fun z hz => by
      simpa [mem_roots A.ne, IsRoot.def] using hz)
  filter_upwards [hev] with t ht a σ
  let f : qbar[X] := C t + C a * (X - 1)
  have ne : (A.D.comp f).eval 1 ≠ 0 := by
    rw [eval_comp]
    simpa [f] using ht
  let B : Base := ⟨A.D.comp f, by intro e; rw [e, eval_zero] at ne; contradiction⟩
  have hb : B.Valid := ne
  let s : Switch A B := Switch.along (.id _) f (by rw [Polynomial.map_id])
  refine ⟨_,hb,s.bench ?_ (h _)⟩
  intro b
  unfold s; rw [Switch.along_emb,Switch.along_coord]
  unfold f; rw [eval₂_add,eval₂_mul,eval₂_C,eval₂_C,eval₂_sub,eval₂_X,eval₂_one]
  rfl

private lemma common_anchor (L : Line A) (b b' : A.Pt) :
    ∃ o o' : L.Anchor, o.b = b ∧ o'.b = b' ∧ o'.a = o.a ∧ L.Clear o.b (5*o.a) := by
  obtain ⟨r,hr,h⟩ := L.exists_clear b
  obtain ⟨r',hr',h'⟩ := L.exists_clear b'
  obtain ⟨a,ha,s⟩ := exists_rat_btwn (show 0 < min (r/5) (r'/5) by positivity)
  rw [lt_min_iff] at s
  have p : 0 < a := by exact_mod_cast ha
  exact ⟨⟨b,a,p,h.mono (by linarith)⟩,⟨b',a,p,h'.mono (by linarith)⟩,rfl,rfl,rfl,
    h.mono (show 5 * (a:ℝ) ≤ r by linarith)⟩

lemma Sniffs.finite {P : Pack n} (h : Sniffs P) : EndpointFinite P := by
  obtain ⟨A,hv,L,T,y,_,_,_,_,d,t,J,H⟩ := h (algebraMap qbar ℂ)
  obtain ⟨E,e⟩ := H.low
  refine ⟨IntermediateField.adjoin ℚ (E:Set qbar),?_,fun σ τ h => ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨o,o',b,b',a,c⟩ := common_anchor L (hv.pt σ) (hv.pt τ)
  have emb : o.b.emb = σ := by rw [b]; exact Base.pt_emb ..
  have emb' : o'.b.emb = τ := by rw [b']; exact Base.pt_emb ..
  have coord : o.b.coord = 1 := by rw [b]; exact Base.pt_coord ..
  have coord' : o'.b.coord = 1 := by rw [b']; exact Base.pt_coord ..
  obtain ⟨_,M,_,_,hm,_,low⟩ := e o c
  have eq : Set.EqOn o'.b.emb o.b.emb ↑E := by
    rw [emb,emb']
    exact h.symm.mono (IntermediateField.subset_adjoin ..)
  obtain ⟨v,⟨_,R,S,r,s⟩,vo,m,_⟩ := low o rfl (fun _ _ => rfl) hm
  obtain ⟨w,⟨_,Q,_,r',_⟩,wo,m',_⟩ := low o' a eq (by rwa [coord',←coord])
  rw [m,vo,emb,coord] at r
  rw [m',wo,emb',coord'] at r'
  refine ⟨(S*Q)ᵀ,?_⟩
  apply transpose_injective
  rw [transpose_mul,transpose_map,transpose_transpose]
  apply smul_right_injective _ t.ne_zero
  dsimp only
  rw [← Matrix.mul_smul,Matrix.map_mul,Matrix.mul_assoc,← r',r,
    ← Matrix.mul_assoc, ← Matrix.map_mul,s,Matrix.map_one,Matrix.one_mul] <;> simp

lemma rational {P : Pack n} {Q : Pack m}
    (R : Matrix m n ℚ) (s : Function.Surjective R.mulVec)
    (e : ∀ σ z, R.map (algebraMap ℚ ℂ) * (P σ z).val =
      (Q σ z).val * R.map (algebraMap ℚ ℂ)) :
    ∃ (A : Base) (_ : A.Valid) (F : Matrix m n A.B), Onto P Q F := by
  obtain ⟨S,i⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp s
  let A : Base := ⟨1, one_ne_zero⟩
  refine ⟨A, by simp [Base.Valid,A], R.map (algebraMap ℚ A.B), fun b => ⟨R,S,i,?_⟩⟩
  have h : (R.map (algebraMap ℚ A.B)).map b = R.map (algebraMap ℚ ℂ) := by
    ext i j
    exact b.map_rat_algebraMap _
  rw [h,e]

lemma Sniffs.rational {P : Pack n} {Q : Pack m} (hp : Sniffs P)
    (R : Matrix m n ℚ) (s : Function.Surjective R.mulVec)
    (e : ∀ σ z, R.map (algebraMap ℚ ℂ) * (P σ z).val =
      (Q σ z).val * R.map (algebraMap ℚ ℂ)) : Sniffs Q := by
  obtain ⟨A,h,F,o⟩ := Detector.rational R s e
  exact hp.quotient h F o

lemma Sniffs.select {P : Pack n} {Q : Pack m} (hp : Sniffs P)
    (f : m → n) (hf : Function.Injective f)
    (e : ∀ σ z i j, (P σ z).val (f i) (f j) = (Q σ z).val i j)
    (h : ∀ σ z i j, j ∉ Set.range f → (P σ z).val (f i) j = 0) :
    Sniffs Q := by
  let R : Matrix m n ℚ := of fun i j => if f i = j then 1 else 0
  apply hp.rational R
  · refine Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨Rᵀ,?_⟩
    ext i j
    simp [mul_apply,R,hf.eq_iff, one_apply,eq_comm]
  · intro σ z
    ext i j
    by_cases hj : j ∈ Set.range f
    · obtain ⟨j,rfl⟩ := hj
      simp [mul_apply,R,hf.eq_iff,e]
    · have hz (k) : f k ≠ j := fun hk => hj ⟨_,hk⟩
      simp [mul_apply,R,hz,h σ z i j hj]

def finalClass : PackPred := fun _ _ _ P => Sniffs (plus P)

lemma plain {P : Pack n} (hp : finalClass P) : Sniffs P := by
  refine Sniffs.select hp Sum.inl Sum.inl_injective (fun _ _ _ _ => rfl) ?_
  rintro _ _ _ (j|j) h
  · exact absurd ⟨j,rfl⟩ h
  · rfl

lemma tensor (tk : TensorKits) {P : Pack n} {Q : Pack m}
    (hp : finalClass P) (hq : finalClass Q) : finalClass (P.kronecker Q) := by
  let f : (n × m) ⊕ Unit → (n ⊕ Unit) × (m ⊕ Unit) :=
    Sum.elim (fun x => (.inl x.1,.inl x.2)) (fun _ => (.inr (),.inr ()))
  apply (tk hp hq).select f
  · rintro (⟨_,_⟩|_) (⟨_,_⟩|_) <;> simp [f]
  · rintro σ z (_|_) (_|_) <;>
      simp [f,plus,triv,Pack.kronecker,Pack.sum]
  · rintro σ z i ⟨a|_,b|_⟩ h
    · exact absurd ⟨.inl (a,b),rfl⟩ h
    · cases i <;> simp [f,plus,Pack.kronecker,Pack.sum]
    · cases i <;> simp [f,plus,Pack.kronecker,Pack.sum]
    · exact absurd ⟨.inr (),rfl⟩ h

lemma pair (tk : TensorKits) {P : Pack n} {Q : Pack m}
    (hp : finalClass P) (hq : finalClass Q) : finalClass (P.sum Q) := by
  let f : (n ⊕ m) ⊕ Unit → (n ⊕ Unit) × (m ⊕ Unit) :=
    Sum.elim (Sum.elim (fun i => (.inl i,.inr ())) (fun j => (.inr (),.inl j)))
      (fun _ => (.inr (),.inr ()))
  apply (tk hp hq).select f
  · rintro ((_|_)|_) ((_|_)|_) <;> simp [f]
  · rintro σ z ((_|_)|_) ((_|_)|_) <;>
      simp [f,plus,triv,Pack.kronecker,Pack.sum]
  · rintro σ z i ⟨a|_,b|_⟩ h
    · rcases i with ((_|_)|_) <;> simp [f,plus,Pack.kronecker,Pack.sum]
    · exact absurd ⟨.inl (.inl a),rfl⟩ h
    · exact absurd ⟨.inl (.inr b),rfl⟩ h
    · exact absurd ⟨.inr (),rfl⟩ h

lemma Onto.plus_pair {P : Pack n} {Q : Pack m} {F : Matrix m n A.B}
    (h : Onto P Q F) :
    Onto (plus P) (plus Q) (fromBlocks F 0 0 1) := by
  intro b
  obtain ⟨R,S,i,e⟩ := h b
  refine ⟨fromBlocks R 0 0 1,fromBlocks S 0 0 1,?_,?_⟩
  · simp [fromBlocks_multiply,i]
  · simp [plus,triv,Pack.sum,fromBlocks_multiply,fromBlocks_map,e]

lemma quotient {P : Pack n} {Q : Pack m} (hp : finalClass P)
    (hv : A.Valid) (F : Matrix m n A.B) (hf : Onto P Q F) : finalClass Q :=
  Sniffs.quotient hp hv _ hf.plus_pair

lemma closed : QuotientClosed finalClass := by
  intro n m _ _ _ _ Q P h hp
  obtain ⟨D,hv,F,hF⟩ := h
  let A : Base := ⟨D,fun h => hv (by rw [h,eval_zero])⟩
  refine quotient (A:=A) hp hv F (fun b => ?_)
  obtain ⟨R,s,e⟩ := hF b
  obtain ⟨S,i⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp s
  exact ⟨R,S,i,e⟩

theorem Provision.of_hypotheses (primitive : Primitives)
    (tk : TensorKits) (hw : HardwareRule) : Provision := by
  refine ⟨finalClass,?_,?_,closed,fun _ _ _ P hp => hw P (plain hp)⟩
  · intro n _ _ D P h
    obtain ⟨h₁,h₂⟩ := primitive.2 D P h
    filter_upwards [h₁.focus,h₂.focus] with t h₁ h₂ a _
    exact ⟨h₁ a,h₂ a⟩
  · exact {
      unit := by
        obtain ⟨t,h⟩ := primitive.1.focus.exists
        exact h 1
      kronecker := fun _ _ _ _ _ _ {_} {_} hp hq => tensor tk hp hq
      sum := fun _ _ _ _ _ _ {_} {_} hp hq => pair tk hp hq
      quotient := fun _ _ _ _ _ _ {_} {_} R hp s e => by
        obtain ⟨A,h,F,o⟩ := rational R s e
        exact quotient hp h F o
      twist := fun _ _ _ {_} τ hp => Sniffs.twist hp τ
      finite := fun _ _ _ {_} hp => (plain hp).finite
    }

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
