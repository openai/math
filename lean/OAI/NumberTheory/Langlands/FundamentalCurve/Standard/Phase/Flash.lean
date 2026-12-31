module

import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorBiadditivity
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Palm
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Stock
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.FrameOutlook
public import OAI.NumberTheory.Langlands.LScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.StrictPivot
import OAI.NumberTheory.Langlands.ED.Scalar.GenericTarget
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Mount
import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Fitting a strict palm on a wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open CategoryTheory.Langlands

open ED ArithmeticIntersections Arith
open scoped Ac

section
variable {C : Ac} [SemTensor C]

private def rearrange (X Y Z W : C) :
    IsoA ((X ⊗ₒ Y) ⊗ₒ (Z ⊗ₒ W)) ((X ⊗ₒ Z) ⊗ₒ (Y ⊗ₒ W)) :=
  (tAssoc ..).symm.trans <|
    ((tSwapRight ..).tensor (.refl W)).trans (tAssoc ..)

private lemma rear_nat {X Y Z W : C} (a : Mor X X) (b : Mor Y Y)
    (c : Mor Z Z) (d : Mor W W) :
    (a ⊗ₐ b) ⊗ₐ (c ⊗ₐ d) ≫ₐ (rearrange ..).hom =
      (rearrange ..).hom ≫ₐ (a ⊗ₐ c) ⊗ₐ (b ⊗ₐ d) := by
  simp only [rearrange,IsoA.trans_hom,IsoA.symm_hom,IsoA.tensor_hom,IsoA.refl_hom]
  rw [← Mor.seq_assoc, tAssoc_inv_nat, Mor.seq_assoc,
    ← Mor.seq_assoc (((a ⊗ₐ b) ⊗ₐ c) ⊗ₐ d), ← tMap_seq,tSwapRight_nat,
    Mor.seq_aid, ← Mor.aid_seq d, tMap_seq, Mor.seq_assoc, tAssoc_nat]
  simp only [Mor.seq_assoc,Mor.aid_seq]

lemma diffuse_pad (S : C) {X : C} {t : Mor X X} (h : t.Diffuse) :
    (S ◁ₐ t).Diffuse := by
  let i := rearrange S X S X
  have e :
      ((S ◁ₐ t) ▷ₐ _ - _ ◁ₐ (S ◁ₐ t)) ≫ₐ i.hom =
      i.hom ≫ₐ (S ⊗ₒ S) ◁ₐ (t ▷ₐ X - X ◁ₐ t) := by
    rw [Mor.sub_seq, ← tMap_aid S X,rear_nat,rear_nat,tMap_aid,tMap_sub,Mor.seq_sub]
  have v := i.hom_isIso.seq ((tLeft (S ⊗ₒ S)).map_isIso h)
  change Mor.IsIso (_ ≫ₐ _ ◁ₐ _) at v
  rw [← e] at v
  unfold Mor.Diffuse
  simpa using v.seq i.inv_isIso

end

open Tower Cardinal

lemma wire_exists {V : Type} (P : Shadow.Pool V) (x : V) : ∃ i, P.wire i = x := by
  have : 0 < #{i | P.wire i = x} := by
    rw [P.fiber]
    exact (zero_lt_one.trans one_lt_aleph0).trans (aleph0_lt_continuum.trans P.large)
  obtain ⟨⟨i,h⟩⟩ : Nonempty {i // P.wire i = x} := mk_ne_zero_iff.mp this.ne'
  exact ⟨i,h⟩

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    [SecondCountableTopology T.K]
    (L : T.Level) [L.Stock]

lemma flash (A : L.H.Bundle) (p : 0 < A.rank) :
    ∃ (Z : L.H.B) (t : Mor Z Z) (w : B.pool.Word) (i : B.pool.I),
      0 < brank Z ∧ t.Diffuse ∧ w.rows = {i} ∧
      ∃ e, (A.tensor Z).StrictIso (L.wire w.baseObj) e := by
  obtain ⟨U,hU⟩ := Level.Stock.any_rank (L := L) _ p.le
  obtain ⟨S,hS,i,hi⟩ := Level.Stock.fit_wire (L := L) A U hU.symm
  obtain ⟨Y,hY,t,ht⟩ := Level.Stock.diffuse_spect (L := L)
  let V := U ⊗ₒ S
  let X := V ⊗ₒ Y
  let Z : L.H.B := (L.wire S).inB ⊗ₒ (L.wire Y).inB
  have z : 0 < brank Z := by
    rw [brank_tensor]
    exact mul_pos (zero_lt_one.trans_eq hS.symm) (zero_lt_one.trans_eq hY.symm)
  let m := L.wireMul V Y
  have hm : ((L.wire V).tensor (L.wire Y)).StrictIso (L.wire X) (L.H.gen.iso m) :=
    Bundle.strictIso_mapIso _ _ (L.H.obj.iso m)
  let a := (tAssoc A.inB (L.wire S).inB (L.wire Y).inB).symm
  have ha : (A.tensor Z).StrictIso ((A.tensor (L.wire S)).tensor (L.wire Y)) (L.H.gen.iso a) :=
    Bundle.strictIso_mapIso _ _ (L.H.obj.iso a)
  have e := ha.trans ((hi.tensor (L.wire Y).strictIso_refl).trans hm)
  have x : 0 < L.wires.size X := by
    rw [L.size_wire]
    have r : ∃ i, (A.tensor Z).StrictIso (L.wire X) i := ⟨_,e⟩
    refine lt_of_lt_of_eq ?_ (L.H.rank_iso r.choose)
    exact (mul_pos p z).trans_eq (L.H.rank_tensor ..).symm
  obtain ⟨j,h⟩ := wire_exists B.pool ⟨X,x⟩
  exact ⟨Z,_,B.pool.single _ j h,j,z,diffuse_pad _ ht,by simp,_,e⟩

variable [Division] {d : Type} [Fintype d]

/-- Distinguished operator for moving frame. -/
abbrev token {R : Arith} (A : Diagram d R.B) {Z : R.B} (t : Mor Z Z) (W) :
    ArrowOf (A.post (tRight Z)) W W :=
  R.gen.map (A W ◁ₐ t)

open Division
variable [Laws] [HaveDiffuse] [PencilExtension.{0}]

lemma adjusting {R : Arith} {s : Scalar R} (hs : s.Valid)
    {k : Type} [Field k] [Algebra K0 k]
    {u : k →+* R.k} (he : ∀ a, R.kEnd (u (algebraMap K0 k a)) = s a)
    {A : Diagram d R.B} (ha : s.Horizontal A) {Z : R.B} {t : Mor Z Z} (ht : t.Diffuse) :
    Nonempty (Palm u (token A t) (A 0 ⊗ₒ Z)) := by
  -- Strict pivot as in StrictPivot; use the strengthened output of palm.
  choose step good hp using ha.strict_pivot hs ht
  let D := A.post (tRight Z)
  have p : IsPencil s.target Set.univ D := ((ha.family hs).spect Z).pencil
  let v : Pivoting (D.post R.gen) := {
    z := token A t
    step := step
    natural := by
      intro W V a
      change _ ≫ₐ R.gen.map (A.map a ▷ₐ Z) = R.gen.map (A.map a ▷ₐ Z) ≫ₐ _
      unfold token
      erw [← AF.map_seq, ← AF.map_seq,wl_seq_wr,wr_seq_wl]
    pivot := fun W x => by
      rw [hp,AF.map_add, ← wl_seq_wr _ t,AF.map_seq]; rfl
    map_comp := by
      intro W V U a b
      change R.gen.map (D.map _) = _
      rw [p.comp trivial trivial trivial,AF.map_seq]; rfl }
  refine palm v (fun W => p.id W trivial) (fun a b => p.add trivial trivial a b)
    (fun a => ?_) (fun _ => Bundle.strict_map ..) (fun W x => (good W x).inv)
  rw [genericScalar, he,p.scalar 0 trivial,s.preserves_gen.linear]; rfl

variable [Algebra K0 B.k] [L.Outlook]

lemma mounts (he : ∀ a, B.R.kEnd (algebraMap K0 B.k a) = B.scalar a)
    {A : Diagram d L.H.B} (ha : L.hScalar.Horizontal A) :
    ∃ (Z : L.H.B) (t : Mor Z Z) (w : B.pool.Word) (i : B.pool.I),
      0 < brank Z ∧ w.rows = {i} ∧
      Nonempty (Palm L.scalarHom (token A t) (L.wire w.baseObj)) := by
  obtain ⟨Z,t,w,i,z,h,r,_,e⟩ := flash L (A 0) ha.pos
  obtain ⟨p⟩ := adjusting Level.Outlook.valid (L.hScalar_eq he) ha h
  exact ⟨Z,t,w,i,z,r,p.shift e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
