module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail.RowTicket
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
import OAI.NumberTheory.Langlands.LatticeModifications.PolyCoeff
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs.Depth
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetPerfect

/-! # Whiskering fixed-point matrices

For adding identity strands on the left, shift the line lattices by the
previous fixed chain's weight. This does not change coefficients: there's
a jet arrow via the shifting isomorphism itself.
-/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fix
open AG Space Step

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {u v w : List (Step n E)}

namespace Rail
section
open _root_.OAI.NumberTheory.Langlands.Witt isoJet
variable (D : E → Fin n → ℤ)

variable (p) in
def liftGauge (R : Type) [CommRing R] : Gauge 1 (E × Fin n) (Ghost p R) :=
  fun i => Units.map (Matrix.scalar _).toMonoidHom (Lat.power p R (D i.1 i.2))

lemma liftGauge_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) :
    Gauge.map (Ghost.map f) (liftGauge p D R) = liftGauge p D S := by
  funext i
  apply Units.ext
  ext j k : 1
  cases Subsingleton.elim j k
  change Ghost.map (p := p) f (Matrix.scalar _ _ j j) = Matrix.scalar _ _ j j
  simp [Lat.map_power]

lemma liftGauge_act {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p] (L : Lines p n E R) :
    Lats.gauge (liftGauge p D R) L = twistLines D L := by
  funext i
  rw [Lats.gauge,Lat.gauge,twistLines,Lat.shrink_def]
  congr 1
  apply LinearEquiv.ext
  intro x
  rw [MatUnit.aut_apply,Lat.scale_apply]
  change (Matrix.scalar _ _).mulVec x = _
  simp [Matrix.scalar_apply]



variable [Finite E]

variable (p k) in
lemma arrow_exists (l : ℕ∞) :
    ∃ g : torus p k n E ⟶ isoJet p k 1 (E × Fin n) l,
      ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (L : Lines p n E A),
        g.app (Lats.pt L) = pt l L (liftGauge p D A) := by
  let e (A : CommAlgCat.{0} k) [PerfectRing A p] :
      Lines p n E A ≃ torus p k n E A := .ofBijective Lats.pt Lats.pt_bijective
  refine ⟨PerfectLocal.lift p (fun x => pt l ((e _).symm x) (liftGauge p D _)) ?_, ?_⟩
  · intro S T _ _ φ x
    obtain ⟨L,rfl⟩ := (e S).surjective x
    have eq : (torus p k n E).map φ (e S L) = e T (Lats.map φ.hom.toRingHom L) :=
      (Lats.pt_map ..).symm
    rw [eq, Equiv.symm_apply_apply, Equiv.symm_apply_apply, map_pt, liftGauge_map]
  · intro S _ L
    change (PerfectLocal.lift ..).app (e S L) = _
    rw [PerfectLocal.lift_app, Equiv.symm_apply_apply]

variable (p k) in
def liftLines : torus p k n E ⟶ torus p k n E :=
  (arrow_exists p k D (1 : ℕ)).choose ≫ tgt ..

lemma pull_liftLines [BM (Space k)] [Biv (Space k)] [JetAcyclic p k 1 (E × Fin n)]
    (x : A (torus p k n E)) : A.pull (liftLines p k D) x = x := by
  have e : (arrow_exists p k D (1 : ℕ)).choose ≫ src .. = 𝟙 _ := by
    apply PerfectLocal.hom_ext p
    intro S _ y
    obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective y
    rw [Space.comp_app,(arrow_exists ..).choose_spec,src_pt,id_app]
  rw [liftLines, A.pull_comp,← src_tgt_pull p k _ _ _ zero_lt_one,
    ← A.pull_comp,e,A.pull_id]

lemma liftLines_split (D') :
    liftLines p k D ≫ splitMap p k D' = splitMap p k (D + D') := by
  apply PerfectLocal.hom_ext p
  intro S _ y
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective y
  rw [Space.comp_app,liftLines,Space.comp_app,(arrow_exists ..).choose_spec,tgt_pt,
    liftGauge_act,splitMap_pt,splitMap_pt]
  refine congrArg _ (funext fun e => ?_)
  simp [split,twistLines,← shrinkBy_add,add_comm]

end
variable [Finite E]

lemma westJoin (a : Idxs u) (b : Idxs v) :
    fixedChain p k (Idxs.join _ _ (a,b)) ≫ chain.left .. = fixedChain p k a := by
  apply chain.hom_ext_of_le
  intro i hi
  rw [Category.assoc,chain.left_vertex hi,fixedChain_vertex,Idxs.depth_join_left _ _ hi,
    fixedChain_vertex]

lemma eastJoin (a : Idxs u) (b : Idxs v) :
    fixedChain p k (Idxs.join _ _ (a,b)) ≫ chain.right .. =
      liftLines p k a.wt ≫ fixedChain p k b := by
  apply chain.hom_ext_of_le
  intro i _
  rw [Category.assoc,chain.right_vertex,fixedChain_vertex,Idxs.depth_join_right,
    Category.assoc,fixedChain_vertex,liftLines_split]


open Corr
section
omit [Finite E]
variable [BM (Space k)] [Biv (Space k)]
  {α : Corr p k u v}

lemma right_fin (ha : α ∈ Op.finiteSpan _) : right w α ∈ Op.finiteSpan _ :=
  Op.span_map (fun _ _ h => (right_degree h).fin) ha

lemma left_fin (ha : α ∈ Op.finiteSpan _) : left w α ∈ Op.finiteSpan _ :=
  Op.span_map (fun _ _ h => (left_degree h).fin) ha

variable [ProperCancel (Space k)] [PairProper p k n E]

public lemma outRight_proper : BProper (outRight p k u v w) := by
  exact .of_comp ((pair.fst_proper ..).base (pb.isPullback ..))
    (pair.fst_proper _ _ (u++w) (v++w)).rep

public lemma outLeft_proper : BProper (outLeft p k u v w) := by
  exact .of_comp ((pair.fst_proper ..).base (pb.isPullback ..))
    (pair.fst_proper _ _ (w++u) (w++v)).rep

end

variable {K : Type 1} [Field K]
  [ChowBM k] [Biv (Space k)] [Orientation k] [ChainOrientation p k n E]
  [CorrMatrix p k n E] (H : Rail p k n E K)
  [ProperCancel (Space k)] [ChainOrientationLaws p k n E] [PairProper p k n E] [H.Pulse]
  {α : Corr p k u v}


lemma code_right (ha : α ∈ Op.finiteSpan _) (a) (b) (c d : Idxs w) :
    H.code (right w α) (Idxs.join _ _ (a,c)) (Idxs.join _ _ (b,d)) =
      if d = c then H.code α a b else 0 := by
  have r := H.row ha a
  rw [← westJoin a c] at r
  have t := r.route outRight_proper (pair.fst_proper ..).rep rfl
  rw [H.read_code (right_fin ha) t (fun i => Idxs.join _ _ (i.val,c))]
  · rw [H.read_code ha (H.row ha a) (fun i => i.val) (fun _ => rfl) b]
    by_cases h : d = c <;> simp [h]
  · intro i
    erw [outRight,Category.assoc,pair.lift_snd]
    apply chain.append_ext
    · rw [Category.assoc,chain.append_left,westJoin i.val]
      rfl
    · rw [Category.assoc,chain.append_right,eastJoin,← i.property,← eastJoin]
      rfl


variable [JetAcyclic p k 1 (E × Fin n)]

set_option backward.isDefEq.respectTransparency.types false in
lemma code_left (ha : α ∈ Op.finiteSpan _) (a) (b) (c d : Idxs w) :
    H.code (left w α) (Idxs.join _ _ (c,a)) (Idxs.join _ _ (d,b)) =
      if d = c then H.code α a b else 0 := by
  have r := (H.row ha a).move (liftLines p k c.wt) (RingEquiv.refl K)
    (by intro x; rw [pull_liftLines]; rfl)
  rw [← eastJoin] at r
  have t := r.route outLeft_proper (pair.fst_proper ..).rep rfl
  rw [H.read_code (left_fin ha) t (fun i => Idxs.join _ _ (c,i.val))]
  · rw [H.read_code ha (H.row ha a) (fun i => i.val) (fun _ => rfl) b]
    by_cases h : d = c <;> simp [h]
  · intro i
    rw [outLeft,Category.assoc,pair.lift_snd]
    apply chain.append_ext
    · rw [Category.assoc,chain.append_left,westJoin,← westJoin c a]
      rfl
    · rw [Category.assoc,chain.append_right,eastJoin _ i.val]
      rfl


omit [ProperCancel (Space k)] [ChainOrientationLaws p k n E] [PairProper p k n E]
  [CorrMatrix p k n E] [H.Pulse] [JetAcyclic p k 1 (E × Fin n)] in
lemma price_join (a : Idxs u) (b : Idxs v) :
    H.price (Idxs.join _ _ (a,b)) = H.price a * H.price b := by
  simp [price,eu]

include H

omit [JetAcyclic p k 1 (E × Fin n)] in
lemma right_loc (ha : α ∈ Op.finiteSpan _) (a) (b) (c d : Idxs w) :
    loc (right w α) (Idxs.join _ _ (b,d)) (Idxs.join _ _ (a,c)) =
      if d = c then loc α b a else 0 := by
  apply H.loc_of_code
  rw [H.code_right ha]
  by_cases h : d = c
  · subst d
    rw [ite_eq_left rfl,ite_eq_left rfl,code,rates,H.price_join,H.price_join,
      div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_assoc,mul_div_mul_right _ _ (H.price_ne c)]
  · simp [h]

lemma left_loc (ha : α ∈ Op.finiteSpan _) (a) (b) (c d : Idxs w) :
    loc (left w α) (Idxs.join _ _ (d,b)) (Idxs.join _ _ (c,a)) =
      if d = c then loc α b a else 0 := by
  apply H.loc_of_code
  rw [H.code_left ha]
  by_cases h : d = c
  · subst d
    rw [ite_eq_left rfl,ite_eq_left rfl,code,rates,H.price_join,H.price_join,
      mul_comm (H.price c),mul_comm (H.price c),div_mul_eq_mul_div,div_mul_eq_mul_div,
      ← mul_assoc,mul_div_mul_right _ _ (H.price_ne c)]
  · simp [h]

public lemma matrixLaws : CorrMatrixLaws p k n E where
  inj ha hb := H.loc_inj ha.fin hb.fin
  loc_id := H.identity
  loc_thenCorr ha hb := H.composition ha.fin hb.fin
  loc_right ha := H.right_loc ha.fin
  loc_left ha := H.left_loc ha.fin
  loc_transpose := H.transpose_price

public lemma localization : LocalizationTheorem p k n E where
  ring := H.ring
  euler := H.euler
  basis := H.basis
  expansion _ := H.expansion
  restrict_finite _ := restrict_fin
  zeros _ := H.zeros
  injective ha _ hb := H.loc_inj ha hb
  composition := H.composition
  concatenation ha hb a b c d := by
    rw [tensor_apply,H.composition (right_fin ha) (left_fin hb),Matrix.mul_apply,
      ← Equiv.sum_comp (Idxs.join ..),Fintype.sum_prod_type]
    simp [H.right_loc ha,H.left_loc hb,mul_comm]

end OAI.NumberTheory.Langlands.LatticeModifications.Fix.Rail
