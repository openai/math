module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cabinet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.FlatHub

/-!
# Strict comparison on wires
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

variable {C E : Ac} {X Y Z W : C} {e : IsoA X Y} {f : IsoA Z W}

lemma strict_symm (he : e.IsRefl) : e.symm.IsRefl := by
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨rfl,rfl⟩

lemma strict_bip (he : e.IsRefl) (hf : f.IsRefl) : (bip.iso e f).IsRefl := by
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨rfl,rfl⟩ := hf
  exact ⟨rfl,IsoA.ext (bip.map_aid X Z)⟩

lemma strict_tensor [Tensor C] (he : e.IsRefl) (hf : f.IsRefl) :
    (e.tensor f).IsRefl := by
  obtain ⟨rfl,rfl⟩ := he
  obtain ⟨rfl,rfl⟩ := hf
  exact ⟨rfl,IsoA.ext (tMap_aid X Z)⟩

lemma strict_col (he : e.IsRefl) (c : Col) : (c.iso e).IsRefl := by
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨rfl,IsoA.ext (c.pack X).map_id⟩

namespace Col
variable (F : AF C E) (X : C)

lemma af_leg (c : Col) (i : c.pos) :
    (c.pack (F X)).inc i ≫ₐ (c.af F X).hom = F.map ((c.pack X).inc i) := by
  simp only [af,Pack.iso,Pack.inc_map,IsoA.refl_hom,Mor.aid_seq]
  rfl

lemma af_one : one.af F X = .refl _ := by
  have h := af_leg F X one ()
  change aid _ ≫ₐ _ = F.map (aid X) at h
  rw [Mor.aid_seq,AF.map_aid] at h
  exact IsoA.ext h

lemma af_plus (c d : Col) : (c.plus d).af F X =
    (bip.iso (c.af F X) (d.af F X)).trans (F.bipIso _ _).symm := by
  refine IsoA.ext (((c.plus d).pack (F X)).ext_out fun i => ?_)
  rw [af_leg]
  cases i with
  | inl i =>
    change F.map ((c.pack X).inc i ≫ₐ bip.inl) =
      (_ ≫ₐ bip.inl) ≫ₐ bip.map (c.af F X).hom (d.af F X).hom ≫ₐ (F.bipIso _ _).inv
    rw [AF.map_seq,Mor.seq_assoc,← Mor.seq_assoc bip.inl,bip.inl_map,Mor.seq_assoc,
      ← Mor.seq_assoc ((c.pack _).inc i),af_leg]
    simp
  | inr i =>
    change F.map ((d.pack X).inc i ≫ₐ bip.inr) =
      (_ ≫ₐ bip.inr) ≫ₐ bip.map (c.af F X).hom (d.af F X).hom ≫ₐ (F.bipIso _ _).inv
    rw [AF.map_seq,Mor.seq_assoc,← Mor.seq_assoc bip.inr,bip.inr_map,Mor.seq_assoc,
      ← Mor.seq_assoc ((d.pack _).inc i),af_leg]
    simp

end Col

lemma strict_zero (e : IsoA (0:C) 0) : e.IsRefl :=
  ⟨rfl,IsoA.ext ((Col.zero.pack (0:C)).ext_out fun i => nomatch (i : Empty))⟩

variable [Serre.Available.{0}] (X : Clear U R)

lemma strict_amber_col (c : Col) : (c.af (amber U R).toAF X).IsRefl := by
  induction c with
  | zero => exact strict_zero _
  | one => rw [Col.af_one]; exact IsoA.isRefl_refl _
  | plus c d hc hd =>
    rw [Col.af_plus]
    exact (strict_bip hc hd).trans (strict_symm ⟨rfl,amber_bip ..⟩)

lemma strict_amber_word (w : Tree) : (w.tmap (amber U R) X).IsRefl := by
  induction w with
  | leaf => exact IsoA.isRefl_refl _
  | pair w v h k => exact (strict_tensor h k).trans ⟨rfl,amber_mul ..⟩

lemma strict_compare (w : Tree) (c : Col) : (compare X w c).IsRefl :=
  (strict_col (strict_amber_word X w) c).trans (strict_amber_col ..)

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

lemma flatHub_bip (X Y : (pathPlan U (pathCat V C)).Seq) :
    ((flatHub U V C).g.bipIso X Y).IsRefl := by
  let q := (pathPlan U (pathCat V C)).q
  refine ⟨rfl,IsoA.ext ?_⟩
  rw [IsoA.ofEq_rfl,IsoA.refl_hom]
  apply bip.ext_in
  · rw [AF.bipIso_hom_fst,Mor.aid_seq]
    exact U.rankedFlat_map (fun _ => V) (fun _ _ => C)
      (bip (q X) (q Y)) (q X) (fun _ _ => bip.fst)
  · rw [AF.bipIso_hom_snd,Mor.aid_seq]
    exact U.rankedFlat_map (fun _ => V) (fun _ _ => C)
      (bip (q X) (q Y)) (q Y) (fun _ _ => bip.snd)

variable {X : I → pathCat V C} {Y : pathCat (double U V) C}
  {p : Pivot (flatHub U V C) X Y}

lemma strict_flat_col (h : p.e.IsRefl) (c : Col) : (p.col c).e.IsRefl := by
  induction c with
  | zero => exact strict_zero _
  | one => exact h
  | plus _ _ h k => exact (flatHub_bip ..).trans (strict_bip h k)

lemma strict_flat_word (h : p.e.IsRefl) (w : Tree) : (p.word w).e.IsRefl := by
  induction w with
  | leaf => exact h
  | pair _ _ h k =>
    exact (strict_symm ((flatHub_strict ..).mul ..)).trans (strict_tensor h k)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
