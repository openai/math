module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws

/-! # Restrict play to any collection of compact orbits -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Set

structure Ground.Region (G : Ground) where
  set : Set G.Pt
  stable {p} (z : G.Z) : p ∈ set → z • p ∈ set
  nonempty : set.Nonempty

variable {G : Ground} {A : Arena G}

namespace Ground.Region

variable (D : G.Region)

@[expose] section

attribute [local instance] Ground.act

instance : MulAction G.Z D.set where
  smul z p := ⟨z • p.val, D.stable z p.prop⟩
  one_smul p := Subtype.ext (one_smul G.Z p.val)
  mul_smul z w p := Subtype.ext (mul_smul z w p.val)

@[implicit_reducible] def ground : Ground where
  K := G.K
  Pt := D.set
  contact p := G.contact p.val

@[implicit_reducible] def arena : Arena D.ground where
  Pt := D.ground.Pt
  inc := id

end

lemma smul_val (z : G.Z) (p : D.set) : (z • p).val = z • p.val := rfl

lemma orbit (p : D.set) : MulAction.orbit G.Z p =
    Subtype.val ⁻¹' MulAction.orbit G.Z p.val := by
  ext q
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, Subtype.ext hz⟩


lemma closed [G.Top] : IsClosed D.set := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro p hp
  refine ⟨_, ?_, G.open_orbit p, MulAction.mem_orbit_self p⟩
  rintro _ ⟨z,rfl⟩ h
  exact hp (by simpa using D.stable z⁻¹ h)

instance [G.Top] : D.ground.Top where
  haus := inferInstanceAs (T2Space D.set)
  secondPt := inferInstanceAs (SecondCountableTopology D.set)
  nonempty := D.nonempty.to_subtype
  cont := by
    change ContinuousSMul G.Z D.set
    constructor
    apply Continuous.subtype_mk
    exact continuous_fst.smul (continuous_subtype_val.comp continuous_snd)
  open_orbit p := by
    change IsOpen (MulAction.orbit G.Z (α := D.set) p)
    rw [orbit]
    exact (G.open_orbit p.val).preimage continuous_subtype_val
  compact_orbit p := by
    change IsCompact (MulAction.orbit G.Z (α := D.set) p)
    rw [orbit]
    exact D.closed.isClosedEmbedding_subtypeVal.isCompact_preimage (G.compact_orbit p.val)

instance [G.Top] : D.arena.Top where
  haus := inferInstanceAs (T2Space D.ground.Pt)
  continuous_inc := continuous_id
  inc_injective := Function.injective_id
  inc_smul _ _ := rfl
  escapes {p} h := (h ⟨p,rfl⟩).elim

end Ground.Region

namespace Scores

variable {M N L : Type} (s : Scores A M) (D : G.Region)

@[expose]
def restrict : Scores D.arena M where
  rat := s.rat
  rank := s.rank
  height := s.height
  tr := s.tr
  depth p := s.depth (A.inc p.val)
  q p := s.q (A.inc p.val)
  tan p := s.tan (A.inc p.val)

class Regular : Prop where
  cont {x} : s.rat x → ContinuousOn (fun p : G.Pt × ℝ => s.q (A.inc p.1) p.2 x)
    {p | s.StrictAt (A.inc p.1) x}

lemma restrict_clear {x} : (s.restrict D).Clear x ↔ s.Clear x :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩


lemma restrict_strictAt {p x} :
    (s.restrict D).StrictAt p x ↔ s.StrictAt (A.inc p.val) x :=
  ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.1,h.2⟩⟩

variable {D s}

lemma StrictAt.of_restrict {p x} (h : (s.restrict D).StrictAt p x) :
    s.StrictAt (A.inc p.val) x := (s.restrict_strictAt D).mp h

lemma Clear.restrict (D : G.Region) {x} (h : s.Clear x) : (s.restrict D).Clear x :=
  (s.restrict_clear D).mpr h

lemma Strict.restrict (D : G.Region) {x} (h : s.Strict x) : (s.restrict D).Strict x :=
  ⟨h.rat, fun _ => h.ok _⟩

private lemma cont_restrict [s.Regular] {x} (h : (s.restrict D).Strict x) :
    Continuous (fun p : D.set × ℝ => s.q (A.inc p.1.val) p.2 x) :=
  (Regular.cont (s := s) h.rat).comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    (fun p => (h.strictAt p.1).of_restrict)


lemma StrictAt.of_restrict_smul [A.Top] {p} {z : D.ground.Z} {x} (h : (s.restrict D).StrictAt (z • p) x) :
    s.StrictAt ((show G.Z from z) • A.inc p.val) x := A.inc_smul (show G.Z from z) p.val ▸ h.of_restrict

instance [AddCommGroup M] [s.Laws] [s.Regular] [A.Top] : (s.restrict D).Laws where
  rank_nonneg := s.rank_nonneg
  rank_eq_zero := s.rank_eq_zero
  rank_neg := s.rank_neg
  rank_add := s.rank_add
  rat_neg := s.rat_neg
  rat_add := s.rat_add
  height_nonneg := s.height_nonneg
  height_neg := s.height_neg
  height_add := s.height_add
  rat_tr := s.rat_tr
  rank_tr := s.rank_tr
  height_tr := s.height_tr
  tr_one := s.tr_one
  tr_mul := s.tr_mul
  tr_add := s.tr_add
  tendsto_tr := s.tendsto_tr
  clear_zero := s.clear_zero.restrict D
  depth_zero _ := s.depth_zero _
  depth_neg _ := s.depth_neg _
  depth_add _ := s.depth_add _
  clear_strict h := (s.clear_strict ((s.restrict_clear _).mp h)).restrict D
  tan_clear _ _ h := s.tan_clear _ ((s.restrict_clear _).mp h)
  clear_tan h := (s.clear_tan h.of_restrict).restrict D
  tan_add h g := s.tan_add h.of_restrict g.of_restrict
  rank_tan h := s.rank_tan h.of_restrict
  q_nonneg d _ h := s.q_nonneg d h.of_restrict
  q_mono h := s.q_mono h.of_restrict
  q_le d _ h := s.q_le d h.of_restrict
  q_neg d _ h := s.q_neg d h.of_restrict
  q_add d _ _ h g := s.q_add d h.of_restrict g.of_restrict
  q_zero_iff h := s.q_zero_iff h.of_restrict
  q_of_nonpos h := s.q_of_nonpos h.of_restrict
  tr_clear z _ h := s.tr_clear z ((s.restrict_clear _).mp h)
  depth_tr p z _ h := (s.depth_tr (A.inc p.val) z h).trans (by
    rw [← A.inc_smul]; rfl)
  tan_tr p z _ h := (s.tan_tr _ _ h.of_restrict_smul).trans (by rw [← A.inc_smul]; rfl)
  q_tr p z d _ h := (s.q_tr _ _ d h.of_restrict_smul).trans (by rw [← A.inc_smul]; rfl)
  continuous_q0 h := (cont_restrict h).comp (continuous_id.prodMk continuous_const)
  continuous_q h := cont_restrict h


variable (D) {t : Scores A N} {u : Scores A L}

lemma Combo.restrict {c} (h : s.Combo t u c) :
    (s.restrict D).Combo (t.restrict D) (u.restrict D) c where
  rat := h.rat
  rank_left := h.rank_left
  rank_right := h.rank_right
  height := h.height
  depth _ := h.depth _
  tr := h.tr
  tan f g := h.tan f.of_restrict g.of_restrict
  q_left d _ _ f g := h.q_left d f.of_restrict g.of_restrict
  q_right d _ _ f g := h.q_right d f.of_restrict g.of_restrict

lemma Pres.restrict {r i} (h : s.Pres t r i) :
    (s.restrict D).Pres (t.restrict D) r i where
  pos := h.pos
  rank := h.rank
  rat_iff := h.rat_iff
  height := h.height
  depth _ := h.depth _
  tr := h.tr
  tan f := h.tan f.of_restrict
  q d _ f := h.q d f.of_restrict

lemma TensorPair.restrict {x y z} (h : s.TensorPair t u x y z) :
    (s.restrict D).TensorPair (t.restrict D) (u.restrict D) x y z where
  rank := h.rank
  depth _ := h.depth _
  q f g := h.q f.of_restrict g.of_restrict

lemma Inverse.restrict {x y} (h : s.Inverse t x y) :
    (s.restrict D).Inverse (t.restrict D) x y where
  rat := h.rat
  height := h.height
  strictAt f := (t.restrict_strictAt _).trans (h.strictAt f.of_restrict)
  pole f := h.pole f.of_restrict


open Shadow

variable {k : Type} [Field k] {W : Type} {P : Pool W} {d : Model k P} {s : Scores A d.R}

instance [s.Play d] [s.Regular] [A.Top] : (s.restrict D).Play d where
  mul := s.mul.restrict D
  inverse h h' := (s.inverse h h').restrict D
  clear_algebraMap a := (s.clear_algebraMap a).restrict D
  rank_one := s.rank_one
  pres_move p := (s.pres_move p).restrict D
  inv_word := s.inv_word
  tan_word h := s.tan_word h.of_restrict
  tr_word := s.tr_word
  tensorPair h g e := (s.tensorPair h g e).restrict D

end Scores

namespace Wires

variable {k : Type} [Field k] (W : Wires A k) (D : G.Region)

@[expose, implicit_reducible] def restrict : Wires D.arena k where
  C := W.C
  scalar := W.scalar
  score := W.score.restrict D

class Regular : Prop where
  regular {X Y : W.C} : (W.score (X := X) (Y := Y)).Regular

attribute [instance] Regular.regular

instance [W.Laws] [W.Regular] [A.Top] : (W.restrict D).Laws where
  scores {X Y} := inferInstanceAs (W.score.restrict D (M := Mor X Y)).Laws
  seq := W.seq.restrict D
  whisker Z h := (W.whisker Z h).restrict D
  tensorPair f g := (W.tensorPair f g).restrict D
  inverse e := (W.inverse e).restrict D
  rank_full := W.rank_full
  size_bip := W.size_bip
  size_unit := W.size_unit
  rank_map := W.rank_map
  scalar_one := W.scalar_one
  scalar_mul := W.scalar_mul
  scalar_add := W.scalar_add
  scalar_nat := W.scalar_nat
  scalar_whisker := W.scalar_whisker
  complete_height := W.complete_height
  clear_aid X := (W.clear_aid X).restrict D
  clear_inl X Y := (W.clear_inl X Y).restrict D
  clear_inr X Y := (W.clear_inr X Y).restrict D
  clear_fst X Y := (W.clear_fst X Y).restrict D
  clear_snd X Y := (W.clear_snd X Y).restrict D
  clear_tAssoc X Y Z := (W.clear_tAssoc X Y Z).restrict D
  clear_tBraid X Y := (W.clear_tBraid X Y).restrict D
  clear_tLUnit X := (W.clear_tLUnit X).restrict D
  clear_tRUnit X := (W.clear_tRUnit X).restrict D
  clear_scalar a X := (W.clear_scalar a X).restrict D
  closed_strictAt _ _ _ h r l := (W.score.restrict_strictAt D).mpr
    (W.closed_strictAt _ _ _ (fun n => (W.score.restrict_strictAt D).mp (h n)) r l)

