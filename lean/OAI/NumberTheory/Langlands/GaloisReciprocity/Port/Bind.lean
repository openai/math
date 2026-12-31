module

public import OAI.NumberTheory.Langlands.SurfacePort
public import OAI.NumberTheory.Langlands.TensorPortBasic
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.SGBasic

/-!
# Bind an alphabet port as a tensor port

Implies functoriality of all port actions arising from tensor transport
(`TensorPP.port` etc.).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Port

open scoped Ac SG

variable {A B C D E : Alphabet}
variable {S : Ac} [Tensor S]

/-- Complements of a port differ by a permutation. -/
theorem exists_fresh {f : (A.prod C).Gate B} {g : (A.prod D).Gate B}
    (h : (left A C).trans f.port = (left A D).trans g.port) :
    ∃ e : C.Gate D, ((Lab.Gate.refl A).prod e).trans g = f := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let s (c : C) := (g.symm (f (a,c))).2
  let t (d : D) := (f.symm (g (a,d))).2
  have k (b : B) (a' : A) :
      f (a', (f.symm b).2) = g (a', (g.symm b).2) :=
    congrArg (fun p : Port A B => p.put b a') h
  have ks (a' c) : g (a', s c) = f (a', c) := by
    simp only [s, ← k, Lab.Gate.symm_apply_apply]
  have kt (a' d) : f (a', t d) = g (a', d) := by
    simp only [t, k, Lab.Gate.symm_apply_apply]
  have st (c : C) : t (s c) = c := by simp only [t, ks, Lab.Gate.symm_apply_apply]
  have ts (d : D) : s (t d) = d := by simp only [s, kt, Lab.Gate.symm_apply_apply]
  exact ⟨⟨⟨s,t,st,ts⟩, trivial⟩, Lab.Gate.ext (fun x => ks x.1 x.2)⟩

variable (F : SGFun finiteKit.groupoid S.core)

/-- Tensor realization of an alphabet port. -/
def bind (p : Port A B) : Langlands.Port (F A) (F B) :=
  let C := p.exists_gate.choose
  .mk (F C) (F.mul A C ≫₉ F.map p.exists_gate.choose_spec.choose)

private theorem bind_aux {f : (A.prod C).Gate B} {g : (A.prod D).Gate B}
    (h : (left A C).trans f.port = (left A D).trans g.port) :
    _root_.OAI.NumberTheory.Langlands.Port.mk (X := F A) (Y := F B) (F C) (F.mul A C ≫₉ F.map f) =
      .mk (F D) (F.mul A D ≫₉ F.map g) := by
  obtain ⟨e, rfl⟩ := exists_fresh h
  refine Port.mk_eq_mk.mpr ⟨F.map e, ?_⟩
  suffices GA.id (F A) ⊗₉ F.map e ≫₉ F.mul A D ≫₉ F.map g =
      F.mul A C ≫₉ F.map (GA.id _ ⊗₉ e ≫₉ g) from congrArg IsoA.hom this
  rw [F.map_seq, ← GA.seq_assoc, F.mul_nat_right, GA.seq_assoc]

theorem bind_extend (f : (A.prod C).Gate B) :
    ((left A C).trans f.port).bind F = .mk (F C) (F.mul A C ≫₉ F.map f) :=
  bind_aux F (exists_gate _).choose_spec.choose_spec

theorem bind_gate (f : A.Gate B) :
    f.port.bind F = .ofIso (F.map f) := by
  let u := finiteKit.unit
  have h : f.port = (left A u).trans ((Lab.Gate.prodUnit A).trans f).port := by
    ext; rfl
  rw [h, bind_extend]
  symm
  refine Port.mk_eq_mk.mpr ⟨F.unit, ?_⟩
  suffices GA.id (F A) ⊗₉ F.unit ≫₉ F.mul A _ ≫₉ F.map (.rUnit _ ≫₉ f) =
      GA.rUnit _ ≫₉ F.map f from congrArg IsoA.hom this
  rw [F.map_seq, ← F.runit]
  simp only [GA.seq_assoc]

@[simp] theorem bind_refl (A : Alphabet) :
    (refl A).bind F = .refl (F A) := by
  rw [refl, bind_gate]
  exact congrArg Port.ofIso (F.map_id A)

theorem bind_left (A C : Alphabet) :
    (left A C).bind F = .mk (F C) (F.mul A C) := by
  have := bind_extend F (Lab.Gate.refl (A.prod C))
  change (left A C).bind F = .mk (F C) (F.mul A C ≫₉ F.map (.id _)) at this
  simpa only [SGFun.map_id, GA.seq_id] using this

theorem bind_right (A C : Alphabet) :
    (right A C).bind F = .mk (F A) (GA.braid _ _ ≫₉ F.mul A C) := by
  have h : right A C = (left C A).trans (Lab.Gate.swap C A).port := by ext; rfl
  rw [h, bind_extend]
  exact congrArg (_root_.OAI.NumberTheory.Langlands.Port.mk _) (F.braid C A)

theorem bind_trans (p : Port A B) (q : Port B C) :
    (p.trans q).bind F = (p.bind F).trans (q.bind F) := by
  obtain ⟨D, f, rfl⟩ := p.exists_gate
  obtain ⟨E, g, rfl⟩ := q.exists_gate
  let t := (Lab.Gate.assoc A D E).symm.trans ((f.prod (.refl E)).trans g)
  have h : ((left A D).trans f.port).trans ((left B E).trans g.port) =
      (left A (D.prod E)).trans t.port := by ext; rfl
  rw [h, bind_extend, bind_extend, bind_extend]
  symm
  refine Port.mk_eq_mk.mpr ⟨F.mul D E, ?_⟩
  suffices GA.id (F A) ⊗₉ F.mul D E ≫₉ F.mul A _ ≫₉
      F.map ((GA.assoc _ _ _).inv ≫₉ f ⊗₉ GA.id _ ≫₉ g) =
      (GA.assoc _ _ _).inv ≫₉ (F.mul A D ≫₉ F.map f) ⊗₉ GA.id (F E) ≫₉
        F.mul B E ≫₉ F.map g from congrArg IsoA.hom this
  rw [GA.seq_tensor_id, F.map_seq, F.map_seq, F.map_inv]
  apply (GA.cancel_left (GA.assoc (F A) (F D) (F E))).mp
  rw [← ra₉% F.assoc, GA.seq_inv_assoc, GA.seq_inv_assoc,
    GA.seq_assoc, ra₉% F.mul_nat_left]

theorem map_bind {S' : Ac} [Tensor S'] (U : TFun S S') (p : Port A B) :
    (p.bind F).map U = p.bind (F.seq U.core) := by
  obtain ⟨C, f, rfl⟩ := p.exists_gate
  rw [bind_extend, bind_extend]
  exact congrArg (_root_.OAI.NumberTheory.Langlands.Port.mk (U (F C))) (show U.core.mul _ _ ≫₉
      U.core.map (F.mul A C ≫₉ F.map f) =
      (U.core.mul _ _ ≫₉ U.core.map (F.mul A C)) ≫₉
        U.core.map (F.map f) from by rw [U.core.map_seq, GA.seq_assoc])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Port
