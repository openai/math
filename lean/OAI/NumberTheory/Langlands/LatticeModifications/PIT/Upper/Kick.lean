module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Twirl
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Boot
public import OAI.NumberTheory.Langlands.DG.Pass

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

open Program cpx

/-!
Closing a translated boundary solution via kickback.
-/

variable (b : e.Basic) {c : Course e} {x u p q : e.Packet}

def W (c : Course e) {p q : e.Packet} (f : p ⟶ q) :=
  IsIso (c.test.gen.map f)

lemma wIso (i : p ≅ q) : W c i.hom := by
  unfold W; infer_instance

lemma W.comp {f : u ⟶ p} {g : p ⟶ q} (a : W c f) (d : W c g) : W c (f ≫ g) := by
  unfold W at *
  rw [Functor.map_comp]
  infer_instance

lemma slide_unit (a : Compatible x p) (d : Compatible u p)
    {g} (k : Boot c x u g) :
    W c (slide b a d (e.program.arrow _ _ g)) :=
  W.comp (wIso _) (W.comp (k.whisk_iso (sym a) (sym d))
    (wIso (Edict.braid b d).symm))

namespace Kick
variable (d : Compatible u x) (g : e.unit ⟶ pair d)

def push (a : Compatible u p) (v : Compatible x p) :
    p ⟶ pair (compat₂ d a v) :=
  (Edict.left b p).inv ≫ slide b (Edict.unit_compatible p) _ g ≫ (assoc b d a v).hom

lemma push_unit (a : Compatible u p) (v : Compatible x p)
    {m} (k : Boot c e.unit (pair d) m) :
    W c (push b d (e.program.arrow _ _ m) a v) :=
  W.comp (wIso (Edict.left b p).symm) (W.comp (slide_unit b _ _ k) (wIso _))

lemma push_nat (a : Compatible u p) (v : Compatible x p)
    (a' : Compatible u q) (v' : Compatible x q)
    {r} (s : Supported (Outside r) g) {f : p ⟶ q} (t : Supported r f) :
    push b d g a v ≫ whisk (compat₂ d a v) (compat₂ d a' v') (whisk v v' f) =
      f ≫ push b d g a' v' := by
  rw [push,push, ← cancel_epi (Edict.left b p).hom,
    ← Category.assoc _ f, ← Edict.left_nat b f]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← assoc_nat, ← Category.assoc, slide_nat _ _ _ _ _ s t, Category.assoc]

include b in
lemma pass {X : (cpx e.Packet).Obj} {f} (h : Cycle X 0 p f)
    (A : ∀ i, Compatible u (X.cell i)) (V : ∀ i, Compatible x (X.cell i))
    (a : Compatible u p) (v : Compatible x p)
    {j} (ν : Boot c e.unit (pair v) j)
    (solution : Boundary (twirl V) 0 e.unit
      (fun i => e.program.arrow _ (pair v) j ≫ whisk v (V i) (f i)))
    {r} (sf : ∀ i, Supported r (f i)) (sd : ∀ i k, Supported r (X.d i k))
    {m} (μ : Boot c e.unit (pair d) m) (outside : m.Uses e.st.U (Outside r)) :
    Pass (fun f => W c f) X p f := by
  let g := e.program.arrow e.unit (pair d) m
  have s : Supported (Outside r) g := ⟨_,μ.go,outside,rfl⟩
  have vp := compat₂ d a v
  have vu := sym (Edict.unit_compatible u)
  have D (i) : Compatible u ((twirl V).cell i) := compat₂ d (A i) (V i)
  let Y := twirl D
  have H := twirl_cycle D vp (twirl_cycle V v h)
  obtain ⟨z,z0,zs⟩ := twirl_boundary D vp vu _ solution

  refine ⟨Y.cell, fun i => push b d g (A i) (V i), Y.d, pair vp, pair vu, push b d g a v,
    whisk vu vp (e.program.arrow _ _ j), fun i => whisk vp (D i) (whisk v (V i) (f i)), z,
    Y.d_sq, Y.d_zero, fun i => push_unit b d (A i) (V i) μ, ?_, ν.whisk_iso vu vp,
    H.zero,H.sum,?_,z0,zs⟩
  · exact fun i k => push_nat b d g (A i) (V i) (A k) (V k) s (sd i k)
  · exact fun i => (push_nat b d g a v (A i) (V i) s (sf i)).symm

end Kick

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
