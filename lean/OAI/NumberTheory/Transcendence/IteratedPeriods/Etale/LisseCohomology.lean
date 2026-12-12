module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberGerms
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPath

/-! # Transport in the lisse cohomology of a cell family -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory AlgebraicGeometry Site Cell

attribute [local irreducible] Along.pullHet Et.pull Et.post CxSh.sectionCx CxSh.god

variable {S T : Scheme.{0}}

structure LisseCohomology (A : Cell (SFT S)) : Prop extends FiberGerms A where
  lisse (m : ℕ) [NeZero m] (i : ℤ) : (toFiberGerms.sheets m i).Lisse

namespace LisseCohomology

variable {A : Cell (SFT S)} {B : Cell (SFT T)} {x y z : S.GeomPt}
  {u : T ⟶ S} {f : Along B A u}

variable (h : LisseCohomology A)

include h in
theorem pull (hf : f.IsCart) : LisseCohomology B := by
  refine ⟨h.bc hf, fun m _ i => ((h.lisse m i).pull (EtSite.map u)).of_map
    (fun y => Equiv.ofBijective _ (hf.bijective_fiberHet _ i y)) ?_⟩
  exact h.map m i (h.bc hf) f

variable (N : ℕ) [NeZero N] (i : ℤ) (l : A.Leg x) (m : A.Leg y) (n : A.Leg z)

def transportStalk (g : EtPath x y) : A.relHet (ZMod N) i x ≃ₗ[ZMod N] A.relHet (ZMod N) i y :=
  { g.trAdd (h.lisse N i) with
    map_smul' := fun c => g.tr_map (h.lisse N i) (h.lisse N i) (h.map_smul N i c) }

/-- Transport of cell cohomology along étale paths. -/
def transportHet (g : EtPath x y) : l.cell.Het (ZMod N) i ≃ₗ[ZMod N] m.cell.Het (ZMod N) i :=
  (l.stalk (ZMod N) i).trans ((h.transportStalk N i g).trans (m.stalk (ZMod N) i).symm)

theorem transport_stalk (g : EtPath x y) (a) :
    g.tr (h.lisse N i) (l.stalk (ZMod N) i a) = m.stalk (ZMod N) i (h.transportHet N i l m g a) :=
  ((m.stalk (ZMod N) i).apply_symm_apply _).symm

theorem locallyConstant_transportHet : IsLocallyConstant (h.transportHet N i l m) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(FPath.locallyConstant_tr (h.lisse N i)).eventually_eq g] with k e
  ext a
  apply (m.stalk (ZMod N) i).injective
  rw [← transport_stalk, ← transport_stalk, e]

@[simp] theorem transportHet_refl : h.transportHet N i l l (.refl _) = .refl _ _ := by
  ext a
  apply (l.stalk (ZMod N) i).injective
  rw [← transport_stalk]
  simp

theorem transportHet_trans (g : EtPath x y) (k : EtPath y z) :
    h.transportHet N i l n (g.trans k) = (h.transportHet N i l m g).trans (h.transportHet N i m n k) := by
  ext a
  apply (n.stalk (ZMod N) i).injective
  simp [← transport_stalk]

theorem transportHet_trans_apply (g : EtPath x y) (k : EtPath y z) (a) :
    h.transportHet N i l n (g.trans k) a = h.transportHet N i m n k (h.transportHet N i l m g a) := by
  rw [h.transportHet_trans N i l m]; rfl

@[simp] theorem transportHet_symm (g : EtPath x y) :
    h.transportHet N i m l g.symm = (h.transportHet N i l m g).symm := by
  ext a
  apply (h.transportHet N i l m g).injective
  rw [← transportHet_trans_apply]
  simp

theorem postEX_transportHet {N' : ℕ} [NeZero N'] (g : EtPath x y) (α : ZMod N →+ ZMod N') (a) :
    m.cell.postEX (SFT.forget _) i α (h.transportHet N i l m g a) =
      h.transportHet N' i l m g (l.cell.postEX (SFT.forget _) i α a) := by
  apply (m.stalk (ZMod N') i).injective
  rw [← m.postEX_stalk, ← h.transport_stalk, ← h.transport_stalk, ← l.postEX_stalk]
  exact (g.tr_map (h.lisse N i) (h.lisse N' i) (h.map_postEX N i α) _).symm

/-- Sections coming from total cohomology are transported along lifted paths. -/
theorem transportHet_pushPath (hf : f.IsCart)
    (s : x.Lift u) (t : y.Lift u) (p : EtPath s.up t.up)
    (j : Along l.cell B s.hom) (hj : j.base ≫ f.base = l.arrow.base)
    (k : Along m.cell B t.hom) (hk : k.base ≫ f.base = m.arrow.base)
    (b : B.Het (ZMod N) i) :
    h.transportHet N i l m (s.pushPath t p) (j.pullHet (ZMod N) i b) =
      k.pullHet (ZMod N) i b := by
  apply (m.stalk (ZMod N) i).injective
  rw [← transport_stalk, l.stalk_pull (ZMod N) i hf s j hj, m.stalk_pull (ZMod N) i hf t k hk]
  exact OverPoint.Lift.tr_pushPath (h.lisse N i) (fun _ v => hf.germHet (ZMod N) i v b)
    (h.global_bc N i hf b) s t p

/-- Transport along a field embedding is the usual pullback. -/
theorem transportHet_embedding (e : EtEmbedding x y)
    (k : Along m.cell l.cell (Sp.map e.hom))
    (hk : k.base ≫ l.arrow.base = m.arrow.base) (a) :
    h.transportHet N i l m e.path a = k.pullHet (ZMod N) i a := by
  let s : x.Lift x.hom := ⟨𝟙 _, Category.id_comp _⟩
  let t : y.Lift x.hom := ⟨Sp.map e.hom, e.comm⟩
  let d : EtEmbedding s.up t.up := ⟨e.hom, Category.comp_id _⟩
  rw [← s.pushPath_embedding t e d rfl]
  simpa using h.transportHet_pushPath N i l m l.cart s t d.path (.id _)
    (by simp) k hk a

/-- Functoriality of transport. -/
theorem transportHet_along (h' : LisseCohomology B)
    (s : x.Lift u) (t : y.Lift u) (p : EtPath s.up t.up)
    (l' : B.Leg s.up) (m' : B.Leg t.up)
    (f : Along B A u)
    (j : Along l'.cell l.cell (𝟙 _)) (hj : j.base ≫ l.arrow.base = l'.arrow.base ≫ f.base)
    (k : Along m'.cell m.cell (𝟙 _)) (hk : k.base ≫ m.arrow.base = m'.arrow.base ≫ f.base)
    (a) :
    h'.transportHet N i l' m' p (j.pullHet (ZMod N) i a) =
      k.pullHet (ZMod N) i (h.transportHet N i l m (s.pushPath t p) a) := by
  induction x, s using OverPoint.Lift.induction with | taut z =>
  induction y, t using OverPoint.Lift.induction with | taut w =>
  apply (m'.stalk (ZMod N) i).injective
  rw [← transport_stalk]
  change p.tr _ (l'.cart.stalkHet _ _ _) = m'.cart.stalkHet _ _ _
  rw [← f.fiberHet_stalk (ZMod N) i z l.cart l'.cart j hj,
    ← f.fiberHet_stalk (ZMod N) i w m.cart m'.cart k hk]
  change _ = f.fiberHet _ _ _ (m.stalk (ZMod N) i _)
  rw [← transport_stalk, OverPoint.Lift.pushPath_taut, Geom.sendPath_tr]
  exact p.tr_map _ (h'.lisse N i) (h.map N i h'.toFiberGerms f) _

end LisseCohomology
end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
