module

public import OAI.NumberTheory.Langlands.PP.Realizes
import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Evaluation in an abelian category

Let S be a predicate system on wires in C. Given F from C to D and interpretation
of S on F (i.e., a PP homomorphism into F.pp), evaluate its graph category exactly in D.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open RawPP

universe u

variable {C D : Ac.{u}} [Abel D] {X Y : C}

namespace PP

/-- Placement of a box as an object, by an explicit span of a mono and an epi. -/
structure Placement {F : AF C D} (A : F.pp.Box X) where
  obj : D
  dom : D
  i : Mor dom (F X)
  p : Mor dom obj
  monic : i.Monic
  epic : p.Epic
  hi : i.range = A.hi
  lo : p.ker = i.pull A.lo

variable {F : AF C D} {A : F.pp.Box X} {B : F.pp.Box Y}

namespace Placement

def interval (A : F.pp.Box X) : Placement A :=
  let H : Sb (F X) := A.hi
  let K := H.incl.pull A.lo
  ⟨_, _, H.incl, K.proj, H.incl_monic, K.proj_epic, H.range_incl, K.ker_proj⟩

@[instance_reducible] def wire (h : A.hi = ⊤) (k : A.lo = ⊥) : Placement A :=
  ⟨F X, F X, aid _, aid _, by intro _ _ e; simpa using e, fun x => ⟨x, by simp⟩,
    (Mor.range_aid _).trans h.symm,
    ((Mor.ker_aid _).trans k.symm).trans (Mor.aid_pull _).symm⟩

variable (U : Placement A) (V : Placement B)

theorem mem_hi (x : El (F X)) :
    F.ppModel.mem A.hi x ↔ ∃ t, U.i t = x := by
  let H : Sb (F X) := A.hi
  change x ∈ H ↔ _
  rw [← show U.i.range = H from U.hi]
  rfl

theorem mem_lo (t) :
    F.ppModel.mem A.lo (U.i t) ↔ U.p t = 0 :=
  show t ∈ U.i.pull A.lo ↔ _ by rw [← U.lo]; rfl

@[instance_reducible] def code : F.ppModel.Code A where
  El := El U.obj
  rep x y := ∃ t, U.i t = x ∧ U.p t = y
  dom x := by
    erw [U.mem_hi]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, t, rfl, rfl⟩
    · rintro ⟨_, t, rfl, _⟩; exact ⟨_, rfl⟩
  ker x := by
    constructor
    · intro h
      obtain ⟨t, rfl⟩ := (U.mem_hi x).mp (F.ppModel.mono A.le h)
      exact ⟨_, rfl, (U.mem_lo _).mp h⟩
    · rintro ⟨t, rfl, k⟩
      exact (U.mem_lo _).mpr k
  surj y := by obtain ⟨t, rfl⟩ := U.epic y; exact ⟨_, t, rfl, rfl⟩
  unique := by
    rintro _ _ _ ⟨t, rfl, rfl⟩ ⟨s, k, rfl⟩
    rw [U.monic k]
  sub := by
    rintro _ _ _ _ ⟨t, rfl, rfl⟩ ⟨s, rfl, rfl⟩
    exact ⟨t-s, U.i.map_sub .., U.p.map_sub ..⟩

theorem rep (t) : U.code.rep (U.i t) (U.p t) := ⟨t, rfl, rfl⟩

theorem wire_rep (h : A.hi = ⊤) (k : A.lo = ⊥) (x : El (F X)) :
    (wire h k).code.rep x x :=
  ⟨x, Mor.aid_apply _, Mor.aid_apply _⟩

open bip

private theorem represented {X Y A B : D} {p : Mor X A} {q : Mor Y B}
    (hp : p.Epic) (hq : q.Epic)
    (R : Sb (bip X Y)) (f : El A → El B)
    (h : ∀ x y, pair x y ∈ R ↔ f (p x) = q y) :
    ∃ g : Mor A B, ∀ a, g a = f a := by
  let S := (bip.map p q).push R
  have hf (a b) : pair a b ∈ S ↔ f a = b := by
    constructor
    · rintro ⟨v, hv, e⟩
      rw [bip.map_apply, pair_inj] at e
      rw [← e.1, ← e.2, ← h, pair_eta]
      exact hv
    · obtain ⟨x, rfl⟩ := hp a
      obtain ⟨y, rfl⟩ := hq b
      exact fun e => ⟨_, (h _ _).mpr e, by simp⟩
  have hg : S.IsGraph := by intro a; simp only [hf]; exact existsUnique_eq'
  obtain ⟨g, eg⟩ := hg.exists_graph
  refine ⟨g, fun a => ((hf _ _).mp ?_).symm⟩
  rw [← eg]
  simp

theorem exists_arrow {r : F.pp.pred (bip X Y)} (h : F.pp.Maps A B r) :
    ∃ g : Mor U.obj V.obj, U.code.Shows V.code r (fun a => g a) := by
  obtain ⟨f, hf⟩ := h.exists_shows U.code V.code
  let R := (desc (U.i ≫ₐ F.map inl) (V.i ≫ₐ F.map inr)).pull r
  have hf' (t s) : pair t s ∈ R ↔ f (U.p t) = V.p s := by
    simp only [R, Mor.mem_pull, desc_apply, fst_pair, snd_pair, Mor.seq_apply]
    change F.ppModel.mem r (F.ppModel.pair (U.i t) (V.i s)) ↔ _
    erw [hf.iff_rep (U.rep t)]
    exact ⟨fun k => V.code.unique k (V.rep s), fun e => e.symm ▸ V.rep s⟩
  obtain ⟨g, hg⟩ := represented U.epic V.epic R f hf'
  exact ⟨g, (show (fun a => g a) = f from funext hg).symm ▸ hf⟩

end Placement

end PP

namespace RawPP.Hom

open PP

variable {S : PP C} {F : AF C D} (m : S.Hom F.pp)
  {U V W : S.cat}

@[instance_reducible] def evalBox (A : S.Box X) : F.pp.Box X := ⟨_, _, m.mono A.le⟩

@[instance_reducible] def placeAux : (U : S.Node) → Placement (m.evalBox U.box)
  | .wire _ => Placement.wire m.app_top m.app_bot
  | .interval A => Placement.interval (m.evalBox A)

@[instance_reducible] def place (U : S.cat) : Placement (m.evalBox (Node.box U)) :=
  m.placeAux U

theorem exists_evalArrow (f : Mor U V) :
    ∃ g : Mor (m.place U).obj (m.place V).obj,
      (m.place U).code.Shows (m.place V).code (m (S.asGraph f).rel) (fun x => g x) :=
  let h := (S.asGraph f).maps
  Placement.exists_arrow _ _ {
    dom := (m.app_map ..).symm.trans (congrArg m.app h.dom)
    ran := (m.app_map ..).symm.le.trans (m.mono h.ran)
    ker := (m.mono h.ker).trans (m.app_pre ..).le
    mulVal := (m.app_pre ..).symm.trans (congrArg m.app h.mulVal)
  }

def evalArrow (f : Mor U V) : Mor (m.place U).obj (m.place V).obj :=
  (m.exists_evalArrow f).choose

theorem evalShows (f : Mor U V) :
    (m.place U).code.Shows (m.place V).code (m (S.asGraph f).rel)
      (fun x => m.evalArrow f x) :=
  (m.exists_evalArrow f).choose_spec

theorem evalDesc (f : Mor U V) (g : Mor (Node.base U) (Node.base V))
    (hg : (S.asGraph f).rel = S.descGraph g (Node.box U) (Node.box V))
    {x u} (hx : (m.place U).code.rep x u) :
    (m.place V).code.rep (F.ppModel.act g x) (m.evalArrow f u) := by
  have hr : m (S.asGraph f).rel =
      F.pp.descGraph g (m.evalBox (Node.box U)) (m.evalBox (Node.box V)) := by
    simp only [hg, descGraph, evalBox, app_inf, app_pre]
  rw [← (m.evalShows f).iff_rep hx, hr, Model.pair_mem_descGraph, sub_self]
  exact ⟨(m.place U).code.hi hx, F.ppModel.zero_mem _⟩

theorem evalAid (U : S.cat) : m.evalArrow (aid U) = aid _ := by
  refine Mor.ext fun u => ?_
  obtain ⟨x, hx⟩ := (m.place U).code.surj u
  rw [Mor.aid_apply]
  apply (m.place U).code.unique _ hx
  simpa using m.evalDesc (aid U) (aid _) rfl hx

theorem evalSeq (f : Mor U V) (g : Mor V W) :
    m.evalArrow (f ≫ₐ g) = m.evalArrow f ≫ₐ m.evalArrow g := by
  have h := m.evalShows (f ≫ₐ g)
  have e : m (S.asGraph (f ≫ₐ g)).rel =
      F.pp.seq (m (S.asGraph f).rel) (m (S.asGraph g).rel) := by
    change m (S.seq (S.asGraph f).rel (S.asGraph g).rel) = _
    simp only [RawPP.seq, app_map, app_inf, app_pre]
  rw [e] at h
  refine Mor.ext fun x => ?_
  rw [Mor.seq_apply]
  exact congrFun (h.unique_fun ((m.evalShows f).seq (m.evalShows g))) x

theorem evalAdd (f g : Mor U V) :
    m.evalArrow (f + g) = m.evalArrow f + m.evalArrow g := by
  have h := m.evalShows (f + g)
  have e : m (S.asGraph (f + g)).rel =
      F.pp.addGraph (m (S.asGraph f).rel) (m (S.asGraph g).rel) := by
    change m (S.addGraph (S.asGraph f).rel (S.asGraph g).rel) = _
    simp only [addGraph, app_map, app_inf, app_pre]
  rw [e] at h
  refine Mor.ext fun x => ?_
  rw [Mor.add_apply]
  exact congrFun (h.unique_fun ((m.evalShows f).add (m.evalShows g))) x

/-- Evaluation of graph category given an interpretation. -/
def evaluator : AF S.cat D where
  obj U := (m.place U).obj
  map := m.evalArrow
  map_aid := m.evalAid
  map_seq := m.evalSeq
  map_add := m.evalAdd

theorem evaluator_exact : m.evaluator.Exact := by
  intro U V W f g h
  constructor
  · apply (m.evalShows f).injective_iff.mpr
    have e := (S.shows f).injective_iff.mp h.monic
    exact (m.app_pre ..).symm.trans (congrArg m.app e)
  · apply ((m.evalShows f).exact_iff (m.evalShows g)).mpr
    have e := ((S.shows f).exact_iff (S.shows g)).mp h.exact
    exact ((m.app_pre ..).symm.trans (congrArg m.app e)).trans (m.app_map ..)
  · apply (m.evalShows g).surjective_iff.mpr
    have e := (S.shows g).surjective_iff.mp h.epic
    exact (m.app_map ..).symm.trans (congrArg m.app e)

theorem eval_wire_rep (x : El (F X)) :
    (m.place (S.wire X)).code.rep x x :=
  Placement.wire_rep m.app_top m.app_bot x

theorem evaluator_wire (f : Mor X Y) :
    m.evaluator.map (S.wire.map f) = F.map f := by
  refine Mor.ext fun x => ?_
  exact (m.place (S.wire Y)).code.unique
    (m.evalDesc (S.wire.map f) f rfl (m.eval_wire_rep x))
    (m.eval_wire_rep (F.map f x))

theorem evaluator_range (f : Mor U (S.wire X)) :
    (m.evaluator.map f).range = m (S.rangePred f) := by
  erw [rangePred, ran, app_map]
  exact Sb.ext fun x => ((m.evalShows f).ran_iff (m.eval_wire_rep x)).symm

theorem evaluator_sub (p : S.pred X) :
    m.evaluator.sub (S.asSub p) = m p := by
  obtain ⟨_, f, rfl⟩ := S.exists_rangePred p
  rw [S.asSub_rangePred, m.evaluator_exact.sub_range, m.evaluator_range]

end RawPP.Hom
end OAI.NumberTheory.Langlands
