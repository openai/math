module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineExt
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineCode
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeRigidity

/-!
# Multiplication law of a line extension

Bridge with codes and construction of the multiplication witness.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {R : Type} [CommRing R]

section

variable {S : Scheme.{0}} {A E G : AGp S} {s : S.pt R}

lemma exists_duo (z : (A.alg.prod A.alg).pt s) :
    ∃ x y, A.duo x y = z :=
  ⟨A.run (SFT.fst _ _) z,A.run (SFT.snd _ _) z,by simp [duo,raw_run]⟩

namespace Code.ExtRep

variable [IsLocalRing R] {c : G.Code A.alg} {i : G ⟶ E} {p : E ⟶ A} (r : c.ExtRep i p)

def multiplier : G.Cochain (A.alg.prod A.alg) where
  val z := r.val (r.pt (A.run (SFT.fst _ _) z) 0 + r.pt (A.run (SFT.snd _ _) z) 0)

lemma binary_multiplier (x y : A.pt s) :
    r.multiplier.binary x y = r.val (r.pt x 0 + r.pt y 0) := by
  simp [multiplier,Cochain.binary,duo,run]

lemma multiplies : r.Multiplies r.multiplier := by
  intro R _ _ s v w
  have h (v : E.pt s) : r.pt (p.pt s v) 0 + i.pt s (r.val v) = v := by simp
  rw [binary_multiplier,add_comm (r.val v + _),← act,map_add,add_add_add_comm
      (r.pt _ _),h,h]

lemma multiplier_section : r.multiplier.d = c.defect := by
  apply (r.multiplier.d_eq _).mpr
  intro R R' _ _ _ _ s t φ e z
  obtain ⟨x,y,rfl⟩ := exists_duo z
  rw [transfer_duo,← Cochain.binary, ← Cochain.binary]
  simp only [defect, sub_val, pull_val]
  have h := r.val_map φ e (r.pt x 0 + r.pt y 0)
  rw [map_add, map_pt, map_pt, r.multiplies, ← binary_multiplier] at h
  simp only [p_pt, val_pt,map_zero,add_zero,map_add] at h
  simp [duo,eq_sub_iff_add_eq'.mpr h]
  abel

end Code.ExtRep
end

lemma Extension.pre_iso {S : Scheme.{0}} {H G E A : AGp S} {i : G ⟶ E} {p : E ⟶ A}
    (h : Extension i p) (f : H ⟶ G) [IsIso f] : Extension (f ≫ i) p where
  surj s := h.surj s
  inj s := (h.inj s).comp (bijective_pt f s).injective
  exact s x := by
    rw [h.exact s x]
    constructor
    · rintro ⟨g,rfl⟩
      obtain ⟨y,rfl⟩ := (bijective_pt f s).surjective g
      exact ⟨y,rfl⟩
    · rintro ⟨y,rfl⟩; exact ⟨_,rfl⟩

variable {k : Type} [Field k] {A : AGp (Sp k)}

/-- Additivity defect of a line. -/
def lineDefect (A : AGp (Sp k)) (L : A.alg.X.Line) : (A.alg.prod A.alg).X.Line :=
  A.addHom.hom.lineMap L /
    ((SFT.fst _ _).hom.lineMap L * (SFT.snd _ _).hom.lineMap L)

lemma lineCode_defect (L : A.alg.X.Line) :
    lineCode (A.alg.prod A.alg) (lineDefect A L) = (lineCode A.alg L).defect := by
  simp [lineDefect,lineCode_pull,Code.defect,sub_add_eq_sub_sub]

namespace LineExt

variable [IsLocalRing R] {q : (Sp k).pt R}
    {L : A.alg.X.Line} (E : A.LineExt L)

def val (g : E.G.pt q) : Rˣ := g.val.evalU E.s

lemma act (g : E.G.pt q) (t : E.T.pt q) :
    E.val (g + E.i.pt q t) = E.val g * (E.coord.pt q t ()).toMul :=
  Units.ext (E.law g t)

def inc : GmGroup k ⟶ E.G :=
  ((gmCoords k).iso E.coord).hom ≫ E.i

lemma act_inc (g : E.G.pt q) (t : (GmGroup k).pt q) :
    E.val (g + E.inc.pt q t) = E.val g * gmUnit t := by
  rw [inc,comp_pt,AddMonoidHom.comp_apply,E.act,TorusCoords.pt_iso]
  rfl

/-- Representation of the line code. -/
def rep : (lineCode A.alg L).ExtRep E.inc E.p where
  seq := E.extension.pre_iso _
  t := unitCochain E.G.alg E.s
  sec := by rw [unitCochain_section E.reg,lineCode_pull]
  act' g t := by
    apply gmUnit_injective
    simp only [gmUnit_add,unitCochain_val,gmUnit_of]
    exact E.act_inc ..

lemma rep_val (g : E.G.pt q) : E.rep.val g = gmOf q (E.val g) := rfl

def pt (x : A.pt q) (u : Rˣ) : E.G.pt q := E.rep.pt x (gmOf q u)

@[simp] lemma p_pt (x : A.pt q) (u : Rˣ) : E.p.pt q (E.pt x u) = x := E.rep.p_pt ..

@[simp] lemma val_pt (x : A.pt q) (u : Rˣ) : E.val (E.pt x u) = u :=
  gmOf_injective (s := q) (E.rep.val_pt ..)

lemma ext_pt {g h : E.G.pt q} (e : E.p.pt q g = E.p.pt q h) (t : E.val g = E.val h) :
    g = h :=
  E.rep.ext_pt e (congrArg (gmOf q) t)

@[simp] lemma pt_eta (g : E.G.pt q) : E.pt (E.p.pt q g) (E.val g) = g :=
  E.ext_pt (by simp) (by simp)

/-- Multiplication law as a frame of the defect. -/
def multiplier : (A.alg.prod A.alg).X.Rawˣ := E.rep.multiplier.unit

lemma multiplier_section :
    E.rep.multiplier.d = lineCode _ (lineDefect A L) := by
  rw [lineCode_defect,E.rep.multiplier_section]

lemma multiplier_reg : (lineDefect A L).Reg E.multiplier.val :=
  section_unit E.multiplier_section

def mult (x y : A.pt q) : Rˣ := (A.duo x y).val.evalU E.multiplier

lemma val_add (g h : E.G.pt q) :
    E.val (g+h) = E.val g * E.val h * E.mult (E.p.pt q g) (E.p.pt q h) := by
  rw [mult,multiplier,(locality_line E.multiplier_section).unit_eval]
  apply gmOf_injective (s := q)
  rw [gmOf_mul,gmOf_mul,gmOf_unit]
  exact E.rep.multiplies g h

lemma eval_add (g h : E.G.pt q) :
    (g+h).val.eval E.s.val = g.val.eval E.s.val * h.val.eval E.s.val *
      (A.duo (E.p.pt q g) (E.p.pt q h)).val.eval E.multiplier.val :=
  congrArg Units.val (E.val_add g h)

lemma mult_zero : E.mult (0 : A.pt q) 0 = (E.val (0 : E.G.pt q))⁻¹ := by
  have := E.val_add (0 : E.G.pt q) 0
  rw [eq_inv_iff_mul_eq_one,mul_comm]
  simpa [mul_assoc] using this

include E in
lemma defect_iso : (lineDefect A L).Isomorphic 1 :=
  lineCode_split.mp ⟨_,E.multiplier_section⟩

end LineExt

lemma gm_affine (k : Type) [Field k] : IsAffine (GmGroup k).alg.X := by
  rw [GmGroup_alg]
  infer_instance

lemma lineExt_iff (h : A.AbVar) (L : A.alg.X.Line) :
    Nonempty (A.LineExt L) ↔ (lineDefect A L).Isomorphic 1 := by
  refine ⟨fun ⟨E⟩ => E.defect_iso,fun hL => ?_⟩
  have := gm_affine k
  obtain ⟨b,hb⟩ := (lineCode_split (X := A.alg.prod A.alg)).mpr hL
  rw [lineCode_defect] at hb
  obtain ⟨G,i,p,r,-⟩ := (Code.law h hb).exists_extRep (lineCode_zlt _ _)
  have hs : r.t.d = lineCode _ (p.alg.hom.lineMap L) := by rw [r.sec,lineCode_pull]
  refine ⟨⟨G,_,gmCoords k,i,p,r.seq,r.t.unit,section_unit hs,?_⟩⟩
  intro R _ _ q g t
  have eval (g : G.pt q) : g.val.eval r.t.unit.val = (gmUnit (r.val g)).val :=
    congrArg Units.val ((locality_line hs).unit_eval (G.rawEquiv _ g))
  rw [eval,eval,r.act,gmUnit_add]; rfl

end OAI.NumberTheory.Transcendence.AGp
