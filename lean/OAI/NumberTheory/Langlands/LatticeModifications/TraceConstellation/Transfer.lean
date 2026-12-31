module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation.Invariant
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! # Positive arrows of stable paint through iso seed edges of fixed width and mass -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation

open _root_.CategoryTheory DG Lab Probe Filter Supply PIT Emission XP Oriel EyeYear Stern
open scoped Ac

set_option autoImplicit false

-- Control projection defeq cost on nested categories
set_option backward.isDefEq.lazyProjDelta false

private lemma up_iff {H : Heart} (m : Mint H) {x y : H.C}
    {a : Mor x y} (i : a.IsIso) {B}
    (f : B ⟶ m.up.obj x) {p : Sb x} {q : Sb y} (eq : a.push p = q) :
    Same f (m.up.map p.incl) ↔ Same (f ≫ m.up.map a) (m.up.map q.incl) := by
  have : IsIso (m.up.map a) :=
    (m.up.mapIso ⟨a,i.iso.inv,i.iso.hom_inv,i.iso.inv_hom⟩).isIso_hom
  have s : Same (m.up.map p.incl ≫ m.up.map a) (m.up.map q.incl) := by
    rw [← m.up.map_comp]
    refine same_up m ((Sb.incl_monic _).seq i.monic) (Sb.incl_monic _) ?_
    change (p.incl ≫ₐ a).range = q.incl.range
    rw [Mor.range_seq, Sb.range_incl, Sb.range_incl, eq]
  exact ⟨fun h => (h.post _).trans s, fun h => Same.cancel _ (h.trans s.symm)⟩

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w v : (x.scene U F m).seed.Obj}

private def Mate (e : Eyed U F m c w) (e' : Eyed U F m c v) : Prop :=
  e.Y = e'.Y ∧ HEq e.S e'.S ∧ e.p = e'.p

variable (r : Register x U F m)
include r

private lemma mate (ew : wide w = wide v) {q} (e : Eyed U F m c w) (eq : e.qty = q) :
    ∃ e' : Eyed U F m c v, Mate e e' ∧ e'.qty = q := by
  have h : peak x U F m v e.p = peak x U F m w e.p :=
    (r.audit _ _).width.trans ((congrArg (· + _) ew.symm).trans (r.audit _ _).width.symm)
  have l : (Oriel.bare x U F m).roll.live v e.p :=
    (roll_live _ _).mpr (h.symm ▸ (roll_live _ _).mp e.live)
  have s := ((r.audit _ _).floats l).swarm
  exact ⟨⟨e.Y,e.r,e.good,e.S,e.p,l,r.ok s,_,r.forms s⟩, ⟨rfl,.refl _,rfl⟩, h.trans eq⟩

private lemma report {q} (e : Eyed U F m c w) (eq : e.qty = q) :
    Report e q (rate w * (Oriel.bare x U F m).test.rank e.p) := by
  have h := (r.audit _ _).floats e.live
  subst q
  exact ⟨rfl,h.swarm,_,h.valid,(r.audit _ _).mass⟩

variable (u : (x.scene U F m).seed.edge w v)
  {P : Paint x m} {X} (f : X ⟶ Stern.seed U F m c w)

private lemma paired (er : rate w = rate v) (i : IsIso (pushed u c)) (h : Stable U F m c P) :
    ∀ᶠ q in upper F, ∀ e e', Mate e e' → e.qty = q → e'.qty = q →
      (e.Shows P f ↔ e'.Shows P (f ≫ pushed u c)) := by
  filter_upwards [h] with q hp e e' mated eq eq'
  have s := report r e eq
  have s' := report r e' eq'
  rw [er,mated.2.2] at s
  have push := hp s s'
  obtain ⟨Y,_,g,S,p,l,b,_,_⟩ := e
  obtain ⟨Y',_,_,S',p',l',b',_,_⟩ := e'
  obtain ⟨(rfl : Y = Y'), sh, (rfl : p = p')⟩ := mated
  obtain rfl : S = S' := eq_of_heq sh
  have j := EyeYear.flip u p S l l' b b' g i
  dsimp only [Eyed.Shows, Eyed.seen, Eyed.mark]
  rw [Functor.map_comp, Category.assoc, EyeYear.commute u p S l l' b,
    ← Category.assoc _ (mark U F m c Y S w p l b)]
  exact up_iff Y j _ (push _ j)

lemma transfer (ew : wide w = wide v) (er : rate w = rate v)
    (i : IsIso (pushed u c)) (h : Stable U F m c P) :
    Pos U F m c w P f ↔ Pos U F m c v P (f ≫ pushed u c) := by
  constructor
  · intro p
    filter_upwards [p,paired r u f er i h] with q h k e' eq'
    obtain ⟨e,⟨y,z,t⟩,eq⟩ := mate r ew.symm e' eq'
    exact (k e e' ⟨y.symm,z.symm,t.symm⟩ eq eq').mp (h e eq)
  · intro p
    filter_upwards [p,paired r u f er i h] with q h k e eq
    obtain ⟨e',l,eq'⟩ := mate r ew e eq
    exact (k e e' l eq eq').mpr (h e' eq')

end OAI.NumberTheory.Langlands.LatticeModifications.TraceConstellation
