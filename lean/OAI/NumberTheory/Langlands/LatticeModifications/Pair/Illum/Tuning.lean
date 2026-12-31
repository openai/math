module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Flick
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Trill

/-! # Clean sounds -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


private lemma eqv {C D E : Ac.{0}} {x : C} {y : D} {a : Matinee x y}
    {V : AF C E} {W : AF D E}
    {k : IsoA (V x) (W y)} (h : a.Displays V W k)
    {f : Mor x x} {g : Mor y y} (s : a.Sends f g) :
    V.map f ≫ₐ k.hom = k.hom ≫ₐ W.map g := by
  obtain ⟨i,t⟩ := h
  unfold Matinee.Sends at s
  rw [← t, ← Mor.seq_assoc,i.natural,AF.seq_map,
    Mor.seq_assoc, ← W.map_seq,s,W.map_seq,Mor.seq_assoc]


open _root_.CategoryTheory DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F G H : Face} {m n l : f.records I}
variable {X : Objective (f.years I) U F m} {Y : Objective (f.years I) U G n}
variable {Z : Objective (f.years I) U H l}

variable [Db.Law] {g : Focus X} {h : Focus Y} {a : X.Scope} {b : Y.Scope}
variable {d : X.venue.C ⟶ Y.venue.C} {p : Flick X Y d}
variable {r : Lens g} {s : Lens h} {i : a.Eye} {j : b.Eye}
variable {δ : IsoA (f.see U (r.wire i)) (f.see U (s.wire j))}
variable (e : Spool f U)

lemma Flick.hears (x : g.Sharp) (y : h.Sharp)
    (glow : p.Glow r s i j δ) (u : f.Song I) :
    ringBell (e.chime u) (r.wire i) ≫ₐ δ.hom = δ.hom ≫ₐ ringBell (e.chime u) (s.wire j) := by
  have t := eqv glow (p.sounds u)
  let m := r.read i
  let n := s.read j
  change (g.Γ i.p).map _ ≫ₐ m.inv ≫ₐ δ.hom ≫ₐ n.hom =
    (m.inv ≫ₐ δ.hom ≫ₐ n.hom) ≫ₐ (h.Γ j.p).map _ at t
  apply n.hom_isIso.cancel_right.mp


  have t := Mor.pre m.hom t
  rw [← Mor.seq_assoc,r.toll e x u i,Mor.seq_assoc,m.hom_inv_seq,
    Mor.seq_assoc m.inv,m.hom_inv_seq,Mor.seq_assoc,s.toll e y u j] at t
  rw [Mor.seq_assoc,Mor.seq_assoc]
  exact t

omit [Db.Law] in
lemma Spool.bank (e : Spool f U) : f.T.Bank f.regionSeed :=
  ((U.store_bank _ _).mp e.shared.bank).exists.choose_spec

lemma Flick.clean (x : g.Sharp) (y : h.Sharp)
    (glow : p.Glow r s i j δ) :
    GlowClean e.d (f.zone U) δ.hom := by
  intro a
  obtain ⟨u,rfl⟩ := e.surj f.regionSeed e.bank (tUnit _) (tUnit _) a
  exact commuteBell (e.chime u) (Flick.hears e x y glow u).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
