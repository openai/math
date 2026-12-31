module

public import OAI.NumberTheory.Langlands.NSASpool
public import OAI.NumberTheory.Langlands.TensorPP.PPActive
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Tensor predicates in batches

`B : P.Batch M` specifies a realization on bounded-mass wires and
tensor cylinders per component. We descend:

* `B.eval`, `B.echo` (cylinders, active arrows) at the limit;
* cylinders are computed on representatives, as is active whisker
  on arrows coming from representatives.

See also `BatchStorage` for storage here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)
variable [Serre.Available.{0}]

/-- An additive functor to the limit, specified componentwise. -/
structure RawFam (A : Ac.{0}) where
  cell (i : I) : AF A (C i)
  ok (X : A) : P.ok fun i => cell i X

namespace RawFam

variable {P} {A : Ac.{0}} (R : P.RawFam A)

@[instance_reducible]
def lim : AF A P.cat where
  obj X := P.obj _ (R.ok X)
  map f := P.map _ _ (fun i => (R.cell i).map f)
  map_aid X := by simp only [AF.map_aid]; rfl
  map_add f g := by simp [P.map_add]
  map_seq {X Y} _ f g := by
    rw [← P.map_seq]
    exact P.map_congr _ _ fun i => AF.map_seq ..

variable {X Y : A}

omit [Serre.Available] in
private theorem graphSb_ker {E : Ac.{0}} [Abel E] (F : AF A E) (f : Mor (F X) (F Y)) :
    F.graphSb f = (F.map bip.fst ≫ₐ f - F.map bip.snd).ker := by
  ext
  simp [sub_eq_zero]

theorem sub_graphSb (X Y) (f : ∀ i, Mor (R.cell i X) (R.cell i Y)) :
    P.sub (R.lim (bip X Y)) (fun i => (R.cell i).graphSb (f i)) =
      R.lim.graphSb (P.map (R.lim X) (R.lim Y) f) := by
  simp only [graphSb_ker]
  rw [P.sub_ker _ (R.lim Y), P.map_sub, P.map_seq _ (R.lim X)]
  rfl

variable (T : P.RawFam A)

structure Shift (R T : P.RawFam A) where
  send (i : I) : (R.cell i).pp.Hom (T.cell i).pp
  well (X : A) (p q : ∀ i, Sb (R.cell i X)) :
    P.sub (R.lim X) p = P.sub (R.lim X) q →
    P.sub (T.lim X) (fun i => (send i).wireSb (p i)) =
      P.sub (T.lim X) (fun i => (send i).wireSb (q i))

namespace Shift

variable {R T} (F : R.Shift T)

def act (p : Sb (R.lim X)) : Sb (T.lim X) :=
  P.sub (T.lim X) fun i =>
    (F.send i).wireSb ((P.sub_surjective (R.lim X) p).choose i)

theorem act_sub (X) (p : ∀ i, Sb (R.cell i X)) :
    F.act (P.sub (R.lim X) p) = P.sub (T.lim X) (fun i => (F.send i).wireSb (p i)) :=
  F.well X _ _ (P.sub_surjective (R.lim X) _).choose_spec

private theorem map_def (f : Mor X Y) :
    R.lim.map f = P.map _ _ (fun i => (R.cell i).map f) := rfl

def sendLim : R.lim.pp.Hom T.lim.pp where
  app := F.act
  app_top {X} := by
    change F.act (⊤ : Sb (R.lim X)) = ⊤
    rw [← P.sub_top, act_sub]
    exact (P.sub_congr _ (t := _) fun i => (F.send i).wireSb_top).trans (P.sub_top _)
  app_bot {X} := by
    change F.act (⊥ : Sb (R.lim X)) = ⊥
    rw [← P.sub_bot, act_sub]
    exact (P.sub_congr _ (t := _) fun i => (F.send i).wireSb_bot).trans (P.sub_bot _)
  app_inf {X} p q := by
    change F.act (p ⊓ q : Sb (R.lim X)) = _ ⊓ _
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
    obtain ⟨q, rfl⟩ := P.sub_surjective (R.lim X) q
    rw [← P.sub_inf, act_sub, act_sub, act_sub, ← P.sub_inf]
    exact P.sub_congr _ fun i => (F.send i).wireSb_inf _ _
  app_sup {X} p q := by
    change F.act (p ⊔ q : Sb (R.lim X)) = _ ⊔ _
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
    obtain ⟨q, rfl⟩ := P.sub_surjective (R.lim X) q
    rw [← P.sub_sup, act_sub, act_sub, act_sub, ← P.sub_sup]
    exact P.sub_congr _ fun i => (F.send i).wireSb_sup _ _
  app_map {X Y} f p := by
    change F.act ((R.lim.map f).push p) = (T.lim.map f).push (F.act p)
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim X) p
    rw [map_def, map_def, ← P.sub_push, act_sub, act_sub, ← P.sub_push]
    exact P.sub_congr _ fun i => (F.send i).wireSb_map_push f _
  app_pre {X Y} f p := by
    change F.act ((R.lim.map f).pull p) = (T.lim.map f).pull (F.act p)
    obtain ⟨p, rfl⟩ := P.sub_surjective (R.lim Y) p
    rw [map_def, map_def, ← P.sub_pull, act_sub, act_sub, ← P.sub_pull]
    exact P.sub_congr _ fun i => (F.send i).wireSb_map_pull f _

theorem mapWire_map (X Y) (f : ∀ i, Mor (R.cell i X) (R.cell i Y)) :
    F.sendLim.mapWire (P.map (R.lim X) (R.lim Y) f) =
      P.map (T.lim X) (T.lim Y) (fun i => (F.send i).mapWire (f i)) := by
  apply T.lim.graphSb_le_graphSb.mp
  apply le_of_eq
  rw [← RawPP.Hom.wireSb_graph, ← sub_graphSb, ← sub_graphSb]
  change F.act _ = _
  rw [act_sub]
  exact P.sub_congr _ fun i => (F.send i).wireSb_graph _


variable [P.FiniteMass] [∀ i, Measured (C i)] {r : I → ℝ} {z : ℝ}
  (hP : P.Transfers (fun i => len (C i)) (len P.cat))
  (hr : Tendsto r U.f (𝓝 z))
  (send : ∀ i, (R.cell i).pp.Hom (T.cell i).pp)
  (hs : ∀ i {X : A} (p : Sb (R.cell i X)),
    (len _).sb ((send i).wireSb p) = (len _).sb p * r i)

include hP hr hs

theorem len_formula (X) (p : ∀ i, Sb (R.cell i X)) :
    (len _).sb (P.sub (T.lim X) (fun i => (send i).wireSb (p i))) =
      (len _).sb (P.sub (R.lim X) p) * z :=
  tendsto_nhds_unique (hP.sb ..) (((hP.sb (R.lim X) p).mul hr).congr fun _ => (hs ..).symm)

def ofLen : R.Shift T where
  send := send
  well X p q e := by
    apply le_antisymm
    · rw [← inf_eq_left, ← P.sub_inf]
      apply (len_faithful _).sb_eq (P.sub_mono _ fun _ => inf_le_left)
      rw [← P.sub_congr _ (fun i => (send i).wireSb_inf (p i) (q i)),
        len_formula hP hr send hs, len_formula hP hr send hs, P.sub_inf, e, inf_idem]
    · rw [← inf_eq_left, ← P.sub_inf]
      apply (len_faithful _).sb_eq (P.sub_mono _ fun _ => inf_le_left)
      rw [← P.sub_congr _ (fun i => (send i).wireSb_inf (q i) (p i)),
        len_formula hP hr send hs, len_formula hP hr send hs, P.sub_inf, e, inf_idem]

end Shift
end RawFam

variable [P.FiniteMass] [∀ i, Measured (C i)]
section
variable {A A' D : Ac.{0}} [Abel D] {F G : AF A D}

def restrictHom (e : AF A' A) (f : F.pp.Hom G.pp) :
    (e.seq F).pp.Hom (e.seq G).pp where
  app {X} := f.app (X := e X)
  app_top := f.app_top
  app_bot := f.app_bot
  app_inf := f.app_inf
  app_sup := f.app_sup
  app_map a := f.app_map (e.map a)
  app_pre a := f.app_pre (e.map a)

omit [Serre.Available] in
theorem restrictHom_arrow (e : AF A' A) (f : F.pp.Hom G.pp)
    (X Y : A') (a : Mor (F (e X)) (F (e Y))) :
    (restrictHom e f).mapWire a = f.mapWire a := by
  apply (e.seq G).graphSb_le_graphSb.mp
  apply le_of_eq
  rw [← RawPP.Hom.wireSb_graph]
  exact f.wireSb_graph_seq e ..

end

variable {N : I → Ac.{0}} [∀ i, Tensor (N i)]

structure Batch (M : ∀ i, SpoolData (N i)) where
  F (i) : AF (N i) (C i)
  ten (i) : TensorPP (F i).pp.toRawPP
  transfers : P.Transfers (fun i => len (C i)) (len P.cat)
  len_cyl (i) {X : N i} (Y) (p : Sb (F i X)) :
    (len _).sb ((ten i).cylSb Y p) = (len _).sb p * (M i).mass Y
  ok (X : U.spool M) : P.ok (fun i => F i (U.spoolEval M i X))

namespace Batch

variable {P} {M : ∀ i, SpoolData (N i)} (B : P.Batch M)

@[instance_reducible]
def raw : P.RawFam (U.spool M) where
  cell i := (U.spoolEval M i).toAF.seq (B.F i)
  ok := B.ok

abbrev eval : AF (U.spool M) P.cat := B.raw.lim

@[instance_reducible]
def pushFam (Y : U.spool M) : P.RawFam (U.spool M) where
  cell i := (tRight Y).seq (B.raw.cell i)
  ok _ := B.ok _

variable (X Y Z : U.spool M)

theorem eval_map (f : Mor X Y) :
    B.eval.map f = P.map (B.eval X) (B.eval Y)
      (fun i => (B.F i).map ((U.spoolEval M i).map f)) := rfl

/-- Shorter notation for cells. -/
@[instance_reducible]
def spot (i) : C i := B.F i (U.spoolEval M i X)

def cylRaw (i) : (B.raw.cell i).pp.Hom ((B.pushFam Y).cell i).pp :=
  restrictHom _ ((B.ten i).cylWireHom (U.spoolEval M i Y))

def cylShift : B.raw.Shift (B.pushFam Y) :=
  .ofLen B.transfers (U.tendsto_spoolMass M Y) (B.cylRaw Y)
    (fun i {X} => B.len_cyl i (X := U.spoolEval M i X) (U.spoolEval M i Y))

def cyl {X} (p : Sb (B.eval X)) : Sb (B.eval (X ⊗ₒ Y)) :=
  (B.cylShift Y).act p

theorem cyl_sub (p : ∀ i, Sb (B.spot X i)) :
    B.cyl Y (P.sub (B.eval X) p) = P.sub (B.eval (X ⊗ₒ Y))
      (fun i => (B.ten i).cylSb (U.spoolEval M i Y) (p i)) :=
  (B.cylShift Y).act_sub X p

def echo : TensorPP B.eval.pp.toRawPP where
  cyl Y {_} := B.cyl Y
  cyl_top Y := (B.cylShift Y).sendLim.app_top
  cyl_bot Y := (B.cylShift Y).sendLim.app_bot
  cyl_sup Y := (B.cylShift Y).sendLim.app_sup
  cyl_inf Y := (B.cylShift Y).sendLim.app_inf
  cyl_map Y := (B.cylShift Y).sendLim.app_map
  cyl_pre Y := (B.cylShift Y).sendLim.app_pre
  cyl_nat {X Y Z} f p := by
    obtain ⟨p, rfl⟩ := P.sub_surjective (B.eval X) p
    change (B.eval.map (X ◁ₐ f)).push _ ≤ _
    rw [cyl_sub, cyl_sub, eval_map, ← P.sub_push]
    exact P.sub_mono _ fun i => (B.ten i).cyl_nat ((U.spoolEval M i).map f) (p i)
  cyl_assoc {X} p Y Z := by
    obtain ⟨p, rfl⟩ := P.sub_surjective (B.eval X) p
    change (B.eval.map (tAssoc X Y Z).hom).push _ = _
    rw [cyl_sub, cyl_sub, cyl_sub, eval_map, ← P.sub_push]
    exact P.sub_congr _ fun i => (B.ten i).cyl_assoc (p i)
      (U.spoolEval M i Y) (U.spoolEval M i Z)
  cyl_unit {X} p := by
    obtain ⟨p, rfl⟩ := P.sub_surjective (B.eval X) p
    change (B.eval.map (tRUnit X).hom).push _ = _
    rw [cyl_sub, eval_map, ← P.sub_push]
    exact P.sub_congr _ fun i => (B.ten i).cyl_unit (p i)

theorem cylSb_sub (p : ∀ i, Sb (B.spot X i)) :
    B.echo.cylSb Y (P.sub (B.eval X) p) = P.sub (B.eval (X ⊗ₒ Y))
      (fun i => (B.ten i).cylSb (U.spoolEval M i Y) (p i)) :=
  B.cyl_sub ..

theorem echo_len (p : Sb (B.eval X)) :
    (len _).sb (B.echo.cylSb Y p) = (len _).sb p * (U.spoolMass M).mass Y := by
  obtain ⟨p, rfl⟩ := P.sub_surjective _ p
  rw [cylSb_sub]
  exact RawFam.Shift.len_formula B.transfers (U.tendsto_spoolMass M Y) (B.cylRaw Y)
    (fun i {X} => B.len_cyl i (X := U.spoolEval M i X) (U.spoolEval M i Y)) X p

theorem wr_map (f : ∀ i, Mor (B.spot X i) (B.spot Y i)) :
    B.echo.active.wr (P.map (B.eval X) (B.eval Y) f) Z =
      P.map (B.eval (X ⊗ₒ Z)) (B.eval (Y ⊗ₒ Z))
        (fun i => (B.ten i).active.wr (f i) (U.spoolEval M i Z)) := by
  refine ((B.cylShift Z).mapWire_map X Y f).trans ?_
  refine P.map_congr _ _ fun i => ?_
  exact restrictHom_arrow _ _ X Y (f i)

theorem wl_map (f : ∀ i, Mor (B.spot Y i) (B.spot Z i)) :
    B.echo.active.wl X (P.map (B.eval Y) (B.eval Z) f) =
      P.map (B.eval (X ⊗ₒ Y)) (B.eval (X ⊗ₒ Z))
        (fun i => (B.ten i).active.wl (U.spoolEval M i X) (f i)) := by
  rw [Active.wl, wr_map, eval_map, eval_map, ← P.map_seq, ← P.map_seq]
  rfl

def Fractions : Prop :=
  ∀ (X Y : U.spool M) (f : Mor (B.eval X) (B.eval Y)),
    ∃ (p : ∀ i, Mor (B.spot X i) (B.spot X i))
      (g : ∀ i, Mor (B.spot X i) (B.spot Y i)),
      (P.map (B.eval X) (B.eval X) p).IsIso ∧
      P.map (B.eval X) (B.eval X) p ≫ₐ f = P.map (B.eval X) (B.eval Y) g

end Batch
end OAI.NumberTheory.Langlands.ULPlan
