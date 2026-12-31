module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Camp.CampWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Fleet.BroadcastStep
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.RailSheet

/-!
# Adaptive box induction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build


section
open Filter Topology UL

variable {I : Type} {A : I → Ground} {B C : ℝ × I → Ground} {u : Ultrafilter I}

theorem Rail.chord (R : Rail A B C) (t) (x y z : Row A)
    (h : ∀ r n, Approx u (y.shelf r n) (fun j => blend t (x.shelf r n j) (z.shelf r n j))) :
    Chord (nest u) t (R.cat x) (R.cat y) (R.cat z) := by
  have a := R.approx y (.move (.mix t) x z) h
  rw [R.cat_move] at a
  exact (obs_base ..).change a.1 a.2

end

namespace Camp

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D} {m : ℕ} (F : Family D) (T : Tape E B)
  [Fintype B.I]

def rail (C : Camp B m) :
    Rail (fun j => F.field (C.w j)) (fun j => F.field (grid (B := B) (m := m) j.1))
      (fun j => F.field (C.extend j)) where
  age r := (gauze B m r).age
  mono r := (gauze B m r).mono
  nonneg r := (gauze B m r).nonneg
  n r := (gauze B m r).n
  stair j := (C.joint F j).stair (gauze B m j.1)
  size _ := rfl

theorem stepActive (b : Broker F E) (a : Fleet.TrueMean T)
    (i : Fin B.n) (C : Camp B i.val) (ih : C.Active F T) : C.succ.Active F T := by
  obtain ⟨o,h⟩ := ih
  obtain ⟨S⟩ := h.intrinsic (C.ready F T b) a
  let R := C.rail F
  have sheets (s) : Nonempty (Sheet R (S.chart s) (T.price s i)) := by
    refine R.sheet (fun f hf => ?_)
    obtain ⟨x,k⟩ := Fleet.price T (C.fleet F T) (o s) s i le_rfl hf
    exact ⟨x,k.names (S.read s)⟩
  let H := fun s => (sheets s).some
  refine ⟨_,h.next (i := i) S (G := C.succ.fleet F T) (C.succ.rate F T)
    (fun s => (H s).q) (fun s => (H s).twine) ?_ ?_⟩
  · let x s := (H s).row (T.price s i) 0
    refine R.chord T.t (x .l) (x .m) (x .r) (fun r n => ?_)
    have p s : Shape (T.price s i) (T.price s i) :=
      ⟨.price,fun _ => (T.rep.positive i).le.trans (T.range _ _ _).1⟩
    exact S.across i le_rfl (-R.age r n) (fun s => (x s).shelf r n)
      (fun s => (H s).ref (p s) r n)
  · intro s t ht
    have t0 : 0 ≤ t := (T.rep.positive i).le.trans ht.1
    exact ⟨C.wire F T t t0,C.det F T (i := i) t t0,(H s).charge t t0⟩

theorem active (b : Broker F E) (a : Fleet.TrueMean T) (m) (hm : m ≤ B.n) :
    ∃ C : Camp B m, C.Active F T := by
  induction m with
  | zero => exact zero F T
  | succ m ih =>
    obtain ⟨C,h⟩ := ih (Nat.le_of_succ_le hm)
    exact ⟨_,stepActive F T b a ⟨m,hm⟩ C h⟩

theorem comparison (b : Broker F E) (a : Fleet.TrueMean T) :
    MaxConvex B.mean.expect B.mean.expect B.mean.expect T.t
      (B.Obs (T.price .l) (T.price .m) (T.price .r) B.n) := by
  obtain ⟨C,o,h⟩ := active F T b a _ le_rfl
  obtain ⟨S⟩ := h.intrinsic (C.ready F T b) a
  exact S.comparison le_rfl

end Camp
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
