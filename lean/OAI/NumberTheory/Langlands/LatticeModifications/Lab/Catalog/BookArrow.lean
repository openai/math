module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Quotes
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.BUP.Send
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.InPrint
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Comparison

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG CategoryTheory Limits _root_.Filter Topology


variable {I J ι κ : Type} {U : UFrame I} {V : UFrame J}
  {L : Lab ι} {M : Lab κ} {d e : ℕ}

namespace Catalog

open Langlands

variable (B : Catalog U L)

/-- Phase boundedness for pressing. -/
def Band (x : ∀ i, (B.C i).Obj) : Prop :=
  ∃ a b, ∀ᶠ i in U.f, (B.basePrice i).Ioc a b (x i)

variable (D : Catalog V M)

/-- Quote transport criterion, Venue to Book. -/
structure Roll (A : Venue L) (f : ∀ j, A.C ⟶ D.C j)
    (z : ι → ℂ) (w : κ → ℂ) (s : ℝ) : Prop where
  pos : 0 < s
  fare (x : A.C.Obj) : Tendsto (fun j => D.bid w j ((f j).obj x)) V.f
    (𝓝 (s • A.P.fare z x))

/-- Quote transport criterion for pointwise arrows. -/
structure Send (r : J → I) (f : ∀ j, B.C (r j) ⟶ D.C j)
    (z : ι → ℂ) (w : κ → ℂ) (s : ℝ) : Prop where
  pos : 0 < s
  fare (x : ∀ i, (B.C i).Obj) {p} :
    Tendsto (fun i => B.bid z i (x i)) U.f (𝓝 p) →
      Tendsto (fun j => D.bid w j ((f j).obj (x (r j)))) V.f (𝓝 (s • p))

def RollBand (A : Venue L) (f : ∀ j, A.C ⟶ D.C j) : Prop :=
  ∀ x, D.Band (fun j => (f j).obj x)

def SendBand (r : J → I) (f : ∀ j, B.C (r j) ⟶ D.C j) : Prop :=
  ∀ x, B.Band x → D.Band (fun j => (f j).obj (x (r j)))

variable {B D} {P : Press B.C} {Q : Press D.C}
  {z : ι → ℂ} {w : κ → ℂ} {s : ℝ}

theorem bid_iso (B : Catalog U L) (z) {i : I} {x y} (iso : x ≅ y) :
    B.bid z i x = B.bid z i y := congrArg (B.scale i • ·) ((B.A i).P.fare_iso _ iso)

namespace InPrint

variable (h : B.InPrint d P)
include h

theorem band {x} (b : P.Bulk x) : B.Band x := ((h.accepts.bulk x).mp b).band

theorem of_band [Price.InitialAPI] (hz : z ∈ L.tube) {x} (b : B.Band x)
    {p} (t : Tendsto (fun i => B.bid z i (x i)) U.f (𝓝 p)) : P.Bulk x := by
  obtain ⟨c,a⟩ := exists_gt p.m
  exact (h.bulk hz).mpr ⟨b, c, t.fare_m.eventually (ge_mem_nhds a)⟩

variable [BookLaw]

theorem exec_fare {X : DGCat.{0}} {f : ∀ i, X ⟶ B.C i} {F : X ⟶ (B.K P).cat}
    (hz : z ∈ L.ctube) (e : (B.K P).Exec f F) (x : X.Obj) :
    Tendsto (fun i => B.bid z i ((f i).obj x)) U.f
      (𝓝 ((B.print P).P.fare z (F.obj x))) := by
  obtain ⟨g,t,rfl⟩ := e
  have i := DMap.objComp g (B.K P).promote x ≪≫ DMap.objMk (B.K P).q _
  rw [(B.print P).P.fare_iso z i]
  refine (h.fare hz (g.obj x)).congr fun i => ?_
  rw [← t]
  exact B.bid_iso z (DMap.objComp g _ x ≪≫ ((B.K P).eval i).hArr.app _).symm

end InPrint

theorem InPrint.via_fare [BookLaw] (k : D.InPrint e Q) {r : J → I}
    {f : ∀ j, B.C (r j) ⟶ D.C j} {F}
    (hw : w ∈ M.ctube) (v : (B.K P).Via (D.K Q) r f F) (x : (B.K P).pre.Obj) :
    Tendsto (fun j => D.bid w j ((f j).obj (x.1 (r j)))) V.f
      (𝓝 ((D.print Q).P.fare w (F.obj ((B.K P).ob x)))) := by
  rw [← (D.print Q).P.fare_iso w (DMap.objComp (B.K P).promote F x ≪≫
    F.h.mapIso (DMap.objMk (B.K P).q x))]
  exact (k.exec_fare hw v x).congr fun j => D.bid_iso w
    (DMap.objComp _ (f j) x ≪≫ (f j).h.mapIso (((B.K P).eval (r j)).hArr.app x))

namespace Roll

variable {A : Venue L} {f : ∀ j, A.C ⟶ D.C j}
  (u : D.Roll A f z w s)
include u

theorem bulk [Price.InitialAPI] (k : D.InPrint e Q) (hw : w ∈ M.tube)
    (b : D.RollBand A f) (x) : Q.Bulk (fun j => (f j).obj x) :=
  k.of_band hw (b x) (u.fare x)

theorem exec [Price.InitialAPI] (k : D.InPrint e Q) (hw : w ∈ M.tube)
    (b : D.RollBand A f) : (D.K Q).Exec f ((D.K Q).roll f) :=
  (D.K Q).exec_roll f (u.bulk k hw b)

theorem quotes [BookLaw] (k : D.InPrint e Q) (hw : w ∈ M.ctube)
    {F} (v : (D.K Q).Exec f F) :
    A.P.Quotes (D.print Q).P F.obj z w s :=
  ⟨u.pos, fun x => tendsto_nhds_unique (k.exec_fare hw v x) (u.fare x)⟩

end Roll

namespace Send

variable [BookLaw] {r : J → I} {f : ∀ j, B.C (r j) ⟶ D.C j}
  (u : B.Send D r f z w s) (h : B.InPrint d P) (k : D.InPrint e Q)
  (hz : z ∈ L.ctube)
include u h k hz

theorem quotes (hw : w ∈ M.ctube) {F} (v : (B.K P).Via (D.K Q) r f F) :
    (B.print P).P.Quotes (D.print Q).P F.obj z w s := by
  refine ⟨u.pos, fun X => ?_⟩
  obtain ⟨x,⟨i⟩⟩ := h.valid.exists_rep X

  rw [← (B.print P).P.fare_iso z i, ← (D.print Q).P.fare_iso w (F.h.mapIso i)]
  exact tendsto_nhds_unique (k.via_fare hw v x) (u.fare _ (h.fare hz x))

variable [Price.InitialAPI] (hw : w ∈ M.tube)
include hw

theorem admits (b : B.SendBand D r f) : (B.K P).Admits (D.K Q) r f := by
  have bulk (x) (a : P.Bulk x) : Q.Bulk (fun j => (f j).obj (x (r j))) :=
    k.of_band hw (b x (h.band a)) (u.fare _ (h.fare hz ⟨x,a⟩))
  refine ⟨bulk, fun x a n => (k.neg hw (bulk x a)).mpr ?_⟩
  have t := h.fare hz ⟨x,a⟩
  have e := tendsto_nhds_unique t.fare_m (h.toNeg hz a n)
  have g := (u.fare _ t).fare_m
  rw [Fare.smul_m, e, mul_zero] at g
  exact g

theorem via (b : B.SendBand D r f) :
    (B.K P).Via (D.K Q) r f ((B.K P).send (D.K Q) r f) :=
  (u.admits h k hz hw b).via h.valid k.valid

end Send

section
variable {A : Venue L} {f : ∀ j, A.C ⟶ D.C j}

theorem Roll.of_quotes (pos : 0 < s) {t : J → ℝ}
    (lim : Tendsto (fun j => D.scale j * t j) V.f (𝓝 s))
    (q : ∀ᶠ j in V.f, A.P.Quotes (D.A j).P (f j).obj z (D.path j w) (t j)) :
    D.Roll A f z w s := by
  refine ⟨pos, fun x => (lim.smul tendsto_const_nhds).congr' ?_⟩
  filter_upwards [q] with j g
  exact (mul_smul ..).trans (congrArg _ (g.fare x).symm)

theorem RollBand.of_sends {P : Price A.C.triCat} {c : ℝ}
    (a : ∀ᶠ j in V.f, P.Sends (D.basePrice j) (f j).h c) :
    D.RollBand A f := by
  obtain ⟨d,b⟩ := exists_gt c
  intro x
  obtain ⟨p,q,h,l⟩ := P.bounded x
  exact ⟨p-d, q+d, a.mono fun _ m => ⟨(m.strict b).high h,(m.strict b).low l⟩⟩
end

variable {r : J → I} {f : ∀ j, B.C (r j) ⟶ D.C j}

theorem Send.of_bid (p : Tendsto r V.f U.f) (pos : 0 < s) {u : J → ℝ}
    (lim : Tendsto u V.f (𝓝 s))
    (a : ∀ᶠ j in V.f, ∀ x, D.bid w j ((f j).obj x) = u j • B.bid z (r j) x) :
    B.Send D r f z w s :=
  ⟨pos, fun _ _ t => (lim.smul (t.comp p)).congr' (a.mono fun _ g => (g _).symm)⟩

theorem Send.of_quotes (p : Tendsto r V.f U.f) (pos : 0 < s) {u t : J → ℝ}
    (lim : Tendsto u V.f (𝓝 s))
    (scale : ∀ᶠ j in V.f, D.scale j * t j = u j * B.scale (r j))
    (q : ∀ᶠ j in V.f, (B.A (r j)).P.Quotes (D.A j).P (f j).obj
      (B.path (r j) z) (D.path j w) (t j)) :
    B.Send D r f z w s := by
  apply Send.of_bid p pos lim
  filter_upwards [scale,q] with j a b x
  unfold bid
  rw [b.fare, ← mul_smul, a, mul_smul]

theorem SendBand.of_sends (p : Tendsto r V.f U.f) {c : ℝ}
    (a : ∀ᶠ j in V.f, (B.basePrice (r j)).Sends (D.basePrice j) (f j).h c) :
    B.SendBand D r f := by
  obtain ⟨d,b⟩ := exists_gt c
  rintro x ⟨l,t,h⟩
  exact ⟨l-d,t+d,(a.and (p.eventually h)).mono fun _ ⟨m,y⟩ =>
    ⟨(m.strict b).high y.1,(m.strict b).low y.2⟩⟩

end Catalog
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
