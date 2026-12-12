module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Generators
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Transport
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.ConnectingMaps
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Marking.Pullbacks
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads

/-!
# Geometric systems

Construction of framed panels/rails, maps (pullback and connecting),
behavior in families. Uses/adapts this project throughout
(cf. IteratedPeriods decks etc.).
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Matrix Module
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems Cell OAI.NumberTheory.Transcendence.IteratedPeriods

namespace Score

variable (p : ℕ) [Fact p.Prime] {H : Hall}
    {n l : Type} [DecidableEq n] [Fintype n] [DecidableEq l] [Fintype l]
    {X : Cell (SchFT H.A)} {i : ℤ} (hX : Compatible X)
    (m : Marking H n X i)

section
variable [BettiMarkingLaws] [CohomologyFiberLaws]
include hX

lemma rail : ∃! R : HodgeSystem p H n, m.DefinesRail R := by
  obtain ⟨R,hR,u⟩ := BettiMarkingLaws.rod p (BettiMarkingLaws.solid hX) m
  choose M hM using fun s => (CohomologyFiberLaws.mhs (m.b s)).exists
  refine ⟨⟨R, M, fun s t => CohomologyFiberLaws.weight hX m s t (hM s) (hM t),
    fun s t e => (CohomologyFiberLaws.remark i e).mhs (hM s) (hM t) ⟨hR.shift s t e⟩⟩,
    ⟨hR,hM⟩, fun R' hR' => HodgeSystem.ext (u _ hR'.toDefinesArithmeticTransport)
      (funext fun s => (CohomologyFiberLaws.mhs _).unique (hR'.mhs s) (hM s))⟩

lemma panel (d : Basis n H.A (X.HN i)) : ∃! P : Panel p H n, m.DefinesPeriodFrame d P := by
  obtain ⟨R,hR,u⟩ := rail p hX m
  have k s := (hX.bundle i).period (m.b s) d
  choose P hP using fun s => (k s).exists
  refine ⟨⟨R,P,fun s t e => Units.ext ?_⟩, ⟨hR,hP⟩,
    fun P' hP' => Panel.ext (u _ hP'.toDefinesRail)
      (funext fun s => (k s).unique (hP'.period s) (hP s))⟩
  have h := (CohomologyFiberLaws.remark i e).period (hP s) (hP t) ⟨hR.shift s t e⟩ (Expresses.one _)
  simp only [Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _), mul_one] at h
  exact h

end

variable {p} {m}

-- As in MarkedSystems.Tether
public lemma rod_ext {R S : ArithmeticSystem p H n} (e : R.tr = S.tr) : R = S := by
  refine ArithmeticSystem.ext e ?_
  funext s t f
  have inj : Function.Injective (GeneralLinearGroup.map (n := n) (algebraMap ℚ ℚ_[p])) :=
    Units.map_injective (Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective)
  apply inj
  rw [← ArithmeticSystem.tr_dock, ← ArithmeticSystem.tr_dock, e]

section
variable [BettiMarkingLaws] [MetricVelocity.Rules]
  {J : Hall} {Y : Cell (SchFT J.A)} {k : Marking J n Y i}
  {f : Pass J H} {u : Cell.Along Y X (Sp.map f.ψ)}
  (hu : u.IsCart) (h : m.PullsTo k f u)

include hX hu h

lemma rail_pull {R : HodgeSystem p H n} (hR : m.DefinesRail R) :
    k.DefinesRail (R.pull f) := by
  refine ⟨?_,fun s => FitsMHS.pull (hR.mhs _) hu (f.seatOfEq (f.loc_lift s).symm) (h s)⟩
  obtain ⟨S,hS⟩ := (BettiMarkingLaws.rod p (BettiMarkingLaws.solid (hX.pull hu)) k).exists
  refine (rod_ext ?_ : S = (R.pull f).toArithmeticSystem) ▸ hS
  funext s t q
  rw [HodgeSystem.pull_toArithmeticSystem, ArithmeticSystem.pull_tr, ← hR.toDefinesArithmeticTransport.stroke_tr, ← hS.stroke_tr]
  exact MetricVelocity.Rules.pull _ _ p i hu _ _ (h s) (h t) q

lemma panel_pull [CohomologyFiberLaws] {d : Basis n H.A (X.HN i)} {P : Panel p H n}
    (hP : m.DefinesPeriodFrame d P) :
    ∃ d', k.DefinesPeriodFrame d' (P.pull f) ∧ ∀ j, u.pullN i (d j) = d' j := by
  have bc := (hX.bundle i).bc hu
  have hd j := (bc.basis_apply d j).symm
  exact ⟨_, ⟨rail_pull hX hu h hP.toDefinesRail,
    fun s => FitsPeriod.pull (hP.period _) hu (f.seatOfEq (f.loc_lift s).symm) (h s) hd⟩,
    hd⟩

omit hX hu h
lemma geo [CohomologyFiberLaws] {P : Panel p H n} (hP : P.Geo) (f : Pass J H) : (P.pull f).Geo := by
  obtain ⟨_,_,m,_,sx,hx⟩ := hP
  obtain ⟨_,u,sy,hu⟩ := sx.exists_pull (Sp.map f.ψ)
  obtain ⟨_,h⟩ := BettiMarkingLaws.pull m f u hu
  obtain ⟨_,hy,_⟩ := panel_pull sx.compatible hu h hx
  exact ⟨_,_,_,_,sy,hy⟩

end

variable {Y : Cell (SchFT H.A)} {j : ℤ}

local notation "pt" s:arg => H.seat (H.loc s)
abbrev BM (X Y : Cell (SchFT H.A)) (i j : ℤ) :=
  (s : H.Mark) → (R : Type) → [Ring R] → X.HB (pt s) R i →ₗ[R] Y.HB (pt s) R j

variable (p) in
def Leads (b : BM X Y i j) (g : X.HN i → Y.HN j) : Prop :=
  (∀ s, Keeps (H.eval s) (H.eval s) (b s ℚ) g) ∧
  ∃ (x : (s : H.Mark) → X.Leg (H.port (H.loc s)))
    (y : (s : H.Mark) → Y.Leg (H.port (H.loc s)))
    (u : (s : H.Mark) → ((x s).cell.etTower p i).Hom ((y s).cell.etTower p j)),
    (∀ s, Accord (x s) (y s) (b s) (u s)) ∧
    ∀ (rx : Etale.LisseCohomology X) (ry : Etale.LisseCohomology Y) s t q,
      (ry.transportTower p j (y s) (y t) q).comp (u s) = (u t).comp (rx.transportTower p i (x s) (x t) q)

section
variable [CohomologyFiberLaws] [ConnectingMapLaws] (p)

def base (f : X ⟶ Y) (s : H.Mark) : ShearRoutes f (H.port (H.loc s)) :=
  ⟨⟨_,_,X.isCart_bc _⟩, ⟨_,_,Y.isCart_bc _⟩, _, Along.comm_bc ..⟩

lemma map (i : ℤ) (f : Y ⟶ X) :
    Leads p (fun _ R _ => pullB _ R i f) (pullN i f) :=
  ⟨fun _ => CohomologyFiberLaws.map .., _, _, _,
    fun s => ConnectingMapLaws.pull_cmp p i (base f s),
    fun _ _ _ _ _ => ConnectingMapLaws.pull_ar ..⟩

lemma delta (f : X ⟶ Y) (e : i+1=j) :
    Leads p (fun _ R _ => δB _ R f e) (coneδ (Geo.N H.A) f e) :=
  ⟨fun _ => CohomologyFiberLaws.delta .., _, _, _,
    fun s => ConnectingMapLaws.connecting_cmp p e (base f s),
    fun _ _ _ _ _ => ConnectingMapLaws.connecting_ar ..⟩

end

variable {k : Marking H l Y j}
  {b : BM X Y i j} {g : X.HN i → Y.HN j}
  (h : Leads p b g)
include h

section
variable [BettiMarkingLaws]
  {R : HodgeSystem p H n} {S : HodgeSystem p H l}
  (hR : m.DefinesRail R) (hS : k.DefinesRail S)
include hR hS

open Deep in
lemma ar {β : H.Mark → Matrix l n ℚ} (hβ : ∀ s, Expresses (β s) (b s ℚ ∘ m.b s) (k.b s))
    (s t : H.Mark) (q) :
    (S.tr s t q).val * (β s).map (algebraMap ℚ ℚ_[p]) =
      (β t).map (algebraMap ℚ ℚ_[p]) * (R.tr s t q).val := by
  obtain ⟨x,y,u,cmp,e⟩ := h.2
  let r := hR.ready.transportTower p i (x s) (x t) q
  let w := hS.ready.transportTower p j (y s) (y t) q
  have er : Expresses (R.tr s t q).val (r.rat ∘ m.et p s (x s)) (m.et p t (x t)) := ⟨hR.tr s t q _ _⟩
  have ew : Expresses (S.tr s t q).val (w.rat ∘ k.et p s (y s)) (k.et p t (y t)) := ⟨hS.tr s t q _ _⟩
  have eu a : Expresses ((β a).map (algebraMap ℚ ℚ_[p]))
      ((u a).rat ∘ m.et p a (x a)) (k.et p a (y a)) :=
    ((hβ a).mapₛₗ ((y a).arrow.etLift p j (pt_idC _))).congr_left
      fun _ => ((cmp a).rational _).symm
  obtain ⟨v,hv,_⟩ := BettiMarkingLaws.basis p k t (y t)
  refine (er.map (u t).rat).square ew
    (((eu s).map w.rat).congr_left fun a => ?_)
    (eu t) (hv ▸ v.linearIndependent)
  have z := congrArg (fun f => f.rat (m.et p s (x s) a)) (e hR.ready hS.ready s t q)
  rw [ATower.Hom.comp_rat, ATower.Hom.comp_rat] at z
  exact z

lemma rail_map : ∃ f : HodgeSystem.Map R S, ∀ s, Expresses f.β (b s ℚ ∘ m.b s) (k.b s) := by
  let β s := (k.b s).toMatrix (b s ℚ ∘ m.b s)
  have hβ s : Expresses (β s) (b s ℚ ∘ m.b s) (k.b s) := Expresses.basis ..
  have eq s : β H.zero = β s := by
    let a : Path.Homotopic.Quotient H.zero s := .mk (PathConnectedSpace.somePath _ _)
    have z := ar h hR hS hβ _ _ (H.sail (a.map H.loc))
    rw [S.tr_sail, R.tr_sail, Units.val_one, Units.val_one, Matrix.one_mul, Matrix.mul_one] at z
    exact Matrix.map_injective (algebraMap ℚ ℚ_[p]).injective z
  have atZero s : Expresses (β H.zero) (b s ℚ ∘ m.b s) (k.b s) := by rw [eq s]; exact hβ s
  exact ⟨⟨_, ar h hR hS atZero,
    fun s => (h.1 s).mhs (hR.mhs s) (hS.mhs s) (atZero s)⟩, atZero⟩

end

lemma panel_map [BettiMarkingLaws] {d : Basis n H.A (X.HN i)} {d' : Basis l H.A (Y.HN j)}
    {R : Panel p H n} {S : Panel p H l}
    (hR : m.DefinesPeriodFrame d R) (hS : k.DefinesPeriodFrame d' S) :
    ∃ f : Panel.Map R S, Expresses f.dR (g ∘ d) d' ∧
      ∀ s, Expresses f.β (b s ℚ ∘ m.b s) (k.b s) := by
  obtain ⟨f,hf⟩ := rail_map h hR.toDefinesRail hS.toDefinesRail
  have e := Expresses.basis d' (g ∘ d)
  exact ⟨⟨f, _, fun s => (h.1 s).period (hR.period s) (hS.period s) (hf s) e⟩, e, hf⟩

end Score

public theorem MarkedGeneratorLaws.of_prerequisites [BettiMarkingLaws] [CohomologyFiberLaws] [MetricVelocity.Rules] [ConnectingMapLaws] : MarkedGeneratorLaws where
  rail p _ _ _ _ _ _ _ hX m := Score.rail p hX m
  panel p _ _ _ _ _ _ _ hX m := Score.panel p hX m
  rail_pull hX := Score.rail_pull hX
  panel_pull hX _ _ _ _ hu h := Score.panel_pull hX hu h
  geo := Score.geo
  rail_map _ _ _ _ _ _ hR hS f := Score.rail_map (Score.map _ _ f) hR hS
  panel_map _ _ _ _ _ _ _ _ hR hS f := Score.panel_map (Score.map _ _ f) hR hS
  rail_delta _ _ _ _ _ _ _ hR hS e := Score.rail_map (Score.delta _ _ e) hR hS
  panel_delta _ _ _ _ _ _ _ _ _ hR hS e := Score.panel_map (Score.delta _ _ e) hR hS

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
