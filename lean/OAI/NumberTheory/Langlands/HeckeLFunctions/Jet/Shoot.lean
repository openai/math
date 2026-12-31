module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock.Fee
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Orbit
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Exhibit
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Stock.Turn
import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Move
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Physical jet projections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac
open ED ArithmeticIntersections Arith Scope
variable [Division]
  {C : Ac.{0}} [Tensor C] {U S : Scope C}
  {k : Type} [Field k] [Algebra K0 k] {k₀ : Scalars C k}
  {R R₁ R₂ : Arith} {P : U.Paint R} {P₁ : S.Paint R₁} {P₂ : S.Paint R₂}
  {d : ℕ} {X Y H K : C} {m : ℝ}

namespace Stock

variable {ι ι' : Type} [Fintype ι] [Fintype ι'] {B : Type} [CommRing B] [Algebra k B]

def shape (s : Stock P H) (c : Device P X ι) : Shape U H X ι :=
  fun W => s.image (c.A W) (c.g.e W).hom

variable {s : Stock P H} {c : Device P X ι}
    (l : s.Law m) (w : c.Wired)
    {L : U.sys.Loader U.sys H} (ld : s.Loaded L)
    {q : Key k₀ B U X}

include l w

include ld in
omit [Algebra K0 k] in
theorem guides [R.Coherent] (live : q.Live P) :
    Guides L c q (s.shape c) := by
  intro W V b
  exact l.fee ld (w W) (c.g.e W).hom_monic (w V)
    ((w W).seq ((live b).seq (w V).inv)) (live b)
    (by rw [Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]; rfl)

theorem west {c' : Device P (X ⊗ₒ Y) (ι ⊕ ι')} (w' : c'.Wired)
    (p : c.LeftSplit c') (W V) :
    s.shape c' (W.sum V) = U.sys.ten.cyl12 Y (s.shape c W) := by
  obtain ⟨i,h⟩ := p W V
  have o := image_turn l (w W) (w' _) i (.refl _) (by erw [P.scope.F.map_aid, Mor.seq_aid]; exact h)
  simpa [shape] using o

theorem east {c' : Device P (Y ⊗ₒ X) (ι' ⊕ ι)} (w' : c'.Wired)
    (p : c.RightSplit c') (V W) :
    s.shape c' (Width.sum W V) = transverse Y (s.shape c V) := by
  obtain ⟨i,h⟩ := p W V
  apply image_turn l (w V) (w' _) (i.trans (tBraid ..)) (tBraid Y X)
  have br : R.gen.map (tBraid (P.F Y) (c.A V)).hom = (tBraid _ _).hom := by
    have b := R.genT.braid (P.F Y) (c.A V)
    erw [Mor.aid_seq, Mor.seq_aid] at b
    exact b
  rw [h, Mor.seq_assoc, Mor.seq_assoc, P.scope.F.braid, IsoA.trans_hom, AF.map_seq, br, Mor.seq_assoc]
  erw [← Mor.seq_assoc _ (tBraid _ _).hom, tBraid_nat, Mor.seq_assoc (tBraid _ _).hom]
  rfl

variable {F : AF R.B C} (r : s.Reader F)

def Reader.ev (r : s.Reader F) (c : Device P X ι) (W) :=
  r.read (A := c.A W) (s.expose (c.A W) (c.g.e W).hom)

include ld in
theorem Reader.natural {p : Framed k ι B} (b : c.Mounts q p) {W V}
    (f : Division.Arrow W V) :
    U.i.map (F.map (c.A.map f)) ≫ₐ r.ev c V = r.ev c W ≫ₐ L.arr (q.op (p.eval f)) := by
  have a : P.arr (q.op (p.eval f)) = _ := (b.reads f).symm
  unfold Gauge.op at a
  refine (r.arrow l ld (w W) (w V) ?_ _ ?_).symm
  · rw [a]
    exact (w W).inv.seq ((Bundle.rat_map (c.A W) (c.A V) (R.obj.map (c.A.map f))).seq (w V))
  · rw [a, IsoA.hom_inv_seq]
    rfl

end Stock

omit [Division] in
theorem beam_arr (j : U.Shift S) (f : U.A X Y) : beam (j.arr f) = j.cut (beam f) := by
  unfold beam
  simp only [← Mor.push_top]
  exact (j.push f ⊤ |>.trans (by unfold Shift.cut; rw [j.e.app_top]; rfl)).symm

namespace Orbit

variable {x : Port P P₁} {y : Port P P₂} (a : Orbit x m H) (b : Orbit y m K)

theorem exhibits [R.Coherent] [R₁.Coherent] (h : Calm P₂ x.j)
    {F : AF R.B C} (r : a.u.Reader F) (k₀ : Scalars C k) :
    Exhibits k₀ F x m a.M b.M a.v.shape where
  mass := a.far.mass
  guides _ _ w live := Stock.guides a.far w a.there live
  strip := by
    intro _ _ _ d X q p c D g w
    let v W := x.j.arr (r.ev c W)
    have nat {W V} (f : Division.Arrow W V) :
        S.i.map (F.map (c.A.map f)) ≫ₐ v V = v W ≫ₐ a.M.arr (x.j.arr (q.op (p.eval f))) := by
      unfold v
      rw [a.arrow, ← x.j.arr_map, ← x.j.arr_seq, ← x.j.arr_seq, r.natural a.law w a.here g]
    have e (W) : beam (v W) = x.j.cut (a.u.shape c W) := by
      rw [beam_arr]
      exact congrArg x.j.cut (r.beam _)
    have beam' (W) : a.v.shape (c.move x.m) W = beam (v W) := by
      rw [e]
      exact Stock.image_join a.law a.far a.link (w W) (w.move x.m c W)
    let u : StillEval a.M b.M (q.shift x.j) p (c.A.post F) D :=
      ⟨v, fun _ _ _ _ => nat, fun _ => a.still b h _, fun W _ => by rw [e]; exact b.calm h _⟩
    refine ⟨u, ?_, ?_, ?_⟩
    · have loss (W) : dark (v W) = R.capacity (-m) (R.obj (c.A W)) := by
        have t := dark_eq (v W)
        rw [e, Shift.cut, x.j.e.rk_app, Stock.shape, a.law.rank (w W) (c.g.e W).hom_monic,
          ← x.j.e.mass_eq, r.mass] at t
        rw [← add_sub_assoc, sub_eq_iff_eq_add, add_comm _ (R.capacity 0 _)] at t
        exact add_left_cancel t
      exact fun n => loss _
    · intro Y c' w' s W _ V
      rw [Stock.west a.far (w.move x.m c) w' s W V, beam']
    · intro Y c' w' s V _ W
      rw [Stock.east a.far (w.move x.m c) w' s V W, beam']

end Orbit

def LitPort (x : Port P P₁) (F : AF R.B C) : Prop :=
  ∀ m : ℕ, 0 < m →
    ∃ (H : C) (s : Stock P H) (t : Stock P₁ H),
      s.Law m ∧ t.Law m ∧ Nonempty (s.Reader F) ∧ s.Joins t x.j x.m

omit [Division] in
theorem LitPort.orbit {x : Port P P₁} {F : AF R.B C} (a : LitPort x F)
    (op : OpenShutter P) (op₁ : OpenShutter P₁) {m : ℕ} (h : 0 < m) :
    ∃ (H : C) (u : Orbit x m H), Nonempty (u.u.Reader F) := by
  obtain ⟨H,s,t,l,g,r,k⟩ := a m h
  obtain ⟨u,rfl⟩ := Orbit.create op op₁ l g (x := x) k
  exact ⟨_,u,r⟩

theorem presentsPair [R.Coherent] [R₁.Coherent] [R₂.Coherent] {x : Port P P₁} {y : Port P P₂}
    (op : OpenShutter P) (op₁ : OpenShutter P₁) (op₂ : OpenShutter P₂)
    (r : Orbit.Range x y) {F : AF R.B C} (a : LitPort x F) (b : LitPort y F)
    (k₀ : Scalars C k) : PresentsPair k₀ F x y := by
  intro m h
  obtain ⟨_,u,⟨f⟩⟩ := a.orbit op op₁ h
  obtain ⟨_,v,⟨g⟩⟩ := b.orbit op op₂ h
  exact ⟨_,_,_,_,_,_, u.commute v r, u.exhibits v r.west f _, v.exhibits u r.east g _⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
