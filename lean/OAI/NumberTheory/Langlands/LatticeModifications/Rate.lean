module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.TipData.Mode
public import OAI.NumberTheory.Langlands.LatticeModifications.Pitched
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.ActualAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.RattleRel
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc
import OAI.NumberTheory.Langlands.LatticeModifications.HueFull
import OAI.NumberTheory.Langlands.BallField

/-!
# Voltage shifts under adjacent exchange

`d.rate` measures the **raw** change on a block: `K` is the
cleared comparison, from the leg *brought forward* to its new
realization. Clearing divides out in `rate`: replacing the shrink
matrix by the diagonal transport divides it by γ if x is not down.
Thus the rate is the valuation of the comparison determinant over
the untilt field when the tags are distinct. On the other leg,
still comparing from old to new, use `-d.swap.rate`.

Compare with `d.offset`, the low-block shift corrected by a central
normalization instead.

We identify both shifts with piecewise-linear formulas in spacing
and dye valuations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Exchange _root_.OAI.NumberTheory.Langlands.Witt
section
open Fintype (card)

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "O" => unitBall K
local notation "A" => WittVector p (unitBall K)
local notation "V(" t ")" => -Real.log ‖t‖

namespace Exchange.Square

def rate (d : Square n E A) (x y : Step n E) (γ α : Tag p K) (e : E) (hi : Bool) : ℝ :=
  (V(Untilt.eval α.primitive (y.block e hi (d.K x γ.α)).det)) -
    (V(Untilt.eval α.primitive γ.α)) *
      ((if x.down then 0 else card (y.BlockIdx e hi) : ℕ) : ℝ)

end Exchange.Square

namespace TipData
variable (a : TipData n E)

def rightClear (e : E) (hi : Bool) : ℕ :=
  if a.x.down then 0 else card (a.y.BlockIdx e hi)

def leftClear (e : E) (hi : Bool) : ℕ :=
  if a.y.down then card (a.x.BlockIdx e hi) else 0

def rightTax : ℝ :=
  (card (a.x.BlockIdx a.y.factor true) : ℝ) / n * card (a.y.BlockIdx a.y.factor false)

def leftTax : ℝ :=
  (1 - (card (a.y.BlockIdx a.x.factor true) : ℝ) / n) *
    card (a.x.BlockIdx a.x.factor false)

local notation "ink" => Mode.dye (a := a)

structure Quotes (d : Square n E A) (γ α : Tag p K) (t u v : O) : Prop where
  rightRate (e hi) : d.rate a.x a.y γ α e hi =
    (V(ink (.right e hi) t u v)) - (V(t)) * a.rightClear e hi
  leftRate (e hi) : -d.swap.rate a.y a.x α γ e hi =
    (V(ink (.left e hi) t u v)) - (V(t)) * a.leftClear e hi
  rightOffset : d.offset a.x a.y γ α =
    (V(ink (.right a.y.factor false) t u v)) - (V(t)) * a.rightTax
  leftOffset : -d.swap.offset a.y a.x α γ =
    (V(ink (.left a.x.factor false) t u v)) - (V(t)) * a.leftTax

variable {a}

private lemma norm_bead {T : Tile p O} (good : T.Good)
    {d : Square n E A} {u v : O}
    (h : d.Valid a.x a.y T.γ T.α)
    (chart : Chart a.x a.y T d.g u v)
    (m : a.Mode) (τ : Tag p K) (tag : m.pick T.γ T.α = τ.α) :
    ‖Untilt.eval τ.primitive (m.bead d T.γ T.α)‖ = ‖m.dye T.t u v‖ := by
  obtain ⟨z,hz⟩ := m.exists_hue good h chart
  obtain ⟨e,unit⟩ := hz.special (Untilt.eval τ.primitive) (by rw [tag, Untilt.eval_self])
  rw [e, norm_mul, unitBall.isUnit_iff.mp unit, mul_one, Untilt.norm_eval_teichmuller]

private lemma norm_gap {x y : A} {t : O} {gap : A}
    (unit : IsUnit gap) (eq : x - y = WittVector.teichmuller p t * gap)
    (τ : Tag p K) (tag : y = τ.α) : ‖Untilt.eval τ.primitive x‖ = ‖t‖ := by
  rw [sub_eq_iff_eq_add.mp eq, map_add, map_mul, tag, Untilt.eval_self, add_zero, norm_mul,
    unitBall.isUnit_iff.mp (unit.map (Untilt.eval τ.primitive)), mul_one, Untilt.norm_eval_teichmuller]

private lemma val_pair {x y t : ℝ} {N : ℕ} (nz : t ≠ 0) (eq : x*y = t^N) :
    -Real.log x = (-Real.log t) * N - (-Real.log y) := by
  obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp (eq ▸ pow_ne_zero N nz : x*y ≠ 0)
  have e := Real.log_mul nx ny
  rw [eq, Real.log_pow] at e
  rw [eq_sub_iff_add_eq, ← neg_add, ← e]; ring

lemma quotes (a : TipData n E) {T : Tile p O} {u v : O}
    {γ α : Tag p K} {d : Square n E A}
    (good : T.Good) (hγ : T.γ = γ.α) (hα : T.α = α.α)
    (valid : d.Valid a.x a.y γ.α α.α) (chart : Chart a.x a.y T d.g u v) :
    a.Quotes d γ α T.t u v := by
  have h : d.Valid a.x a.y T.γ T.α := by rwa [hγ, hα]
  have e : T.γ - T.α = WittVector.teichmuller p T.t * (T.ea - T.eg) := by
    unfold Tile.γ Tile.α; ring
  have rgap := norm_gap good.unit e α hα
  have lgap := norm_gap good.unit.neg (by rw [mul_neg, ← e, neg_sub] : T.α - _ = _)
    γ hγ
  have r (f hi) : ‖Untilt.eval α.primitive
      (a.y.block f hi (d.K a.x T.γ)).det‖ = ‖(Mode.dye (a := a) (.right f hi) T.t u v)‖ :=
    norm_bead good h chart (.right f hi) α hα
  have l (f hi) : (V(Untilt.eval γ.primitive (a.x.block f hi (d.swap.K a.y T.α)).det)) =
      (V(T.t)) * card (a.x.BlockIdx f hi) - (V(Mode.dye (a := a) (.left f hi) T.t u v)) := by
    apply val_pair (norm_ne_zero_iff.mpr good.reg_t.ne_zero)
    have bead : ‖Untilt.eval γ.primitive
        (a.x.block f hi (d.swap.K' a.y T.α)).det‖ = ‖Mode.dye (a := a) (.left f hi) T.t u v‖ :=
      norm_bead good h chart (.left f hi) γ hγ
    rw [← bead, ← norm_mul, h.swap.det_pair good.reg_α good.reg_γ _
      (by rw [hγ, Untilt.eval_self]), norm_pow, lgap]
  constructor
  · intro f hi; rw [Square.rate, ← hγ, rgap, r]; rfl
  · intro f hi
    rw [Square.rate, ← hα, lgap, l, leftClear]
    split <;> rw [Nat.cast_zero, mul_zero] <;> ring
  · rw [Square.offset, ← hγ, rgap, r, rightTax, mul_div_assoc, mul_assoc]
  · rw [Square.offset, ← hα, lgap, l, leftTax, mul_div_assoc, mul_assoc]; ring

end TipData

end

namespace Wall.Shape.Rattle

open CategoryTheory AG JetRing

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {F : FieldOver R.toGround} {q : S.inputs F.ring}
  {x : S.atlas ⊤ F.ring} {y : r.dst.atlas ⊤ F.ring}
  {C : Scene S F} {i : R.I} {a : TipData R.n R.E} (h : (r.tip i).info = some a)

open _root_.WittVector (constantCoeff)

private lemma coeff_unjet :
    WittVector.constantCoeff.comp (R.unjet F.ring) =
      (core.proj R.p F.ring).hom.toRingHom.comp (residue (by simp)) := by
  apply RingHom.ext; intro z
  obtain ⟨w,rfl⟩ := of_surjective z
  rw [RingHom.comp_apply,RingHom.comp_apply,Ground.unjet_of,residue_of]
  exact WittVector.map_coeff ..

lemma pitched_actual_tile (hc : C.At (Scene.qVal q)) {t : R.Coord F.ring} (hp : r.Pitched h q t) :
    ∃ T : Tile R.p (unitBall F.K), T.t = core.proj R.p _ t ∧ T.Good ∧
      T.γ = (C.tag (r.left h)).α ∧ T.α = (C.tag (r.right h)).α := by
  let π : R.Coord F.ring →+* unitBall F.K := (core.proj R.p F.ring).hom.toRingHom
  have bij : Function.Bijective π :=
    ((CategoryTheory.forget (CommAlgCat R.k)).mapIso
      (asIso (core.proj R.p F.ring))).toEquiv.bijective
  have reg : IsRegular (π t) := by
    have : Nontrivial (R.Coord F.ring) := bij.2.nontrivial
    exact isRegular_iff_ne_zero.mpr
      (fun e => hp.reg.ne_zero (bij.1 (e.trans (map_zero π).symm)))
  obtain ⟨T,et,good,l,d⟩ := (hp.map π reg).tile R.p
  exact ⟨T,et,good,l.trans (hc _).symm,d.trans (hc _).symm⟩

lemma Joins.quotes (j : r.Joins q x y) (hc : C.At (Scene.qVal q))
    {t u v : R.Coord F.ring} (hp : r.Pitched h q t)
    (mul : t = u * v) (span : r.coreIdeal h (by simp) t x = Ideal.span {u}) :
    a.Quotes ((r.square h x y).map (R.unjet F.ring))
      (C.tag (r.left h)) (C.tag (r.right h))
      (core.proj R.p _ t) (core.proj R.p _ u) (core.proj R.p _ v) := by
  let π : R.Coord F.ring →+* unitBall F.K := (core.proj R.p F.ring).hom.toRingHom
  obtain ⟨T,et,good,l,d⟩ := pitched_actual_tile h hc hp
  change T.t = π t at et
  change a.Quotes _ _ _ (π t) (π u) (π v)
  rw [← et]
  apply a.quotes good l d
  · have tag (b) : (C.tag b).α = R.unjet F.ring (S.tags ⊤ q b) :=
      ((C.clutch hc).unjet b.1 b.2).symm
    rw [tag,tag]
    exact (j.valid h).map _
  constructor
  · rw [et,mul,map_mul]
  · have E : (r.coreIdeal h (by simp) t x).map π = Ideal.span {π u} := by
      rw [span,Ideal.map_span,Set.image_singleton]
    rw [et,← E,coreIdeal,map_center]
    apply congrArg (center a.x a.y (π t))
    exact congrArg (fun φ => Gauge.map φ (r.hotG h x)) coeff_unjet

lemma pitched_separates (hc : C.At (Scene.qVal q)) {t : R.Coord F.ring} (hp : r.Pitched h q t) :
    Separates (C.tag (r.left h)) (C.tag (r.right h)) (core.proj R.p _ t) := by
  obtain ⟨T,et,good,l,d⟩ := pitched_actual_tile h hc hp
  rw [← et]
  apply Separates.symm
  rw [separates_eval_iff,← l]
  refine ⟨good.reg_t.ne_zero, Eq.ge ?_⟩
  exact TipData.norm_gap good.unit (by unfold Tile.γ Tile.α; ring) _ d

lemma open_of_pitched (hc : C.At (Scene.qVal q))
    (hp : ∀ i a (h : (r.tip i).info = some a), ∃ t, r.Pitched h q t) :
    r.Open C :=
  fun i a h => (pitched_separates h hc (hp i a h).choose_spec).not_assoc

end Wall.Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications
