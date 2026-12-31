module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Shadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.HomeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.CarryAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Air
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Cut
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.StraightSquare
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Glint

/-!
# Producing full shadows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal

open _root_.CategoryTheory
open AG Ordnance Lab WT Lamp Mint

variable {R : Roster} {S : Shape R}

lemma invariant {G : Ground} (F : FieldOver G)
    {X : Space G.k} {H : GD X} {t : Parameter H}
    {d e : ℝ} (hd : 0 < d) (he : 0 < e)
    (x : X F.ring) (hx : t.val x ≠ 0) :
    d • VDivR.eval (F.valEnv hd) x hx = e • VDivR.eval (F.valEnv he) x hx := by
  apply RealCoeff.ext
  intro l
  erw [LinearMap.smul_apply, LinearMap.smul_apply, VDivR.eval_of, VDivR.eval_of]
  induction l with
  | _ L =>
    change d * VLine.height (F.valEnv hd) x hx L = e * VLine.height (F.valEnv he) x hx L
    unfold VLine.height
    -- same coefficient, valuation scaling only
    suffices ∀ z : F.K, d * (F.valEnv hd).val z = e * (F.valEnv he).val z from this _
    intro z
    change d * (-Real.log ‖z‖ / d) = e * (-Real.log ‖z‖ / e)
    rw [mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ he.ne']

variable {A B : Ordnance S} {σ τ : Type}

lemma view [ScanAPI R] [PlateauAPI R] [BlinkLaw R]
    (body : B.Body) {e : ℕ+} {r : Reed S} (v : r.Valid)
    {X : (A.usingLabels B.D).Cell r.layer} {Y : B.Cell r.layer}
    (g : Gem e X Y) (p : Scan B.D r)
    {y : B.Call} (hx : (earlier A e y).Available) (hy : y.Available)
    (D) :
    Y.view p y (g.fee D) = X.view p (earlier A e y) D := by
  obtain ⟨b⟩ := body.blink v hy Y p
  let c : X.Blink p (earlier A e y) :=
    { x := g.m.map.app b.x
      y := g.m.special.map.app b.y
      t := (g.param _).trans (congrArg (· ^ _) b.param)
      data := (g.base _).trans b.data
      red := by
        erw [← Space.comp_app g.m.special.map, g.m.comm, Space.comp_app,
          ← g.m.map.naturality]
        exact congrArg _ b.red
      pick := by
        rw [← Space.comp_app, g.over]
        exact b.pick }
  rw [b.view hy,c.view hx,LinearMap.smul_apply]
  refine Eq.trans (congrArg ((-Real.log ‖y.t‖) • ·)
    (g.eval (y.F.valEnv hy.scale) b.x (b.touch hy).hx (c.touch hx).hx D)) ?_
  exact LinearMap.congr_fun (invariant y.F hy.scale hx.scale c.x (c.touch hx).hx) D

variable [Finite σ] [ReelBase R]
variable [Subsingleton R.I] [HomeAPI R]

section

variable {e : ℕ+} {d : Dial S σ} {w : Dial S τ}
  {f : (σ → ℚ) →ₗ[ℚ] (τ → ℚ)}
  {a : ℕ} {q : Eon} {h : q.Valid S a} {i : R.I}
  {α : Type} [Finite α]
variable {X : (A.usingLabels B.D).Cell (h.layer i α)}
  {Y : B.Cell (h.layer i α)}

local notation "P" => homePost (A.usingLabels B.D) d h i α
local notation "Q" => homePost B w h i α

lemma covers (body : B.Body) (inc : d.Includes w f)
    (g : Gem e X Y) : Covers d w f g := by
  have hor (z) : ((Q).q Y).L (rx f z) =
      EPicR.pull g.transplant.map (((P).q X).L z) := by
    change Y.farm.hrz (w.width (rx f z)) = _
    rw [inc.equals]
    exact (g.m.special.pull_hrz (body.pos Y) _).symm
  have o : g.transplant.OK := g.ok
  refine ⟨?_, fun _ => inc.lit, ?_, ?_⟩
  · exact Counter.Map.good_transplant (body.day Y).sees (fun _ => inc.nonneg) o rfl hor
  · let tr : ((P).q X).M.Transplant ((Q).q Y).M := g.transplant
    refine straight_square (t := tr) (u := Node.Map.refl _) inc.nonneg o hor ?_
    let t := g.m.special.equivariant
    have k : Together (t.map.trans X.M.special.gdMap) Y.M.special.gdMap :=
      (t.together_trans X.M.special.equivariant).trans
        ((t.trans X.M.special.equivariant).together Y.M.special.equivariant g.over)
    exact k.post (h.reed i α).openDry_equivariant.map
  · intro v y hx hy D
    let := HomeAPI.scan (R := R)
    let := HomeAPI.plateau (R := R)
    let := HomeAPI.blink (R := R)
    exact view body (h.reed_valid ..) g (h.light i v) hx hy D

end

open Crewed

lemma full [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [AirAPI S] [ClimateAPI S] [DeltaAPI R.toGround] [RecastAPI S] [CarryAPI R.toGround] :
    Full S where
  toFaceted := faceted
  shadow {A B e σ τ _ _ d w f a q h i α _ X Y _ _} body valid inc g r := by
    have c := covers body inc g
    have sane := (HomeAPI.post body valid h Y.high i α).healthy Y
    have v := r.voucher.carry c.square c.good r.healthy sane
    rw [Node.Roof.pull_refl] at v
    exact ⟨⟨sane,_,v⟩, c, rfl⟩
  bare_fee g := g.bare_fee

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal
