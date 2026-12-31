module

import OAI.NumberTheory.Langlands.AG.RealCoeff
import OAI.NumberTheory.Langlands.AG.PicEquivalence
import OAI.NumberTheory.Langlands.AG.EQCDescent

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cask
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PorticoShift

/-!
# On a high cell passing through a header:
the two prices are exactly horizontal on a common port.

Use any fair roll, and shift to the higher cell
(always available via `On.spool`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

namespace Shape.Rattle

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  {A : Ordnance S} {B : Ordnance r.dst} {m n : ℕ}

set_option backward.isDefEq.respectTransparency.types false in
lemma Roll.Fair.horizon {f : r.Flame A} {p : r.Roll A f.M B m n}
    (h : p.Fair f) (e : (1 : ℕ∞) ≤ n) (w) :
    EPicR.pull p.berth (EPicR.pull p.back.special.gdMap (f.price (w ∘ r.perm))) =
    EPicR.pull p.right (EPicR.pull (r.dst.forgetMap e) (r.dst.widthPrice w)) := by
  let Y := B.trivial (Layer.plain r.dst n)
  refine (h.seam _).trans ?_
  have ww : (w ∘ r.perm) ∘ r.perm.symm = w :=
    funext fun i => congrArg w (r.perm.apply_symm_apply i)
  rw [ww, Y.farm.hrz_eq e, Y.farm.special.pull_low]
  exact (EPicR.pull_comp p.arch.spMap Y.special.baseMap (EPicR.pull (r.dst.forgetMap e) _)).symm


namespace Roll

variable {f : r.Flame A} {O : Layer S} {X : A.Cell O}
  (p : r.Roll A f.M B m n) {V : Space R.k} {v : V ⟶ X.M.space}
  (σ : Portico.Shift X.M v p.spool p.src)

lemma across (z : EPicR p.spool.special.gd) :
    EPicR.pull (X.M.special.gd.restrictMap (X.M.gate v))
      (EPicR.pull σ.map.special.gdMap z) =
      EPicR.pull σ.spMap (EPicR.pull p.berth z) := by
  rw [← EPicR.pull_comp, ← EPicR.pull_comp]; rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma across_left (e : (1 : ℕ∞) ≤ m) (w) :
    EPicR.pull (X.M.special.gd.restrictMap (X.M.gate v)) (X.farm.hrz w) =
    EPicR.pull σ.spMap
      (EPicR.pull p.left (EPicR.pull (S.forgetMap e) (S.widthPrice w))) := by
  change EPicR.pull _ (X.M.special.hrz w) = _
  rw [← σ.map.special.pull_hrz e, p.across σ, p.spool.special.hrz_eq e,
    p.spool.special.pull_low]
  rw [left, EPicR.pull_comp]
  rfl

lemma across_right (e : (1 : ℕ∞) ≤ n) (hf : p.Fair f)
    (ok : f.Ok) (hx : f.On X) (b : A.Body) (w) :
    EPicR.pull (X.M.special.gd.restrictMap (X.M.gate v))
      (f.right X hx (w ∘ r.perm)) =
    EPicR.pull σ.spMap
      (EPicR.pull p.right (EPicR.pull (r.dst.forgetMap e) (r.dst.widthPrice w))) := by
  rw [← Hdr.Seam.right (a := p.back) ok.valid.toValid b hx rfl σ.map σ.unit,
    p.across σ, hf.horizon e]

include σ in
lemma across_surj : ZarSurj (X.M.gate v) := (p.arch.pre σ).gate_surj

lemma through (hx : f.On X) (hi : m ≤ O.level) :
    ∃ (V : Space R.k) (v : V ⟶ X.M.space),
      Nonempty (Portico.Shift X.M v p.spool p.src) := by
  obtain ⟨a,e,h⟩ := hx.spool p.one_le hi
  exact ⟨_,_,.intro (Portico.shiftPB p.src p.arch.cover a (by rw [e]; rfl) h)⟩

end Roll
end Shape.Rattle

namespace Portico

variable {R : Roster} {S : Shape R} {T : Trait S} {O P : Layer S}
  {X : Model O T} {M : Model P T} {U V : Space R.k} {src : U ⟶ M.space}
  {v : V ⟶ X.space}

lemma Shift.square_sp (σ : Shift X v M src)
    (sq : IsPullback v σ.via σ.map.map src) :
    IsPullback (X.gate v) σ.sp σ.map.special.map (M.gate src) := by
  refine IsPullback.of_bot ?_ σ.gate_comm.symm (pb.isPullback M.spIncl src)
  rw [σ.sp_comm, σ.map.comm]
  exact (pb.isPullback X.spIncl v).paste_vert sq

lemma square_sp_shiftPB (hs : M.param.ZarNear src)
    (m : X.Map M) (hm : m.layer.e = 1) (he : X.act.Equivariant M.act m.map) :
    IsPullback (X.gate _) (shiftPB src hs m hm he).sp m.special.map (M.gate src) :=
  Shift.square_sp (shiftPB src hs m hm he) (pb.isPullback ..)

end Portico

namespace Shape.Rattle

open RealCoeff in
private lemma boot {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Bijective f) :
    Function.Injective (map f) := by
  let e : A ≃+ B := AddEquiv.ofBijective f hf
  let g := e.symm.toAddMonoidHom
  have t : (map g).comp (map f) = LinearMap.id :=
    RealCoeff.ext (fun x => by
      rw [LinearMap.comp_apply,map_of,map_of]
      exact congrArg _ (e.symm_apply_apply x))
  have : Function.LeftInverse (map g) (map f) :=
    fun x => DFunLike.congr_fun t x
  exact this.injective

/-- Polarization identities over the gate determine prices uniquely. -/
lemma restrict_detects {k : Type} [Field k] {X Y : Space k} {f : Y ⟶ X}
    (hf : ZarSurj f) (G : GD X) :
    Function.Injective (EPicR.pull (G.restrictMap f)) := by
  have := (G.ff_restrict f).pull_isEquivalence hf.fpqc
  exact boot _ (EPic.pull_bijective (G.restrictMap f))

end Shape.Rattle

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
