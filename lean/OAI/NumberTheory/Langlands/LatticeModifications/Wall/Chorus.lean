module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Recast

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WellBell
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieFine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Neck
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.AG.GD.TileAPI
public import OAI.NumberTheory.Langlands.AG.DimAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Piano
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Vibrato
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Still
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ripples

/-!
# Preparing a pitch

Working on a sufficiently high plain layer, start from a plaid of
widths. As the layer is gilded the width classes admit a common lace.
Use it to prepare a neck (including a model holding the etching).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R} {O P : Layer S} {T U : Trait S}
variable (p : S.Plaid)

namespace Special
variable (Y : Special O)

lemma colored {w} (pos : (1:ℕ∞) ≤ O.level) (h : S.Swatch w) :
    RealCoeff.Rational (Y.hrz w) := by
  have c (i) : Till.Cash (S.signed w i) := by
    rcases i with ⟨i,j|j⟩
    · exact (h.2 _).neg
    exact h.2 _
  rw [Y.hrz_signed_formula pos]
  apply Finset.sum_induction _ _ (fun _ _ => RealCoeff.Rational.add) RealCoeff.rational_zero
  intro i _
  obtain ⟨q,e⟩ := c i
  rw [← e,Rat.cast_smul_eq_qsmul]
  exact (RealCoeff.rational_of _).smul q

def toLand : Map (.refl _) Y O.land :=
  ⟨Y.map,rfl,Y.equivariant⟩
lemma laced [ChartDimAPI R.k] [LandAPI S] [GD.TileAPI R.k] (h : O.Valid) (g : O.Gilded) :
    ∃ (n : ℕ) (l : Lace Y.gd p.B (Fin (n+1))), l.Valid ∧
      ∀ b, l.horiz b = Y.hrz b.val := by
  have pos : (1:ℕ∞) ≤ O.level := by exact_mod_cast g.pos
  have base : O.land.gd.TileBase := ⟨h.habit.chart_sp,fun sq c =>
    ((LandAPI.fresh O.land.act).base sq c).1.reduced⟩
  have tile (b : p.B) : O.land.gd.Tile (O.land.hrz b.val) := by
    have clr := p.good _ b.property
    exact g.tiled.tile base (colored _ pos clr) (g.price clr.1)
  obtain ⟨n,l,v,e⟩ := Ripples.lace base g.tiled tile
  exact ⟨n,_,v.pull Y.toLand.gdMap,fun b =>
    (congrArg _ (congrFun e b)).trans (Y.toLand.pull_hrz pos _)⟩

end Special

variable {p} {I : Type} {M : Model O T}
variable {w : Neck M p.B I}
variable {Q : Layer S} {V : Trait S} {N : Model P U} {L : Model Q V}

def Neck.Echo (w : Neck M p.B I) (N : Model P U) : Prop :=
  ∃ (f : N.Map M) (u : f.layer.e = 1),
    Farm.Paint w.toBean (f.probe u) (fun b => N.farm.hrz b.val)

lemma Model.Map.dress (f : N.Map M) (pos : 0 < O.level) x :
    f.coat (M.farm.hrz x) = N.farm.hrz x :=
  f.special.pull_hrz (by exact_mod_cast pos) x

lemma Neck.Echo.pull (h : w.Echo N)
    (pos : 0 < P.level) {f : L.Map N} {u} (hpay : f.Porous u) :
    w.Echo L := by
  obtain ⟨g,v,a⟩ := h
  have j : (f.trans g).layer.e = 1 := by
    change f.layer.e * g.layer.e = _
    rw [u,v,mul_one]
  have b := a.transfer hpay
  simp only [f.dress pos] at b
  exact ⟨_,j,b⟩

lemma Neck.Echo.up {A : Ordnance S} {X Y : A.Rig} (e : A.Epoch)
    (k : A.Klavier) (f : X.Arrow Y) (h : w.Echo X.M) : w.Echo Y.M :=
  h.pull (e.armed.high.trans X.high) (f.porous k)
variable {W : Founts S} {r : Reservoir} {a : Aperture S}

lemma chorus [NeckAPI S] [LandAPI S] [BodyAPI R] [CrownAPI S]
    [ChartDimAPI R.k] [GD.TileAPI R.k]
    (vw : W.Valid) (A : Ordnance S) (p : S.Plaid) :
    ∃ (d : ℕ), 0 < d ∧
      ∃ (M N : Model (.plain S d) A.T) (n : ℕ) (w : Neck M p.B (Fin (n+1))), ∃ l,
        w.Valid l W ∧ N.Nice ∧ N.Loose A.N ∧ w.Echo N := by
  obtain ⟨d,b,g⟩ :=
    ((A.tendsto_withFloor.eventually (BodyAPI.body S)).and
      (CrownAPI.eventually_gilded (S := S))).exists
  let O := Layer.plain S d
  have v : O.Valid := NeckAPI.plain d
  let M := b.basic ⟨v,le_rfl⟩
  obtain ⟨n,l,h,e⟩ := Special.laced p M.M.special v (g v le_rfl)
  have pos : 0 < O.level := b.high
  obtain ⟨w,v,N,nice,loose,f,u,-,-,j⟩ :=
    NeckAPI.weave vw M.nice M.loose pos (b.day M) h
  have dr (b) : f.coat (l.horiz b) = N.farm.hrz b.val := by
    rw [e]
    exact f.dress pos _
  simp only [dr] at j
  exact ⟨d,pos,M.M,N,n,w,l,v,nice,loose,f,u,j⟩

structure Reservoir.Chorus (r : Reservoir) (a : Aperture S) (W : Founts S) : Prop where
  valid : W.Valid
  strain ⦃A : Ordnance S⦄ : A.Tuned → ∀ ⦃ν e⦄, r.accept (A := A) ν e →
    ∀ ⦃μ⦄, Setting.Trace.Amounts ν μ →
      (∀ V ∈ A.D.plaques.large, 0 ≤ μ V) ∧
      (∀ X, (e.seed X).Detailed) ∧
      (∃ p : A.Birch, p.Sells e μ a ∧ p.Source a W)

lemma Reservoir.Chorus.pitch [LinearOrder I] {l}
    (c : r.Chorus a W)
    (h : w.Valid l W)
    (call : ∀ (A : Ordnance S), A.Epoch → ∃ X : A.Rig, w.Echo X.M) :
    r.Pitchy p w.toBean w.coast a w.boost where
  law := h.inspects.toLaw
  dim := h.dim
  apart := h.apart
  pos := h.pos
  strain := by
    intro A t ν e a μ m
    obtain ⟨nn,det,b,s,d⟩ := c.strain t a m
    have k := Ordnance.of_policy e.armed.policy
    refine ⟨b,s,d.mirrors,nn,det,k,?_⟩
    intro v
    have := e.armed.atTop_many
    obtain ⟨X,j⟩ := call A e
    obtain ⟨Y,⟨i⟩,ping,tells,loud⟩ :=
      ((eventually_ge_atTop X).and (h.speaker d)).exists
    obtain ⟨f,u,p⟩ := j.up e k i
    exact ⟨Y,_,ping,(fun pos _ => p.etch k pos),tells,loud f u⟩

lemma Model.Map.porous {N : Model P T} (f : N.Map M)
    (eq : N.act.Equivariant M.act f.map) (u) : f.Porous u := by
  let a := f.farmMap eq
  intro d h
  refine ⟨VDivR.pull a.gdMap a.away d,h.map _,?_,fun y =>
    VDivR.eval_pull y.A y.hx a.gdMap a.away d⟩
  change EPicR.pull _ (VDivR.cls (VDivR.pull _ _ d)) =
    EPicR.pull a.special.gdMap (EPicR.pull _ _)
  rw [VDivR.cls_pull, ← EPicR.pull_comp, ← EPicR.pull_comp]
  exact DFunLike.congr_fun (pull_eq_of_arr a.comm.symm a.comm_arr.symm) _

lemma Neck.Echo.rise [ScreenAPI R] {A : Ordnance S} {l : ℕ} (pos : 0 < l)
    {N : Model (.plain S l) A.T} (e : A.Epoch) (pol : N.Polarized) (lo : N.Loose A.N)
    (h : w.Echo N) :
    ∃ X : A.Rig, w.Echo X.M := by
  obtain ⟨Z,-⟩ := e.armed.upper_many (Empty.elim)
  obtain ⟨X,-,high⟩ := e.armed.above_screen (U := Z.screen) Z.nice.layer l
  obtain ⟨Y,f,e,eq⟩ := e.body.rise (Layer.forgetPlain _ high) N rfl X.cell.holds pol lo
  have u : f.layer.e = 1 := by rw [e]; rfl
  exact ⟨Y.rig X.r,h.pull pos (f.porous eq u)⟩

lemma pivot [Crewed.RecastAPI S] (A : Ordnance S) :
    ∃ B : Ordnance S, ∀ (d) (M : Model (.plain S d) B.T), 0 < d →
      M.Nice → M.Loose B.N →
      ∀ C : Ordnance S, ∃ N : Model (.plain S d) C.T,
        N.Polarized ∧ N.Loose C.N ∧
        ∃ (f : N.Map M) (u : f.layer.e = 1), f.Porous u := by
  refine ⟨{A with T := 0, N := fun _ => some 1}, ?_⟩
  intro d M _ h l C
  obtain ⟨N,n,p,⟨r⟩⟩ := Model.Nice.recast h l C.T C.N
  refine ⟨N,n.toPolarized,p,⟨_,r.iso.hom,r.over,r.special,r.sp⟩,rfl,?_⟩
  intro x a
  exact ⟨_,r.ok.rational a,r.cl x,fun y => r.eval _ _ _ _ _⟩

namespace Reservoir
variable [NeckAPI S]
lemma Chorus.ties (c : r.Chorus a W) : r.Ties a := by
  intro A t ν e acc μ m
  obtain ⟨nn,det,p,b,s⟩ := c.strain t acc m
  exact ⟨p,Ordnance.vibrato c.valid t b s det nn⟩

variable [LandAPI S] [BodyAPI R] [CrownAPI S] [Crewed.RecastAPI S]
  [ChartDimAPI R.k] [GD.TileAPI R.k] [ScreenAPI R]

lemma Chorus.shines (c : r.Chorus a W) (A : Ordnance S) {U}
    (compact : IsCompact U) (widths : ∀ w ∈ U, S.ValidWidth w) :
    ∃ d : Depot S, d.Valid ∧ r.Shines a d U := by
  obtain ⟨B,P⟩ := pivot A
  obtain ⟨p,paint⟩ := Shape.Plaid.choose compact widths
  obtain ⟨d,pos,M,L,n,w,_,h,k,j,echo⟩ := chorus c.valid B p
  apply (c.pitch h ?_).shines compact widths paint
  intro C e
  obtain ⟨_,p,l,_,_,u⟩ := P d L pos k j C
  exact (echo.pull pos u).rise pos e p l

theorem choir (build : (∃ A : Ordnance S, A.Tuned) →
    ∃ (a : Aperture S) (W : Founts S), r.Chorus a W) :
    ∃ a : Aperture S, r.Ties a ∧
      ∀ ⦃U : Set (S.Panel → ℝ)⦄, IsCompact U → (∀ w ∈ U, S.ValidWidth w) →
        ∃ d : Depot S, d.Valid ∧ r.Shines a d U := by
  by_cases h : ∃ A : Ordnance S, A.Tuned
  · obtain ⟨a,W,c⟩ := build h
    exact ⟨a,c.ties, fun _ => c.shines h.choose⟩
  · let d : Depot S := ⟨0,Fin.elim0,1,0⟩
    have v : d.Valid := ⟨fun {i} => Fin.elim0 i,one_pos,le_rfl⟩
    exact ⟨⟨_, fun _ => one_pos⟩,fun A t => (h ⟨A,t⟩).elim,
      fun _ _ _ => ⟨_,v,fun A t => (h ⟨A,t⟩).elim⟩⟩

end Reservoir
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
