module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.ToastGlaze
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Socket
import OAI.NumberTheory.Langlands.AG.ECy.ClipPush

/-!
# Degree of a crossing
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]
  [Crossing R.p R.k R.n R.E]

abbrev punch (r : S.Rattle) : Op (pb.snd r.flow r.wells) :=
  r.token.base (pb.isPullback ..)

/-- Arena calculation: integrate the mixture of width polarizations on both
flags against the simultaneous specialization correspondences. -/
def Recipe.calorie (b : Recipe r) (ws : List r.Mix) : ℝ :=
  RA.area S.arenaOrient (RA.integral r.punch (ws.map b.top).prod)

variable [ChartChow R.k]

def Plate (r : S.Rattle) : Prop :=
  PerfectQP S.arena ∧ PerfectQP r.pool ∧
    DimLE r.pool S.dim ∧ PQPProper (pb.snd r.flow r.wells) ∧
  ∀ (b : Recipe r) {l m : ℕ} [NeZero l] (k : S.Fits m l), Cup.port (r.rod k).gd = ⊤ →
  ∀ (y : ECy (r.basin k) (S.rawDim l)),
  (∀ [Good (S.atlas l)], ECy.eval (𝟙 _) y =
    r.token.act (pb.isPullback ..) ((S.atlasOp l).eval (ptClass _))) →
  ∀ ws : List r.Mix, ws.length = S.dim →
    (S.rawDegree l).cup.app (r.rod k).gd (pb.snd ..) (ws.map (b.cream k)) y =
      b.calorie ws

class ToastAPI (r : S.Rattle) : Prop where
  plate : Plate r
  sockets : ∀ᶠ l in Filter.atTop, S.Socket l
  ration {l l' m : ℕ} [NeZero l] {k : S.Fits m l}
    {A : Ordnance S} {M : Model (Layer.plain S 1) A.T}
    {B : Ordnance r.dst} {p : r.Roll A M B l l'}
    {e : r.Hot → EStamp M.gd} {k' : r.dst.Fits m l'}
    (w : p.Wake e k k') : Roll.Lens w → S.Socket l → Roll.Ration w

namespace Roll.Wake
variable [ToastAPI r] [Nonempty r.Hot] {A : Ordnance S} {B : Ordnance r.dst}
  {f : r.Flame A} {l l' m : ℕ} [NeZero l] {k : S.Fits m l}
  {p : r.Roll A f.M B l l'} {k' : r.dst.Fits m l'}
  {O : Layer S} {T : Trait S} {N : Model O T}

variable [ECyAPI R.k] [ChartDimAPI R.k]

lemma dinner (w : p.Wake f.stamp k k') (socket : S.Socket l)
    (fair : p.Fair f) (lens : Lens w)
    (b : Recipe r) (a : N.Map p.spool) (ha : a.layer.e = 1) (hn : N.skiff.Valid)
    {D : Setting R} (read : Reading D O) {ν} (bal : D.Balanced ν)
    (ws : List r.Mix) (len : ws.length = S.dim) :
    (read.rate ν).cup.app N.special.gd N.special.map
        (ws.map fun i => EPicR.pull (a.trans p.back).special.gdMap (f.glaze i)) N.surge =
      ν 1 * b.calorie ws := by
  obtain ⟨-,-,dy,st,port,y,hy,t⟩ := ToastAPI.ration w lens socket
  have eq := t a ha hn read bal (ws.map (b.cream k)) (by rw [List.length_map,len])
    Set.univ Set.univ (fun _ _ _ => Iff.rfl)
  have fct : (linePull (w.traceMap a)) ∘ b.cream k =
      fun i => EPicR.pull (a.trans p.back).special.gdMap (f.glaze i) := by
    funext i
    rw [traceMap,Function.comp_apply,linePull_trans,w.glaze b fair,← linePull_trans,
      ← a.special.gd_trans]
    rfl
  have stop : ECy.clip Set.univ N.surge = N.surge :=
    ECy.clip_univ hn.fertile.stage.charted hn.fertile.spdim _
  rw [stop,ECy.clip_univ st.charted dy,List.map_map,fct,
    ToastAPI.plate.2.2.2.2 b k port y hy ws len] at eq
  exact eq

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Wake
