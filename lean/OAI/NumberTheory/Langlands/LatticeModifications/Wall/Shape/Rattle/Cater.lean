module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.HingeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Plate

/-!
# Standard crossing polarization

For fidelity: on a Rig over Bonfire, the horizontal plus opposite price
**is** a combination of old and new chamber polarizations on the
simultaneous specialization correspondence, with degree computed there.
-/

@[expose] public section
noncomputable section
open CategoryTheory Filter
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
open AG Space GD

variable {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}

/-- Old plus new prices. Coefficients on second in **new order**. -/
def Hdr.taste (h : r.Hdr A) (X : A.Rig) (hx : h.On X.cell) (a : r.Mix) :
    EPicR X.cell.farm.special.gd :=
  X.cell.farm.hrz a.1 + h.right X.cell hx (a.2 ∘ r.perm)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [ChainOrientation R.p R.k R.n R.E] [Good (pt R.k)] [ChernAPI R.k]
  [ChartChow R.k] [Crossing R.p R.k R.n R.E]

namespace Roll


/-- Roll services every Rig of high enough level over this exchange header.
Its special cycle through the map `w.map` after the Rig→spool map `a`
is calibrated by Lens and Ration at the simultaneous specialization correspondence.
Moreover each mixture `taste` is precisely the pair of chamber polarizations via
these maps and both flags (`cream`); yield on this Rig computes the calorie
on arena incidence itself.
-/
structure Meal {B : Ordnance r.dst} (f : r.Flame A) {l l' m : ℕ} [NeZero l]
    (p : r.Roll A f.M B l l') (k : S.Fits m l) (k' : r.dst.Fits m l') : Prop where
  fair : p.Fair f
  wave : p.Wave f.stamp k k'
  lens (w : p.Wake f.stamp k k') : Lens w
  ration (w : p.Wake f.stamp k k') : Ration w
  skiff (X : A.Rig) : X.M.skiff.Valid
  serve (X : A.Rig) (hi : l ≤ X.O.level) (hx : f.On X.cell) :
    ∃ a : X.M.Map p.spool, a.layer.e = 1 ∧
      X.M.act.Equivariant p.spool.act a.map ∧ a.trans p.back = hx.map ∧
      ∀ (w : p.Wake f.stamp k k') (b : Recipe r) (i),
      linePull (w.traceMap a) (b.cream k i) = f.taste X hx i
  yield (X : A.Rig) (hi : l ≤ X.O.level) (hx : f.On X.cell) (b : Recipe r) (ws : List r.Mix)
      {ν} : A.D.Balanced ν → ws.length = S.dim →
    ((A.belt ν).crop X).yield (ws.map (f.taste X hx)) =
      ν 1 * b.calorie ws / S.dim.factorial

end Roll

class CateringAPI (r : S.Rattle) : Prop where
  toast : ToastAPI r
  recipe : S.RankOne → Nonempty (Recipe r)
  cater [Nonempty r.Hot] (rank : S.RankOne) :
    ∀ᶠ A in S.ordHigh, ∀ {o : r.Spark A} (b : r.Bonfire o)
      {B : Ordnance r.dst} {m l l' : ℕ} [NeZero l] (p : r.Roll A b.f.M B l l')
      (k : S.Fits m l) (k' : r.dst.Fits m l'),
      S.Socket l → p.Fair b.f → p.Meal b.f k k'


namespace Roll

variable [ToastAPI r] [Nonempty r.Hot] [WaveAPI R] [LensAPI R] [ECyAPI R.k] [ChartDimAPI R.k]

lemma meal {B : Ordnance r.dst} (f : r.Flame A) {l l' m : ℕ} [NeZero l]
    (p : r.Roll A f.M B l l') (k : S.Fits m l) (k' : r.dst.Fits m l')
    (sock : S.Socket l) (fg : A.Forge) (body : A.Body) (ok : f.Ok)
    (fair : p.Fair f) (vertical : ∀ z, (f.stamp z).Vertical f.M.param) :
    p.Meal f k k' := by
  have wave := fair.toLit.wave vertical k k'
  have lens := wave.lens fair.toLit
  have meal (X : A.Rig) (hi : l ≤ X.O.level) (hx : f.On X.cell) :
      ∃ a : X.M.Map p.spool, a.layer.e = 1 ∧
        X.M.act.Equivariant p.spool.act a.map ∧ a.trans p.back = hx.map := by
    obtain ⟨a,al,ea⟩ := hx.spool p.one_le hi
    have he : a.layer.e = 1 := by rw [al]; rfl
    refine ⟨a, he, ea, hx.map_uniq body ok.valid.toValid _ ?_⟩
    change a.layer.e * 1 = _
    rw [he,one_mul]
  refine ⟨fair,wave,lens,fun w => ToastAPI.ration w (lens w) sock,fg.skiff,?_,?_⟩
  · intro X hi hx
    obtain ⟨a, ha, ea, e⟩ := meal X hi hx
    refine ⟨a,ha,ea,e,?_⟩
    intro w b i
    rw [Wake.traceMap,linePull_trans,w.glaze b fair,← linePull_trans, ← a.special.gd_trans]
    change EPicR.pull (a.trans p.back).special.gdMap _ = _
    rw [e]
    exact Hdr.glaze_cell hx i
  · intro X hi hx b ws ν bal len
    obtain ⟨a, ha, _, e⟩ := meal X hi hx
    obtain ⟨w⟩ := wave.wakes
    rw [(fg.minted bal X).yield _ (by erw [List.length_map,len]),
      ← w.dinner sock fair (lens w) b a ha (fg.skiff X) X.r bal ws len, e]
    have t : (fun i => EPicR.pull hx.map.special.gdMap (f.glaze i)) = f.taste X hx :=
      funext (Hdr.glaze_cell hx)
    rw [t]
    rfl

end Roll

variable (r)

lemma catering [t : ToastAPI r] [S.BatanLaw] [r.dst.BatanLaw]
    [WaveAPI R] [LensAPI R] [ECyAPI R.k] [ChartDimAPI R.k]
    [BodyAPI R] [S.HingeAPI] :
    CateringAPI r where
  toast := t
  recipe rank := by
    have k : r.dst.RankOne :=
      fun i s hs => rank i s ((r.tip i).perm_word.mem_iff.mpr hs)
    exact ⟨⟨(BatanLaw.exists_batan rank).some, (BatanLaw.exists_batan k).some⟩⟩
  cater rank := by
    filter_upwards [HingeAPI.forge rank, BodyAPI.body S] with A fg body
    intro o b B m l l' _ p k k' sock fair
    exact Roll.meal _ p _ _ sock fg body b.ok fair b.vertical

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle
