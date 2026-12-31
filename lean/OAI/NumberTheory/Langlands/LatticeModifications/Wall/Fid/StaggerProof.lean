module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.HingeStagger
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.RateAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.BrookeAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WingRoom
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.River.Snowpack
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
public import OAI.NumberTheory.Langlands.AG.RowsAPI
public import OAI.NumberTheory.Langlands.AG.Slick

import OAI.NumberTheory.Langlands.Runway
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Farm.Fertile.Roots
import OAI.NumberTheory.Langlands.AG.ClipTether
import OAI.NumberTheory.Langlands.AG.Smooth

/-!
# Independence of cylindrical level

First prove the deck formula. We descend the cycle from the raw generic
frame chart orientations through the layer fibre to its pixel, using
bivariant compatibilities. Similarly, the pier formula is direct.
Next prove crop compatibility; here use preservation of clipped readings,
applied to a single unramified leaf. Finally assemble with rate changes.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open Langlands

open _root_.CategoryTheory Langlands.AG Space Deck

section Aux
variable {k : Type} [Field k] [ChartDimAPI k] {X X' : Space k}

lemma atlas_open (hx : Charted X) {s : Set X.Pt} (hs : IsOpen s) :
    ∃ (U : Space k) (u : U ⟶ X), PQPChart u ∧ Set.range (ptMap u) = s := by
  have hi := openImm_onSet hs
  obtain ⟨U, v, hv, rv⟩ := (hx.openImm hi).atlas
  refine ⟨_, v ≫ _, hv.comp hi.etale, ?_⟩
  rw [show ptMap (v ≫ _) = ptMap (X.onSet s).ι ∘ ptMap v from funext (ptMap_comp v (X.onSet s).ι)]
  rw [Set.range_comp, rv.range_eq, Set.image_univ, range_ptMap_onSet]

variable [ChowBM k] [Biv (Space k)] [ChartChow k] [ECyAPI k]
open ECy

def Snip {G : GD X} {n : ℤ} (s : G.Pixel) (z : ECy s.space n) (w : ECy X n) : Prop :=
  ∀ x ∈ s.set, HasDim x n → coeff x (push s.inc z) = coeff x w

lemma Snip.clip {G : GD X} {n : ℤ} {s : G.Pixel} {z w} (h : Snip (n := n) s z w)
    (hx : Charted X) (hd : DimLE X n) : ECy.clip s.set w = push s.inc z := by
  have a := hx.red s.closed.isLocallyClosed
  apply ext_coeff hx hd
  intro x dx
  rw [coeff_clip hx hd _ _ _ dx]
  split
  · exact (h x ‹_› dx).symm
  · refine (coeff_push_of_notMem hx a (hx.red_proper s.closed) hd ?_ dx
      (by rw [s.range]; assumption) z).symm
    exact a.dimLE_immersion hx (hx.red_immersion s.closed.isLocallyClosed) hd

lemma snip_travel {G : GD X} {G' : GD X'} {s : G.Pixel} {s' : G'.Pixel}
    {n n' d : ℤ} {f : X' ⟶ X} {α : Op f} (cc : Course α d)
    (hx : Charted X) (hd : DimLE X n) (e : n' = n + d)
    {u : s'.space ⟶ s.space} (c : IsPullback s'.inc u f s.inc)
    {z z' w w'} (h : Snip s z w) (h' : Snip s' z' w')
    (hw : cap (n := n) α n' w = w') : cap (α.base c) n' z = z' := by
  have hx' := cc.charted hx
  have hd' := (cc.dim hx e).2 hd
  have degree : α.HasDegree (n - n') := by convert cc.degree using 1; omega
  have room : Cup.Tether.Room f (n - n') :=
    ⟨cc.stays, fun t hu hu' => ((cc.base t).dim hu (by omega)).2 hu'⟩
  have a := hx.red s.closed.isLocallyClosed
  have a' := hx'.red s'.closed.isLocallyClosed
  apply push_injective hx' a' (hx'.red_closed s'.closed) hd'
  rw [← cap_push hx hx' a a' cc.rep hd' _ degree (hx.red_proper s.closed),
    ← h.clip hx hd, ← h'.clip hx' hd', ← hw, ← clip_cap hx cc.rep room hd degree,
    ← s'.range, c.range_ptMap, s.range]
  exact a'.dimLE_immersion hx' (hx'.red_immersion s'.closed.isLocallyClosed) hd'

end Aux

variable {R : Roster} {S : Shape R} {O O' : Layer S}

section
variable {σ : Type}
    (h : (O.level : ℕ∞) ≤ O'.level)
    {Y : Deck O σ} {Y' : Deck O' σ}

noncomputable def travel : theatre O' σ ⟶ theatre O σ :=
  prod.map (prod.map (𝟙 _) (S.forget h)) (𝟙 _)

lemma travel_sq : IsPullback (prod.fst ≫ prod.snd) (travel (σ := σ) h)
    (S.forget h) (prod.fst ≫ prod.snd) :=
  (prod.map_fst_pb ..).paste_horiz (prod.map_snd_pb ..)

lemma in_raw (f : Y'.space ⟶ Y.space)
    (t : f ≫ Y.t = Y'.t) (v : f ≫ Y.vec = Y'.vec)
    (a : IsPullback (Y'.map ≫ O'.base) f (S.forget h) (Y.map ≫ O.base)) :
    IsPullback Y'.vRaw f (travel h) Y.vRaw :=
  .of_right a (prod.hom_ext (prod.hom_ext t.symm a.w) v.symm) (travel_sq h)

lemma gen (Y : Deck O σ) : Y.generic = ptMap Y.t ⁻¹' R.generic := by
  ext x; cases x; rfl

variable [ChartDimAPI R.k] [NeZero O.level] {d : ℕ}

lemma hd (hy : Y.Firm d) : DimLE Y.space (S.overhead O.level + d + 1) := by
  rw [← Layer.count_eq]
  have := hy.charted.quasiSober
  exact hy.pure.dim_le

lemma hs (hy : Y.Firm d) : DimLE Y.special.space (S.overhead O.level + d) := by
  rw [← Layer.count_eq]
  have := hy.sp.quasiSober
  exact hy.pure_sp.dim_le

end

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  [AngleLaw R]

section
variable [NeZero O.level] [NeZero O'.level] {σ : Type} [Finite σ]
    (h : (O.level : ℕ∞) ≤ O'.level)
    {Y : Deck O σ} {Y' : Deck O' σ}

variable [MeadowQP R.toGround]

section
variable [ChartedAPI R.k] [ChartChowAPI R.k]

lemma deck_travel :
    deckOp S O'.level σ =
      (deckOp S O.level σ).chain ((S.forgetOp h).base (travel_sq h)) := by
  let q := prod.map (𝟙 R.line) (S.forget h)
  have := R.timeline_pqp.good
  have b := BMLaws.rep_good (toPt R.line)
  have := (R.timeline_pqp.prod (Shape.flightPQP (S := S) (l := O.level))).good
  have := (MeadowQP.pqp (G := R.toGround) σ).good
  have s := S.sound_forget h
  have e : (S.atlasOp _).chain (S.forgetOp h) = S.atlasOp _ := s.eval
  have first :
      boxOp (prod.isPullback ..) (R.chartOp _ (oneChart R)) (S.atlasOp O'.level) =
      (boxOp (prod.isPullback ..) (R.chartOp _ (oneChart R)) (S.atlasOp O.level)).chain
        ((S.forgetOp h).base (prod.map_snd_pb ..)) := by
    rw [← boxOp_flip _ _ _ b (S.atlas_strong _).rep, ← boxOp_flip _ _ _ b s.base, ← e]
    exact boxOp_left (h := q) (prod.isPullback ..).flip (prod.isPullback ..).flip
      _ _ s.base b _ s.rep rfl rfl
  unfold deckOp
  unfold travel
  rw [first, ← Op.base_base _ (prod.map_snd_pb ..) (prod.map_fst_pb ..)]
  exact boxOp_left (h := travel h) (prod.isPullback ..) (prod.isPullback ..) _ _
    (BMLaws.rep_good _) (BMLaws.rep_good _) _ (s.rep.base (prod.map_snd_pb ..)) rfl rfl

variable [FlatBasic R.k] [Slick R.k]

lemma chart_travel {U U' : Space R.k} {u : U ⟶ theatre O σ}
    {u' : U' ⟶ theatre O' σ} {g : U' ⟶ U}
    (s : IsPullback u' g (travel h) u) (hu : PQPChart u) [Good U] :
    (S.forgetOp h).act (s.paste_horiz (travel_sq h))
      (((deckOp S O.level σ).chain (flatOp u)).eval (ptClass _)) =
    ((deckOp S O'.level σ).chain (flatOp u')).eval (ptClass _) := by
  have Q := theatre_pqp (O := O) (σ := σ)
  have Q' := theatre_pqp (O := O') (σ := σ)
  have := Q.good
  have := Q'.good
  have hu := (Slick.et_bsmooth hu.domain Q hu.etale).flat
  rw [deck_travel h, ← flatOp_base hu s.flip]
  unfold Op.chain
  rw [Op.thenAs_eval _ _ _ hu.rep, Op.thenAs_eval _ _ _ (hu.rep.base s.flip),
    Op.thenAs_eval _ _ _ ((S.sound_forget h).rep.base (travel_sq h)), Op.base_eval, Op.base_eval]
  exact (S.forgetOp h).comm (flatOp u) hu.rep (travel_sq h) (.id_horiz u) s _

end

variable [FlatAPI R.k] [Slick R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E] [S.River]
  [ChartDimAPI R.k] [ECyAPI R.k]

variable {d : ℕ} (hy : Y.Firm d) (hy' : Y'.Firm d)

variable (f : Y'.space ⟶ Y.space) (t : f ≫ Y.t = Y'.t) (v : f ≫ Y.vec = Y'.vec)
    (a : IsPullback (Y'.map ≫ O'.base) f (S.forget h) (Y.map ≫ O.base))
    {θ : ECy Y.space (S.overhead O.level + d + 1)}
    {θ' : ECy Y'.space (S.overhead O'.level + d + 1)}

include hy hy' t v

lemma flow_travel (hz : Y.Flow θ) (hz' : Y'.Flow θ') :
    ECy.cap ((S.forgetOp h).base a) _ θ = θ' := by
  have cc := (Shape.River.forget (S := S) h).base a
  obtain ⟨U, u, hu, ru⟩ := atlas_open hy.charted deck_generic_open
  have s := pb.isPullback f u
  have hu' := hu.base cc.rep s
  have ru' : Set.range (ptMap (pb.fst f u)) = Y'.generic := by
    rw [s.range_ptMap, ru]
    ext x
    rw [gen, gen, ← t]
    simp only [Set.mem_preimage, ptMap_comp]
  have dr : DenseRange (ptMap (pb.fst f u)) := by
    unfold DenseRange; rw [ru']; exact hy'.dense
  have := hu.good
  apply ECy.eval_injective hy'.charted (hd hy') hu'
    (hu'.charted.hits_dense hy'.charted dr (hd hy'))
  rw [ECy.eval_cap hy.charted hy'.charted cc.rep (hd hy') _ hu s,
    hz _ hu ru.le, hz' _ hu' ru'.le, Op.base_act]
  · exact chart_travel h (s.paste_horiz (in_raw h f t v a))
      ⟨hu.domain, hy.raw u hu.etale ru.le⟩
  · convert cc.degree using 1
    ring

variable (g : Y'.special.space ⟶ Y.special.space)
    (b : IsPullback Y'.spIncl g f Y.spIncl)
    [CycleAPI R.k] [CarrierAPI R.k] [TotalChowAPI R.k]

lemma fall_travel (hz : Y.Flow θ) (hz' : Y'.Flow θ') :
    ECy.cap ((S.forgetOp h).base (b.paste_horiz a)) (S.overhead O'.level + d)
      (Y.fall θ (S.overhead O.level + d)) = Y'.fall θ' _ := by
  have cc := (Shape.River.forget (S := S) h).base a
  have heq : Y.timeSec.pull f = Y'.timeSec := by
    ext A x
    change core.proj R.p _ ((f ≫ Y.t).app x) = _
    rw [t]; rfl
  unfold Deck.fall
  rw [← Op.base_base _ a b,
    ECy.cap_comm hy.charted hy'.charted hy.sp hy'.sp cc.rep
      (PQPProper.of_closedImm hy.sp hy.charted hy.closed).rep
       (hd hy') (hs hy) (hs hy') (by omega) _ _ b,
    eulerAt_base (QC.unit_isLine _) _ hy.closed.carries hy.range.ge, heq,
    flow_travel h hy hy' f t v a hz hz']
  · rfl
  · convert cc.degree using 1; ring
  · convert eulerAt_degree (QC.unit_isLine _) _ hy.closed.carries hy.range.ge using 1
    simp

-- pixel injectivity using push
theorem wet_stagger
    {s : Y.special.gd.Pixel} {s' : Y'.special.gd.Pixel}
    (u : s'.space ⟶ s.space) (c : IsPullback s'.inc u g s.inc)
    {z : ECy s.space (S.overhead O.level + d)} {z' : ECy s'.space (S.overhead O'.level + d)}
    (hz : Y.Wet s z) (hz' : Y'.Wet s' z') :
    ECy.cap ((S.forgetOp h).base (c.paste_horiz (b.paste_horiz a))) _ z = z' := by
  obtain ⟨θ, hf, l⟩ := hz
  obtain ⟨θ', hf', l'⟩ := hz'
  have cc := (Shape.River.forget (S := S) h).base (b.paste_horiz a)
  rw [← Op.base_base _ _ c]
  exact snip_travel cc hy.sp (hs hy) (by ring) c l l' (fall_travel h hy hy' f t v a g b hf hf')
end

variable [ChartDimAPI R.k] [ECyAPI R.k] [PierAPI R]

theorem pier_stagger {l l' : ℕ} [NeZero l] [NeZero l'] (h : (l : ℕ∞) ≤ l')
    {P : Payload R.k} (hp : P.Valid)
    {Y : P.Pier S l} {Y' : P.Pier S l'} (hy : Y.Valid) (hy' : Y'.Valid)
    {u : Y'.space ⟶ Y.space} (s : IsPullback Y'.base u (S.forget h) Y.base)
    (e : u ≫ Y.view = Y'.view) :
    ECy.cap ((S.forgetOp h).base s) _ Y.water = Y'.water := by
  have a := hy.facts hp
  have b := hy'.facts hp
  have r := S.sound_forget h
  have eq : (S.atlasOp l).chain (S.forgetOp h) = _ := r.eval
  have := a.pqp.good
  have := hp.pqp.good
  apply ECy.eval_injective b.pqp.charted b.dim b.pqp.chart
    (.of_surjective (fun x => ⟨x, ptMap_id x⟩))
  rw [ECy.eval_cap a.pqp.charted b.pqp.charted (b.pqp.rep a.pqp.charted _) b.dim _
    a.pqp.chart (.id_horiz u), a.eval hy.rect, b.eval hy'.rect,
    ← eq, boxOp_left hy.rect _ _ _ r.base (BMLaws.rep_good _) _ r.rep s.w e]
  · rw [Op.chain, Op.thenAs_eval _ _ _ (r.rep.base s)]
    rfl
  · convert (S.forgetOp_degree h).base s using 1; ring

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O O' : Layer S}
variable [RowsAPI R.k]

lemma eval {M : Farm O} {M' : Farm O'} {d : ℕ}
    (h : M.Fertile d) (f : M'.Map M) (he : f.layer.e = 1)
    {x} (hx : HasDim x (O.fdim d))
    (a : M'.param.Touch) (c : M.param.Touch)
    (ha : ptMap f.map a.center = ptMap M.spIncl x) (hc : c.center = ptMap M.spIncl x)
    (w) : a.eval (f.transplant.fee w) = c.eval w := by
  -- As in Brooke.Spread.
  let b : M.param.Touch :=
    ⟨a.A, f.map.app a.x, f.away.ne a.A a.hx, by
      rw [f.param_eq, he, PNat.one_coe, pow_one]; exact a.norm⟩
  rw [(h.root hx).eval_unique h.chart h.normal h.good.dense hc (show b.center = _ from ha)]
  exact VDivR.eval_pull ..

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
variable [ChartDimAPI R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E] [S.River]

section
variable [NeZero O.level] [NeZero O'.level]

lemma tracks {M : Farm O} {M' : Farm O'} {P : Payload R.k}
    {W : M.Skiff P} {W' : M'.Skiff P} (h : W.Valid) (h' : W'.Valid)
    (f : M'.Map M) (he : f.layer.e = 1)
    (sq : IsPullback M'.special.base f.special.map (S.forget f.layer.le) M.special.base)
    {μ : O.Tax} {μ' : O'.Tax} (clip : Brooke.Clipped f W W' μ μ') :
    Tracks f (W.revenue μ) (W'.revenue μ') := by
  let d := S.dim + P.dim
  have l := h.fertile.row_valid
  have l' := h'.fertile.row_valid
  have cc := (River.forget (S := S) f.layer.le).base sq
  have ch := h.fertile.stage.charted
  have ed : O'.fdim d = O.fdim d + (S.overhead O'.level - S.overhead O.level) := by
    unfold Layer.fdim; ring
  let pt := (M.rowTable d).point
  let pt' := (M'.rowTable d).point
  let g := ptMap f.special.map
  have hits (i) := l.covers _ (cc.top_maps ch h.fertile.spdim ed (l'.top i))
  choose e eq uniq using hits
  change ∀ i, pt (e i) = g (pt' i) at eq
  have bij : Function.Bijective e := by
    constructor
    · intro i j hij
      exact (l'.covers _ (l'.top j)).unique
        (cc.top_inj ch h'.fertile.spdim (l'.top i) (l'.top j) ((eq i).symm.trans (hij ▸ eq j))) rfl
    intro j
    obtain ⟨y, hy, dy⟩ := cc.top_lift ch (pt j)
    have : HasDim y (O'.fdim d) := by
      rw [h'.fertile.spdim.hasDim_iff, dy, (l.top j).iDim_eq]
      exact ed.symm
    obtain ⟨i, rfl, _⟩ := l'.covers _ this
    exact ⟨i, (uniq i j hy.symm).symm⟩
  refine ⟨Equiv.ofBijective e bij, fun i => ?_⟩
  have hit : ptMap f.map ((M'.rowTable d).row i).center = ptMap M.spIncl (pt (e i)) := by
    erw [← l'.center, eq, ← ptMap_comp, ← f.comm, ptMap_comp]
  refine ⟨hit.trans (l.center _), eval h.fertile f he (l.top _) _ _ hit (l.center _).symm, ?_⟩
  intro ls
  change (if _ then _ else _) = if _ then _ else _
  rw [List.length_map]
  split
  · rename_i hl
    congr 1
    exact clip ls hl {pt (e i)} {pt' i} (fun y hy _ => by
      erw [eq, Set.mem_singleton_iff, Set.mem_singleton_iff]
      exact ⟨cc.top_inj ch h'.fertile.spdim hy (l'.top _), congrArg g⟩)
  · rfl

end

variable [S.RateAPI] [S.ChangeLaw] [S.WeightLaw] [BrookeAPI R]
variable [Cup.API R.k] [ECyAPI R.k] [CycleAPI R.k] [FlatAPI R.k] [EulerAPI R.k] [CarrierAPI R.k]

variable [AngleLaw R] [MeadowQP R.toGround] [Slick R.k]
public theorem stagger : Stagger S where
  raw h _ _ _ _ _ _ _ _ _ _ s U t t' hn z :=
    ((ChangeLaw.shift (S := S) h).cup (S.weight _).valid (S.weight _).valid s t t' U hn z).trans
      (one_mul _)
  pier := pier_stagger
  screen ho ho' p a _ _ _ hr _ hν _ _ _ _ _ _ _ _ _ _ s U t t' hn z := by
    have via := ((p.rises ho ho' (NeZero.pos _)).via s t.charted (s.paste_horiz a) (𝟙 _)
      (Category.id_comp _) (Category.id_comp _)).2 (RateAPI.rises (S := S) p.le).degree t.dim hn z
    rw [ECy.pull_id] at via
    rw [← via]
    exact ((RateAPI.rise ho ho' hr hν).cup (RateAPI.rated _ ho hν).valid
      (RateAPI.rated _ ho' hν).valid s t t' U hn z).trans (one_mul _)
  crop {O O'} _ _ _ _ _ h h' f base view he sq _ _ _ hr _ hν := by
    have : NeZero O.level := ⟨h.high.ne'⟩
    have : NeZero O'.level := ⟨h'.high.ne'⟩
    exact tracks h h' f he sq (h.clipped h' f he base view
      (RateAPI.rated _ h.layer hν).valid (RateAPI.rated _ h'.layer hν).valid
      (RateAPI.rises _) (RateAPI.rise h.layer h'.layer hr hν))
  wet h _ _ _ _ _ hy hy' f t v a g b _ _ u := wet_stagger h hy hy' f t v a g b u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
