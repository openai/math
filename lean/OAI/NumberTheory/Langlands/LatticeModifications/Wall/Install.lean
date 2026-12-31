module

import OAI.NumberTheory.Langlands.AG.GD.WeakRestrict

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bonfire

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cask
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlateau
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Epoch

/-!
# Installing a header

The geometry cask yields usable heated headers:
we may set its threshold as high as necessary in order to
have a comparison at one destination level carrying a body.
Then right prices at partially positive widths
are detected weak on a gate there; they descend and remain weak
on every heated cell.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory Filter

variable {R : Roster} {S : Shape R}

namespace Shape.Rattle.Cask.Nice

variable {A : Ordnance S} {r : S.Rattle} {c : r.Cask A} (h : c.Nice)
include h

lemma heat (m : ℕ) : (c.flame m).toHeat.Valid :=
  ⟨h.polarized,h.loose⟩

lemma voltage [PlateauAPI R] (m : ℕ) : (c.flame m).toHdr.Voltage := by
  intro Y hy F C D t hc ag x s
  have cal := hc.calibrated Y
  have u := cal.unique x.pilot s
  obtain ⟨z,v⟩ := u.exists
  obtain ⟨y,d,tied,sash,val⟩ :=
    h.volts hc ag x _ (v.rattleVisit.post hy.map hy.unit)
  refine ⟨y,d,tied,sash,fun w => ?_⟩
  rw [←Model.RattleVisit.record_eq u v cal.pos]
  exact (Model.RattleVisit.record_fee hy v.rattleVisit cal.pos ((c.flame 1).dye w)).trans (val cal.pos w)

lemma threads [ChartedAPI R.k] (b : A.Body) (m : ℕ) :
    (c.flame m).toHdr.Threads := by
  intro n hn
  obtain ⟨k,hk,d,hsp,valid,tr⟩ := h.stocks n hn
  refine ⟨k, fun {O} Y hy high => ?_⟩
  obtain ⟨a,e,-⟩ := hy.spool hk high
  have unit : a.layer.e = 1 := by rw [e]; rfl
  refine ⟨d.pre a, ?_, tr.pre a unit⟩
  have hv := valid.pre a (fun ch =>
    Y.nice.charted.pb ch hsp.charted ..)
  have eq (w) := Hdr.Seam.right (a := c.M.spoolMap hk) (h.heat m) b hy rfl a unit w
  simp_rw [← eq]
  exact hv

lemma cold_valid (b : A.Body) (cold : ∀ i, (r.tip i).info = none) :
    (c.flame 1).toHdr.Valid where
  toValid := h.heat 1
  quiet := h.quiet
  cool _ {O} X := by
    have e : (c.flame 1).toHeat = .none A :=
      congrArg (Ordnance.Heat.mk · 1) (h.cool cold)
    rw [e]
    exact Ordnance.Heat.on_none b.high X
  weak {_} X hx {w} hw := by
    have z : (c.flame 1).dye w = 0 := h.quiet (by
      intro i a hot
      rw [cold i] at hot
      contradiction)
    change X.farm.hrz w + X.farm.cl (hx.fee ((c.flame 1).dye w)) ∈ X.farm.special.gd.weak
    rw [z,map_zero,map_zero,add_zero]
    exact b.partialWidth X (cold_width cold w hw)

omit h in
lemma fair {B : Ordnance r.dst} {m n} {p : r.Roll A c.M B m n}
    (hp : p.Fair (c.flame 0)) (k) : p.Fair (c.flame k) :=
  ⟨hp.toLit,hp.seam⟩

lemma warm_valid (b : A.Body)
    (warm : ¬ ∀ i, (r.tip i).info = none)
    {B : Ordnance r.dst} (b' : B.Body)
    {m n} {p : r.Roll A (c.flame m).M B m n}
    (high : B.floor ≤ n) (hp : p.Fair (c.flame m)) :
    (c.flame m).toHdr.Valid where
  toValid := h.heat m
  quiet := h.quiet
  cool cold := (warm cold).elim
  weak {_} X hx {w} hw := by
    have pos := b'.partialWidth (b'.basic ⟨h.layer n, high⟩) hw
    have up : EPicR.pull p.back.special.gdMap ((c.flame m).price w) ∈
        p.spool.special.gd.weak := by
      apply (GD.weak_restrict_iff p.arch.gate_surj).mp
      change EPicR.pull _ _ ∈ _
      rw [hp.seam w]
      exact GD.weak_pull p.arch.spMap pos
    obtain ⟨a,e,-⟩ := hx.spool p.one_le hx.1
    rw [← Hdr.Seam.right (a := p.back) (h.heat m) b hx rfl a (by rw [e]; rfl) w]
    exact GD.weak_pull a.special.gdMap up

lemma valid [BodyAPI R] (b : A.Body) :
    ∃ m, (c.flame m).toHdr.Valid := by
  by_cases cold : ∀ i, (r.tip i).info = none
  · exact ⟨_,h.cold_valid b cold⟩
  obtain ⟨l,hl⟩ := eventually_ordHigh.mp (BodyAPI.body r.dst)
  let B := (r.castOrd A).withFloor l
  have b' := hl B le_rfl
  have align : r.Match A B := ⟨(r.match_castOrd A).q,(r.match_castOrd A).n,rfl⟩
  obtain ⟨m,p,hp⟩ := (h.rolls align B.floor b'.high).exists
  exact ⟨m,h.warm_valid b cold b' le_rfl (p := p) (fair hp m)⟩

lemma ok [PlateauAPI R] [ChartedAPI R.k] (b : A.Body)
    (m) (v : (c.flame m).toHdr.Valid) :
    (c.flame m).Ok := by
  refine ⟨v,h.voltage m,h.threads b m,h.separated,h.unary,fun align n hn => ?_⟩
  exact (h.rolls align n hn).mono (fun _ ⟨p,hp⟩ => ⟨p,fair hp m⟩)

end Shape.Rattle.Cask.Nice

theorem install (R : Roster) [BodyAPI R] [PlateauAPI R] [ChartedAPI R.k]
    [CaskAPI R] : FlameAPI R where
  exists_ok r A _ b o ho := by
    obtain ⟨c,h⟩ := CaskAPI.exists_nice r A o ho
    obtain ⟨m,v⟩ := h.valid b
    exact ⟨_,h.ok b m v⟩

open Shape in
lemma uniform_install (r : S.Rattle)
    [ChartedAPI R.k] [Brooke.Bay R]
    [BodyAPI R] [PlateauAPI R] :
    ∃ m, ∀ (A : Ordnance S), A.Body →
      ∀ {o : r.Spark A} (b : Shape.Rattle.Beacon o), (b.cask.flame m).Ok := by
  by_cases cold : ∀ i, (r.tip i).info = none
  · exact ⟨1,fun _ body _ b => b.nice.ok body _ (b.nice.cold_valid body cold)⟩
  obtain ⟨l,hl⟩ := eventually_ordHigh.mp (BodyAPI.body r.dst)
  refine ⟨max (l+3) (R.n+3), fun A body _ b => b.nice.ok body _ ?_⟩
  let B := (r.castOrd A).withFloor l
  have b' := hl B le_rfl
  have align : r.Match A B := ⟨(r.match_castOrd A).q,(r.match_castOrd A).n,rfl⟩
  exact b.nice.warm_valid body cold b' le_rfl
    (b.fair align b'.high (le_max_left (l+3) _) (le_max_right ..) _)

theorem bonfire_of_fuel (R : Roster) [ChartedAPI R.k] [Brooke.Bay R]
    [AmpleAPI] [∀ S : Shape R, LandAPI S] [BodyAPI R] [PlateauAPI R]
    (solve : Exchange.LocalSolve)
    (fuel : ∀ ⦃S : Shape R⦄ ⦃r : S.Rattle⦄ ⦃A : Ordnance S⦄ ⦃o : r.Spark A⦄, o.Valid →
      ∃ f : Shape.Rattle.Fuel o, f.Sound ∧ IsBlowup (∏ z : r.Hot, z.hub o) f.M.map) :
    BonfireAPI R where
  uniform r := by
    obtain ⟨m,hm⟩ := uniform_install r
    refine ⟨m, fun A body o v => ?_⟩
    obtain ⟨_,hf,bl⟩ := fuel v
    obtain ⟨b,rfl⟩ := hf.beacon solve
    exact ⟨⟨b,m,bl,hm A body b⟩,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
