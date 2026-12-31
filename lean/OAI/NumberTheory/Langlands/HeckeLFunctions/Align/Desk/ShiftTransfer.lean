module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Transfer
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk.Goal
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Trade
import OAI.NumberTheory.Langlands.ED.Energy

/-!
# The shift transfer
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open Pairing
variable {n : ℕ} {K : Kit B.k} {b : Bunch K.G.Z n} {J P : Type}
open ED Forms
variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable {X : L.Spool} {d : Type} [Fintype d]
variable {D : Desk L ι J K b P} {m : Marking K b}
variable [AddCommMonoid P] [LE P]
variable {t : Tube ι d X} {a : ED.Shape d} {z : K.T n} {δ : ℝ}
variable {s : Scalar L.H} {ℓ : L.H.TorsionLength}
variable {S H : Width d} {p q : P} {r η : ℝ}
variable {Y : L.Spool} {v : Tube ι (d ⊕ d) Y}
variable [NeZero n] [Division.Laws]

theorem moving_double (h : D.Powered m s ℓ)
    (ht : D.Goal m t a z δ) (ha : shapeWidth a = H - S) (he : δ + δ < η)
    (hv : v.Works D.back s) (hw : v.Walks)
    (hg : D.Goal m v (shapeDiff a a) 0 (δ + δ))
    {α : Framed B.k d v.C} {β : t.C →ₐ[B.k] v.C} (hs : v.p.Splits α (t.p.map β))
    {l : X.End →ₐ[B.k] Y.End} (hl : Later l)
    (hβ : ∀ i c, v.act i (β c) = l (t.act i c))
    (hn : D.Near ℓ Y (D.lats v (S.sum 0)))
    {u : (Op J Y)ˣ}
    (hu : ∀ V, D.Motion ℓ (D.lats v (S.sum V)) (D.lats v (H.sum V)) u p q r)
    (hc : ∀ j c, Commute (u.val j) (l (t.act (D.pick j) c))) :
    D.Ticket m ℓ z p q δ (r + η) := by
  -- Select fresh and shift paths. On the fresh path cost is irrelevant.
  obtain ⟨f,hf⟩ := exists_signed a
  obtain ⟨g,hg,hprice⟩ := h.cheap hv hg he
  have hshift : Framed.Shift S H f g := by
    rw [Framed.Shift, ← g.shape_width, hg, shapeWidth_diff,
      ← f.shape_width, hf, ha, neg_sub]
  obtain ⟨walk,hw⟩ := hw
  let shift := Framed.shift walk S H f g
  let act := (D.cut Y).comp (AlgHom.pi v.act)
  let extra := Units.map act.toMonoidHom shift
  let ρ i := (v.act i).comp β
  have lo (x) : D.m.Lower (act x) 0 := h.market.lower_cash (h.toReady.cash (hv.paints x))
  obtain ⟨c,hcst⟩ := hn
  refine ⟨Y,_,ρ,extra*u,t.p.pathSystem 0 f.rise,t.p.pathSystem 0 f.fall,c,
    hv.pos,hv.paints.comp β,?_,?_,?_,?_,?_⟩
  · rw [← zero_add p]
    exact (lo shift.val).mul h.market (hu 0).lower
  · rw [← add_zero q, mul_inv_rev]
    exact (hu 0).upper.mul h.market (lo (shift⁻¹).val)
  -- Fresh action commutes with the amended unit.
  · intro x
    change Commute (act shift.val * u.val) (act (β x))
    refine ((Commute.all ..).map act).mul_left ?_
    funext j
    change Commute (u.val j) (v.act (D.pick j) (β x))
    rw [hβ]
    exact hc ..
  -- Any display of the fresh action gives an accurate mark.
  · intro π φ hd
    have ht' : Aim m (t.p.map φ) f.shape z δ :=
      hf.symm ▸ ht _ φ ⟨h.market.placed hl hd.placed, fun i x => (hd.eval i x).trans
        (congrArg π (hβ i x))⟩
    rw [map_sub, ← Trop.System.term_map, ← Trop.System.term_map,
      ← Framed.pathSystem_map, ← Framed.pathSystem_map]
    exact Aim.lift f ht'
  -- Total movement cost is original cost plus shift path cost.
  · intro j
    have hop : KEnd.iso (unitAt (extra * u) j) = (KEnd.iso (unitAt u j)).trans
        (KEnd.isoOf (v.act (D.pick j)) shift) := IsoA.ext rfl
    rw [hop, add_mul]
    let : (Y.h.meter L.scalarHom).Regular := h.regular hv.pos
    let : (Y.h.meter L.scalarHom).Carries _ := h.carries hv.pos
    exact (h.weaving.tile hv _).match_shift (hw _) h.tariff hs hshift (hcst j)
      (fun V => (hu V).cost j) (hprice j)

public theorem Powered.transfers (h : D.Powered m s ℓ) : D.Transfers m s ℓ := by
  intro X d _ t a z δ S H u p q r ht hg hn hn' ha hu η he
  obtain ⟨Y,v,lt,rt,hv',hv⟩ := h.weaving.weave ht ht
  obtain ⟨Z,w,j,hj,hw,hwalk⟩ := h.weaving.walks hv
  let Y' := X.tensor Y
  have hg' := (hg.diff hg h.market ht.pos ht.pos hv').pads h.market hj
  rw [sub_self] at hg'
  have hs : w.p.Splits (t.p.map (j.comp lt)) (t.p.map (j.comp rt)) := by
    rw [hj.p]
    exact Framed.Splits.map hv'.splits j
  have lat (U V) : D.lats w (Width.sum U V) = fun i =>
      ((D.lats t U i).tensor ((D.lats t V i).tensor Y.h.form)).tensor Z.h.form := by
    funext i
    rw [lats, hj.lat, hv'.lat, lats, lats]
    rfl
  refine moving_double h hg ha he hw hwalk hg' hs
    (((Later.wr1 X hv'.pos).wl ht.pos).wr hj.pos) ?_ ?_
    (u := padUnit (padUnit u Y') Z) ?_ ?_
  · intro i x
    rw [AlgHom.comp_apply, hj.act, hv'.right]; rfl
  · rw [lat]
    exact (hn'.tensor h.tariff (hn.tensor h.tariff (Near.base D h.tariff Y))).tensor h.tariff
      (Near.base D h.tariff Z)
  · intro V
    rw [lat, lat]
    exact (hu.pad h.tariff (ht.pos.tensor hv'.pos) _).pad h.tariff hj.pos _
  · intro i x
    exact (KEnd.commute (u.val i) (X.wr Y (t.act (D.pick i) x))).map ((X.tensor Y').wr Z)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Desk
