module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Harp
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse

/-!
# Annual headset

Routes along slots. At a clean split, we can break this down by
term via the lamp mixer (cables in the harp). This gives a loss
computation for the common kernels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

lemma Opera.full (o : Opera x y v U w) (i : I) : (U i).Full :=
  o.awards.unary.full i

def Opera.power (o : Opera x y v U w) (i : v.Years) :=
  (o.full i.2).runs.some

namespace Ticket

variable (t : Ticket o) (p : Poster x w) (i : v.Years)

abbrev L := (o.power i).T.right (t.left i)
abbrev R := (o.power i).T.right (t.right i)

abbrev input := t.L i ((U i.2).eval (frontSheet p i))
abbrev slot := t.R i ((U i.2).eval (t.backSheet p i))

def line (k : v.machine.Mask i) : Mor (t.input p i) (t.slot p i) :=
  ((o.power i).move _ _).hom ≫ₐ
    (U i.2).eval.map (t.plug p i k) ≫ₐ
    ((o.power i).move _ _).inv

private lemma turning {B : Bench} {s : Lamp B} (w : s.eye.Power)
    {X Y X' Y' L R : B.N} {a : Mor (s.eval X) (s.eval X')} {b : Mor (s.eval Y) (s.eval Y')}
    {u : Mor (s.eval (X ⊗ₒ L)) (s.eval (Y ⊗ₒ R))}
    {v : Mor (s.eval (X' ⊗ₒ L)) (s.eval (Y' ⊗ₒ R))}
    (h : s.eye.active.wr a L ≫ₐ v = u ≫ₐ s.eye.active.wr b R) :
    (w.T.right L).map a ≫ₐ (w.move ..).hom ≫ₐ v ≫ₐ (w.move ..).inv =
      ((w.move ..).hom ≫ₐ u ≫ₐ (w.move ..).inv) ≫ₐ (w.T.right R).map b := by
  apply (w.move Y' R).hom_isIso.cancel_right.mp
  simp only [Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid]
  rw [← Mor.seq_assoc,w.wr_eq,Mor.seq_assoc,h,w.wr_eq,IsoA.inv_hom_seq]

lemma routes (k : v.machine.Mask i) (q : Poster x w)
    (m : MX B p.notice.box q.notice.box) :
    (t.L i).map (o.till.map m i.2) ≫ₐ t.line q i k =
      t.line p i k ≫ₐ (t.R i).map ((m.wr t.extra).glow U i.2 (v.mask i.2)) :=
  turning (o.power i) (t.wiredMeet p q i k m)

abbrev voice (k : v.machine.Mask i) (c : Bool) : Sb (t.slot p i) :=
  (t.R i).sub (o.P.spectrum.cell (t.playbill p) c i k)

def kernel (c : Bool) : Sb (t.input p i) := by
  letI := Fintype.ofFinite (v.machine.Mask i)
  exact Finset.univ.inf fun k => (t.line p i k).pull (t.voice p i k c)

abbrev pins (c : Bool) (j : boxSeat p i) :=
  t.flare.kernel (o.shades t.a) i (title p i j) (t.part p i j) c

abbrev mixer := Lamp.mixer (o.power i) (t.landing p i)

abbrev unplugged (j : boxSeat p i) := (U i.2).eval (t.stageLeft p i j)

abbrev page := (t.playbill p).box i

abbrev pages : boxSeat p i ≃ (t.page p i).idx :=
  ⟨fun j => (j,()),Prod.fst,fun _ => rfl,fun _ => rfl⟩

abbrev slips (j : (t.page p i).idx) : Slip B i.2 :=
  let r := Office.forms _ (t.playbill p).box i j
  ⟨r.root,r.rest,r.fee⟩

lemma packet_to_cell (k : v.machine.Mask i) (c : Bool) :
    (o.shades t.a i.1 k c).packet i.2 (t.page p i) (t.slips p i) =
      o.P.spectrum.cell (t.playbill p) c i k := by
  rw [Plate.packet_chart,Spectrum.cell,t.pitch]
  rfl

private lemma inf_cut {J K : Type} {D : Ac.{0}} [Abel D]
    {f : Fuse (fun _ : J => D) D}
    {X x} {a : f.Seam X x} (T : K → Sb x)
    (S : ∀ j, K → Sb (X j)) (h : ∀ k, a.Cut (fun j => S j k) (T k))
    (L : Finset K) :
    a.Cut (fun j => L.inf (S j)) (L.inf T) := by
  classical
  induction L using Finset.induction with
  | empty => simpa only [Finset.inf_empty] using a.top_cut
  | @insert k L _ ih => simpa only [Finset.inf_insert] using (h k).inf ih

private lemma plugged {B : Bench} {s : Lamp B} (w : s.eye.Power)
    {X Y X' Y' L R Z : B.N}
    {a : Mor (X' ⊗ₒ Z) (X ⊗ₒ L)}
    {b : Mor (Y' ⊗ₒ Z) (Y ⊗ₒ R)}
    {u : Mor (X ⊗ₒ L) (Y ⊗ₒ R)} {v : Mor X' Y'}
    (h : a ≫ₐ u = v ▷ₐ Z ≫ₐ b) :
    (s.eval.map a ≫ₐ (w.move ..).inv) ≫ₐ (w.move ..).hom ≫ₐ s.eval.map u ≫ₐ (w.move ..).inv =
      s.eye.active.wr (s.eval.map v) Z ≫ₐ s.eval.map b ≫ₐ (w.move ..).inv := by
  rw [Mor.seq_assoc,IsoA.inv_hom_seq,← Mor.seq_assoc,← AF.map_seq,h,AF.map_seq,Mor.seq_assoc,
    Active.wr_passive]

/-- Seam respecting the flare kernels. -/
lemma channels (d : ∀ j, t.Split p i.2 j) :
    ∃ a : (t.mixer p i).fuse.Seam (t.unplugged p i) (t.input p i),
      a.Cut (fun _ => (U i.2).deep _) ((U i.2).deep _) ∧
      ∀ c, a.Cut (t.pins p i c) (t.kernel p i c) := by
  obtain ⟨x,hx⟩ := Harp.stretch (p.notice.box i.2) (.refl _) (title p i)
    (o.power i) (t.left i)
    (fun j => t.stageLeft p i j ⊗ₒ t.landing p i j)
    (fun _ => Patch.front ..) (fun j => (d j).left)
  have clean (j : boxSeat p i) :
      deg (t.finale p i j) = ((t.page p i).term (t.pages p i j)).g := by
    rw [finale,title,deg_union (d j).disjoint,(d j).left,(d j).right]
    rfl
  obtain ⟨y,hy⟩ := Harp.stretch (B := B) (i := i.2) (t.page p i) (t.pages p i) (t.finale p i)
    (o.power i) (t.right i)
    (fun j => t.stageRight p i j ⊗ₒ t.landing p i j)
    (fun _ => tInterchange ..) clean
  let a := Lamp.coil (o.power i) (t.landing p i) x
  let b := Lamp.coil (o.power i) (t.landing p i) y
  have arrow (k) : a.Arrow b
      (fun j => (U i.2).eval.map (t.flare.plug i k (title p i j))) (t.line p i k) := by
    refine (Lamp.coil_arrow _ _ x y _ _).mpr fun j => ?_
    rw [hx,hy]
    exact plugged (o.power i) (t.stairs p i k j (d j))
  refine ⟨a,?_,fun c => ?_⟩
  · have v : a.Arrow a (fun _ => (U i.2).τ.app _) ((U i.2).τ.app _) := by
      refine (Lamp.coil_arrow _ _ x x _ _).mpr fun j => ?_
      exact ((U i.2).τ.natural (x.incl j)).trans
        (congrArg (· ≫ₐ x.incl j) ((o.full i.2).wr _ _))
    exact v.range
  · let s (k) (j) := (U i.2).wr
      ((o.shades t.a i.1 k c).signed i.2 (t.finale p i j) (t.part p i j)) (t.flare.E i)
    have note (k) : b.Cut (s k) (t.voice p i k c) := by
      unfold voice
      rw [← t.packet_to_cell]
      exact Harp.read (B := B) (i := i.2) _ (t.pages p i) _ (o.power i)
        (o.full i.2).toGood.bright _ (t.slips p i)
        _ _ y hy clean
    let := Fintype.ofFinite (v.machine.Mask i)
    exact inf_cut (a := a)
      (fun k => (t.line p i k).pull (t.voice p i k c))
      (fun j k => ((U i.2).eval.map (t.flare.plug i k (title p i j))).pull (s k j))
      (fun k => (arrow k).pull (note k)) Finset.univ

abbrev need := (U i.2).ν (Sb.defect ⊤ (t.kernel p i false))
abbrev waste := (U i.2).ν (Sb.defect (t.kernel p i true) ((U i.2).deep _))

lemma accrual (d : ∀ j, t.Split p i.2 j) :
    t.need p i + t.waste p i = t.shortfall p i * (B.bench i.2).rank (t.balcony i.2) := by
  obtain ⟨a,dp,k⟩ := t.channels p i d
  let s := U i.2
  let b := B.bench i.2
  have bill {X Y x y} (h : a.Cut X x) (g : a.Cut Y y) :
      s.ν (x.defect y) = ∑ j, s.ν ((X j).defect (Y j)) * b.rank (t.landing p i j) :=
    (s.film.iso ((h.defect_iso g).some)).symm.trans
      ((o.full i.2).mix_ν (o.power i) (t.landing p i) _)
  unfold need waste shortfall
  rw [bill a.top_cut (k false),bill (k true) dp,← Finset.sum_add_distrib,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← add_mul,mul_assoc]
  have e : b.rank (t.landing p i j) = b.rank (guest p i j) * b.rank (t.balcony i.2) := by
    simp only [landing,balcony,Bench.rank_tensor,mul_assoc]
  rw [e]
  rfl

theorem negligible (b : ℚ) (hb : 0 < b) (hw : p.width = b • step x)
    (g : Receipts.Valid v.st.U (Office.forms _ (t.playbill p).box)) :
    Tendsto (t.need p) v.st.U.f (𝓝 0) ∧
    Tendsto (t.waste p) v.st.U.f (𝓝 0) := by
  have e : Tendsto (fun i => t.need p i + t.waste p i) v.st.U.f (𝓝 0) := by
    have h := (t.paid_off p b hb hw g).mul
      (t.balcony_rank.comp (v.turret.snd _))
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [(v.turret.snd _).eventually (t.split p)] with i d
    exact (t.accrual p i d).symm
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => Lamp.ν_nonneg ..)
      (fun _ => le_add_of_nonneg_right (Lamp.ν_nonneg ..))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e
      (fun _ => Lamp.ν_nonneg ..)
      (fun _ => le_add_of_nonneg_left (Lamp.ν_nonneg ..))

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
