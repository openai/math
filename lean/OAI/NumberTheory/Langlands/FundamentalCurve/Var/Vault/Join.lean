module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Vault.Sale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Tensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine.Braid
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Drop
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pair

/-!
# Voice joint law and audibility

A chord is a compatible combination of pulses over a larger set of anchors.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender Filter Topology
open Matrix

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}

namespace Vault

variable (Q : Vault D L)
variable {m n d : Machine L.P} {A B : Shape}
variable {E : Clear U R}

structure Chord (p : Q.H.Pulse A) (q : Q.H.Pulse B) (r : Q.H.Pulse (A.pair B)) : Prop where
  col : Q.H.column r = fromRows (Q.H.column p) (Q.H.column q)
  live : Q.H.live r = (Q.H.live p || Q.H.live q)
  fold {m n : Machine L.P} (f : A.pos ↪ m.A.pos) (g : B.pos ↪ n.A.pos) :
    L.Green m → L.Green n →
    Fold ((Q.radiate m p f).tensor (Q.radiate n q g))
      (Q.radiate (m.pair n) r (f.sumMap g)) (Q.H.linkIso m n)

private lemma cost_pair (hm : L.Green m) (hn : L.Green n) (x : M.Rect A.pos Unit)
    (y : M.Rect B.pos Unit) (f : A.pos ↪ m.A.pos) (g : B.pos ↪ n.A.pos) :
    L.cost (A := A.pair B) (m.pair n) (fromRows x y) (f.sumMap g) = L.cost m x f + L.cost n y g := by
  rw [Arc.cost, Arc.cost, Arc.cost, ← M.rent_add, Meter.cov,
    L.L.fullCov_pair hm.pd hn.pd]
  erw [M.attach_submatrix _ _ _ f g]
  simp [ModeAlg.var, ModeAlg.sandwich_apply, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    conjTranspose_fromCols_eq_fromRows_conjTranspose,
    ModeAlg.attach, fromCols_mul_fromBlocks, fromCols_mul_fromRows, Meter.cov]

theorem chord (p : Q.H.Pulse A) (q : Q.H.Pulse B) : ∃ r, Q.Chord p q r := by
  obtain ⟨r,hl,hc,hd,h⟩ := Q.sound.join p q
  refine ⟨r,hc,hl,?_⟩
  intro m n f g hm hn
  refine ⟨tendsto_const_nhds.congr' ?_, Q.H.link m n, rfl, ?_⟩
  · filter_upwards [hd] with i hi
    simp only [radiate, Nozzle.tensor, hi, Pi.add_apply, hc, cost_pair hm hn]
    ring
  · filter_upwards [h m n f g] with i hi
    rw [cut_tensor]
    exact hi

/-- Template in the hold. -/
def manifest (i : m.Emb n) (T : Rule m E) :=
  (Q.board n E).pull (T n i)

/-- A splitting of d as the product m,n. -/
def Split (u : (m.pair n).Iso d) (e : IsoA (Q.H.ship m ⊗ₒ Q.H.ship n) (Q.H.ship d)) : Prop :=
  e.hom ≫ₐ Q.H.dock d =
    (Q.H.dock m ⊗ₐ Q.H.dock n) ≫ₐ (m.onPair n).hom ≫ₐ u.coh.hom

theorem split (m n : Machine L.P) : Q.Split (.refl (m.pair n)) (Q.H.linkIso m n) := by
  rw [Split, ← Q.sound.pair, Machine.Iso.refl_coh, IsoA.refl_hom, Mor.seq_aid]

theorem split_right (m n : Machine L.P) :
    Q.Split (m.braid n) ((tBraid ..).trans (Q.H.linkIso n m)) := by
  rw [Split, IsoA.trans_hom, Mor.seq_assoc, ← Q.sound.pair, Machine.braid_coh]
  strings

variable {Q} {u : (m.pair n).Iso d} {e : IsoA (Q.H.ship m ⊗ₒ Q.H.ship n) (Q.H.ship d)}
variable {l : Machine L.P}

private lemma elev (h : Q.Split u e) (E) :
    (leanRight e).hom ≫ₐ Q.board d E =
      (Q.board m E ⊗ₐ Q.H.dock n) ≫ₐ
        (leanRight (m.onPair n)).hom ≫ₐ (u.coh.hom ▷ₐ E) := by
  let w : IsoA (Q.hold m E ⊗ₒ Q.H.ship n) ((Q.H.ship m ⊗ₒ Q.H.ship n) ⊗ₒ E) :=
    leanRight (.refl _)
  refine Eq.trans (b := w.hom ≫ₐ ((e.hom ≫ₐ Q.H.dock d) ▷ₐ E)) ?_ ?_
  · unfold w leanRight board
    strings
  rw [h]
  unfold w leanRight board
  strings

theorem manifest_split (h : Q.Split u e) (i : l.Emb m) {T : Rule l E} (ht : L.Formula T) :
    Q.manifest ((i.trans (.left m n)).trans u.emb) T =
      (leanRight e).hom.push ((Q.manifest i T).tensor ⊤) := by
  apply (Q.board_monic d E).push_injective
  rw [manifest, Q.put_back (ht.le _ _), ← ht.natural,
    (ht.structural L.scene L.badge).pair, ← Mor.seq_push, elev h, Mor.seq_push,
    Sb.push_tensor, manifest, Q.put_back (ht.le _ _), Mor.push_top, Q.sound.range, Mor.seq_push]
  rfl

private lemma raise_fold {a : Nozzle D (Q.H.ship m)} {b : Nozzle D (Q.H.ship n)}
    {c : Nozzle D (Q.H.ship d)} (h : Fold (a.tensor b) c e) (E) :
    Fold ((a.tensor (.idle D E)).tensor b) (c.tensor (.idle D E)) (leanRight e) :=
  (Fold.assoc ..).trans <|
    ((Fold.refl _).tensor (Fold.braid ..)).trans <|
      (Fold.assoc ..).symm.trans (h.tensor (.refl _))

private lemma report_eq (i : l.Emb m) (p : Q.H.Pulse A) (f : A.pos ↪ m.A.pos)
    (t : ℝ) (J : CutTilt (Rule l E)) :
    Q.voice.report i p f t J =
    buy (Q.broadcast m E p f) t (J.refMap (Q.manifest i)) / L.S.total m := by
  simp only [Voice.report, voice]
  rw [← CutTilt.refMap_comp]
  rfl

variable [OnClock D] [NozzleAPI] [U.CI] [ChargeTensorAPI]

private lemma report_split (hm : L.Green m) (hn : L.Green n) (hd : L.Green d)
    (h : Q.Split u e)
    {p : Q.H.Pulse A} {f : A.pos ↪ m.A.pos} {a : Nozzle D (Q.H.ship n)} (ha : Soft a)
    {r : Q.H.Pulse B} {g : B.pos ↪ d.A.pos}
    (he : Fold ((Q.radiate m p f).tensor a) (Q.radiate d r g) e)
    (i : l.Emb m) (t : ℝ) (J : CutTilt (Rule l E)) (hj : J.Uses L.Formula) :
    Q.voice.report ((i.trans (.left m n)).trans u.emb) r g t J =
    Q.voice.report i p f t J := by
  have he' : Fold ((Q.broadcast m E p f).tensor a) (Q.broadcast d E r g) (leanRight e) :=
    raise_fold he E
  have hs := he'.symm.soft (Q.broadcast_soft _ _ hd E)
  have hJ : J.refMap (Q.manifest ((i.trans (.left m n)).trans u.emb)) =
      ((J.refMap (Q.manifest i)).refMap (fun K => K.tensor ⊤)).refMap
        (leanRight e).hom.push := by
    rw [← CutTilt.refMap_comp, ← CutTilt.refMap_comp]
    exact List.map_congr_left fun x hx => Prod.ext rfl (manifest_split h i (hj x hx))
  rw [report_eq, report_eq, hJ, he'.buy_eq hs,
    buy_tensor (Q.broadcast_soft p f hm E) ha hs.small, Q.len_ship,
    Scene.total_iso L.scene u, Scene.total_pair L.scene, mul_comm (L.S.total m),
    mul_div_mul_left _ _ (L.jewel.positive hn).ne']

variable (Q)

theorem audible : Q.voice.Audible where
  key := by
    obtain ⟨p,hl,_,hc,_⟩ := Q.sound.single (M.eye _) 1 0 one_pos
    exact ⟨p,hl,hc⟩
  sale p k w hl le hw := by
    obtain ⟨x,hx⟩ := Q.sound.prices p k w hl le hw
    exact ⟨x,Q.sale_of_prices _ hx⟩
  joint p q hq := by
    obtain ⟨r,h⟩ := Q.chord p q
    have hl : Q.H.live r = true := by
      rw [h.live, show Q.H.live q = true from hq, Bool.or_true]
    refine ⟨r,h.col,hl,?_,?_⟩
    · intro l m n E f g t J i hm hn hj
      exact report_split hm hn (L.green_pair hm hn) (Q.split ..)
        (Q.radiate_soft q g hn) (h.fold f g hm hn) i t J hj
    · intro l n m E g f t J i hn hm hj
      rw [← Machine.left_braid]
      exact report_split hm hn (L.green_pair hn hm) (Q.split_right ..)
        (Q.radiate_soft p g hn) ((Fold.braid ..).trans (h.fold g f hn hm)) i t J hj

end Vault
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
