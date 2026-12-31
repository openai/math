module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Chrome
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
public import OAI.NumberTheory.Langlands.LatticeModifications.Tints
import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Split
import OAI.NumberTheory.Langlands.LatticeModifications.VendorFlag

/-!
# Crossing ordinary and signed pages
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor

open scoped Ac
open Filter

open Supply Dust

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {L : Lens e U e'}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {T : Tray}
  {G : TFun K B.N} {G' : ∀ i, TFun K (B' i).N}
  (s : L.From G G')
  (d : Chart (E.mill T) G) (d' : ∀ i, Chart (E.mill T) (G' i))

/-- Compatibility inputs for charts on a fixed tray, across a lens. -/
structure Match (ζ : E.Glaze) : Prop where
  closed : L.Closed
  old : Chrome ζ d e.eval
  later : ∀ᶠ i in U.f, Chrome ζ (d' i) (e' i).eval
  pi {A} : A ⊆ T.badges → (L.clasp (s.cross _)).Tints
    (e.eval.map (d.π A)).ker (fun i => ((e' i).eval.map ((d' i).π A)).ker)
  cob {c : Cell Badge} : c.Fits T.badges → (L.clasp (s.cross _)).Tints
    (e.eval.map (d.cob c)).ker (fun i => ((e' i).eval.map ((d' i).cob c)).ker)

structure Link {X : B.N} {X' : ∀ i, (B' i).N}
    (x : L.Cross X X') (a : Slice X) (a' : ∀ i, Slice (X' i)) where
  v : L.Cross a.v (fun i => (a' i).v)
  down : L.Pas x v a.down (fun i => (a' i).down)
  up : L.Pas v x a.up (fun i => (a' i).up)

abbrev Page (A : Badges) :=
  Link (s.cross _) (d.base A) (fun i => (d' i).base A)

abbrev Shaft (c : Cell Badge) :=
  Link (s.cross _) (d.col c) (fun i => (d' i).col c)

variable {s d d'}

structure Face {c : Cell Badge} (r : Shaft s d d' c) where
  v : L.Cross (d.weave.v c) (fun i => (d' i).weave.v c)
  inc : L.Pas v r.v (d.weave.inc c) (fun i => (d' i).weave.inc c)
  retract : L.Pas r.v v (d.weave.retract c) (fun i => (d' i).weave.retract c)

variable {ζ : E.Glaze} (m : Match s d d' ζ)

include m

lemma Match.page {A : Badges} (ha : A ⊆ T.badges) : Nonempty (Page s d d' A) := by
  obtain ⟨X, f, hf, hg⟩ := m.old.positive ha
  have t : (L.clasp (s.cross _)).Tints (e.eval.map (d.base A).up).range
      (fun i => ((e' i).eval.map ((G' i).map f)).range) := by
    rw [hg]
    exact ((L.pas_iff_clasp ..).mp (s.map f)).tint_range L.scales.exact
  obtain ⟨v, down, up⟩ := Lens.Closed.split m.closed (s.cross _)
    (m.old.valid.quotient.split ha)
    (m.later.mono fun _ hi => hi.valid.quotient.split ha) t (m.pi ha) (by
      filter_upwards [m.later] with i hi
      obtain ⟨Y, g, hg', hk⟩ := hi.positive ha
      dsimp only
      rw [hk]
      exact ((ζ.pages T A).range ((G' i).toAF.seq (e' i).eval) hf hg').imp
        (fun k => ⟨k, le_rfl⟩) (fun k => ⟨k, le_rfl⟩))
  exact ⟨v, down, up⟩

lemma Match.face {c : Cell Badge} (r : Shaft s d d' c) (hc : c.Fits T.badges) :
    Nonempty (Face r) := by
  have t : (L.clasp r.v).Tints (e.eval.map (d.weave.inc c)).range
      (fun i => ((e' i).eval.map ((d' i).weave.inc c)).range) := by
    rw [m.old.range_inc hc]
    exact ((m.cob hc).push ((L.pas_iff_clasp ..).mp r.down) L.scales.exact).congr
      (m.later.mono fun _ hi => (hi.range_inc hc).symm)
  obtain ⟨X, f, hf, hg⟩ := m.old.negative hc
  have u : (L.clasp r.v).Tints (e.eval.map (d.weave.retract c)).ker
      (fun i => ((e' i).eval.map (((d' i).col c).up ≫ₐ (G' i).map f)).ker) := by
    rw [hg]
    exact ((L.pas_iff_clasp ..).mp (r.up.seq (s.map f))).tint_ker L.scales.exact
  obtain ⟨v, down, up⟩ := Lens.Closed.split m.closed r.v (m.old.valid.signed.split hc)
    (m.later.mono fun _ hi => hi.valid.signed.split hc) t u (by
      filter_upwards [m.later] with i hi
      obtain ⟨Y, g, hg', hk⟩ := hi.negative hc
      dsimp only
      let a := ((d' i).col c).up
      erw [hk, AF.map_seq _ a, Mor.ker_seq, AF.map_seq _ a, Mor.ker_seq]
      exact ((ζ.columns T c).ker ((G' i).toAF.seq (e' i).eval) hf hg').imp
        (fun k => ⟨le_rfl, Mor.pull_mono _ k⟩) (fun k => ⟨le_rfl, Mor.pull_mono _ k⟩))
  exact ⟨v, up, down⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Vendor
