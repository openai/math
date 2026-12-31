module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Cabin
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Two cabins on possibly different étale neighborhoods

With charges over a single base point, compare after passing to
a common neighborhood.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Lintel

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [ChartChow k]
  [ChernAPI k] {B T X Y : Space k}

/-- Model on an étale neighborhood of the origin, with charge. -/
def Seated (n : ℕ) (U : Set B.Pt) (c : CH B) (o : pt k ⟶ B) (r : ℝ)
    (a : X ⟶ B) (D L : Mark X) (q : ℝ) : Prop :=
  D.zeros ⊆ ptMap a ⁻¹' Set.range (ptMap o) ∧
  ∃ (T : Space k) (p : T ⟶ B) (s : pt k ⟶ T) (f : X ⟶ T) (z : CH X),
    PQPChart p ∧ IsPullback s (𝟙 _) p o ∧ a = f ≫ p ∧
    Cabin (ptMap p ⁻¹' U) (n+1) (etPull p c) f z ∧
    Charge n D (r • issue L.L) z q

variable [Good (pt k)] [CycleAPI k] [FlatAPI k] [TotalChowAPI k]
  [CarrierAPI k] [ChartDimAPI k] [ECyAPI k]
  {n : ℕ} {U : Set B.Pt} {c : CH B} {o : pt k ⟶ B} {r : ℝ} {D L : Mark X} {q : ℝ}

private lemma window (ho : ClosedImm o) (hB : PerfectQP B)
    {p : T ⟶ B} (hp : PQPChart p)
    {f : X ⟶ T} {z}
    (h : Cabin (ptMap p ⁻¹' U) (n+1) (etPull p c) f z)
    (e : Charge n D (r • issue L.L) z q)
    (sup : D.zeros ⊆ ptMap (f ≫ p) ⁻¹' Set.range (ptMap o))
    {T' W : Space k} {p' : T' ⟶ B} {s'} (hp' : PQPChart p') (hs' : IsPullback s' (𝟙 _) p' o)
    {v : W ⟶ T} {v'} (sq : IsPullback v v' p p') :
    ∃ (Z : Space k) (g : Z ⟶ W) (u : Z ⟶ X) (w : CH Z), u ≫ f = g ≫ v ∧
      Cabin (ptMap (v ≫ p) ⁻¹' U) (n+1) (etPull (v ≫ p) c) g w ∧
      Charge n (D.pull u) (r • issue (L.pull u).L) w q := by
  have hw := hp.domain.pullback hp'.domain hB.charted sq
  have ev := hp'.etale.base sq.flip
  let u := pb.fst f v
  let g := pb.snd f v
  have l := pb.isPullback f v
  rw [ptMap_comp', Set.preimage_comp, etPull_comp hw hp.domain hB ev hp.etale]
  have hz := h.extend l ⟨hw, ev⟩
  refine ⟨_, g, u, _, l.w, hz, ?_⟩
  rw [show (L.pull u).L = L.L.pull u from rfl, ← send_issue, ← map_smul]
  refine e.lift h.draft.pqp hz.draft.pqp (.inr ⟨ev.base l.flip, ?_, rfl⟩)

  intro F i hi
  obtain ⟨m, em⟩ := ho.exists_lift_of_dense hi.pqp.charted.reduced (i ≫ f ≫ p) (by
    apply dense_univ.mono
    intro x _
    rw [Set.mem_preimage, ptMap_comp]
    exact sup (hi.range.le ⟨_, rfl⟩))
  have t := (pb.isPullback i u).paste_vert (l.paste_vert sq)
  rw [← em] at t

  obtain ⟨_, d, -⟩ := split_pb t hs'.flip
  exact d.flip.isIso_snd_of_isIso

theorem Seated.compare [Well.Inputs k] [EulerOnAPI k]
    (ho : ClosedImm o) (hB : PerfectQP B)
    {a : X ⟶ B} {b : Y ⟶ B} {D' L' : Mark Y} {q'}
    (h : Seated n U c o r a D L q)
    (h' : Seated n U c o r b D' L' q')
    (tie : ∀ {Z} (u : Z ⟶ X) (v : Z ⟶ Y), u ≫ a = v ≫ b →
      Tie (ptMap (u ≫ a) ⁻¹' U) (D.pull u) (D'.pull v) (L.pull u) (L'.pull v)) :
    q' = q := by
  obtain ⟨sup, T, p, s, f, z, hp, hs, rfl, h, e⟩ := h
  obtain ⟨sup', T', p', s', f', z', hp', hs', rfl, h', e'⟩ := h'
  have sq := pb.isPullback p p'
  obtain ⟨_, g, u, _, l, K, Q⟩ := window ho hB hp h e sup hp' hs' sq
  obtain ⟨_, g', u', _, l', K', Q'⟩ := window ho hB hp' h' e' sup' hp hs sq.flip
  rw [← sq.w] at K'
  refine tandem_charge K K' Q Q' ?_
  rw [← Set.preimage_comp, ← ptMap_comp', Category.assoc,
    ← Category.assoc g, ← l]
  exact tie (pb.fst g g' ≫ u) (pb.snd g g' ≫ u') (by
    rw [Category.assoc, Category.assoc, ← Category.assoc u, l,
      ← Category.assoc u', l', Category.assoc g, sq.w,
      ← Category.assoc _ g, (pb.isPullback ..).w]
    rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
