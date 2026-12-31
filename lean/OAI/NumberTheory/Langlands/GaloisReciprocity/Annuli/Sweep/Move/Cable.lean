module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Move
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.Cut
public import OAI.NumberTheory.Langlands.BLine.HarmBasic

/-!
The cable domain: player moves inside a box, holes priced to merge.

We vary each mobile-peer contact by a pole potential harmonic off its poles.
(Sufficiently far from that peer this agrees with field point contact.)
Fresh at a hole, we are close to that peer; all other adjusted contacts are
unchanged. So this realizes a spike with ticket. Fresh at the outer vertex we reach
an exit. Fresh here just means on some residue branch.

There is no need to cut holes for finished non-peers: contacts with those
are held fixed on paper (regardless of proximity of actual players).
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Classical

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep

variable {p : ℕ} [Fact p.Prime] {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] {I : Type} [Fintype I] [Nonempty I]

namespace Move

open ArithmeticGeometry.Langlands

variable {R : Campaign p K I} (M : Move R) {k d : I} {y : K}

open BLine

def outer : Disk K :=
  ⟨M.b.x M.i, pRad p M.l, pRad_pos p _, R.val.full _ M.a.rat_l⟩

/-- A choice of merger poles and holes. -/
structure Cuts where
  q : I → Poles K
  hole : ∀ k, Fin (q k).count → Disk K
  near : ∀ k ∈ M.peers, ∀ j, Deep p (M.b.x k - (q k).center j) 1
  nice : ∀ k ∈ M.peers, ∀ j, Cut.Nice p (q k) (M.D k) j (hole k j)
  valid : ∀ k ∈ M.peers, ∀ y : K, BLine.pt y ∈ R.P.dom →
    (∀ j, y ≠ (q k).center j) → (q k).potential p y = M.D k →
    (R.P.start ≤ M.D k → Deep p (y - M.b.x k) R.P.start) → M.Ticket k y

lemma cuts [IsAlgClosed K] : Nonempty M.Cuts := by
  have : Nonempty (Poles K) := ⟨1, Nat.succ_pos _, fun _ => 0⟩
  have : Nonempty (Disk K) := ⟨M.outer⟩
  choose! q near merge using fun k (hk : k ∈ M.peers) =>
    R.test.merge _ M.a.top _ (M.a.dom (peer hk).1)
  choose! hole nice using fun k (hk : k ∈ M.peers) => Cut.nice R.val _ (near k hk) _
    (M.a.up.trans (M.D_gt hk).le) (M.D_rat hk)
  refine ⟨q, hole, near, nice, fun k hk y dom ne eq dep => ⟨dom, fun high rates => ?_⟩⟩
  exact merge k hk y dom ne (R.sound.agree _ M.a.top y _ dom (M.a.dom (peer hk).1) (dep high))
    _ rates (M.D_rat hk) eq

/-- Cable boundary conditions. -/
def Edge (φ : I → ℝ) (y : K) : Prop :=
  φ = M.exit ∧ M.Fresh y ∨ ∃ k ∈ M.peers, φ = M.spike k ∧ M.Ticket k y

structure Cable where
  box : Box K
  φ : K → I → ℝ
  center : pt (M.b.x M.i) ∈ box.set
  zero : φ (M.b.x M.i) = fun _ => 0
  domain : box.set ⊆ R.P.dom
  harm : ∀ k, HarmOn box.set (fun y => φ y k)
  bd : ∀ x ∈ box.bd, ∃ (e : Disk K) (v : I → ℝ), x = e.g ∧
    ∀ y, pt y ∈ e.opened → φ y = v ∧ M.Edge v y

namespace Cuts

variable {M} (c : M.Cuts)

def holes := M.peers.biUnion fun k => univ.image (c.hole k)

lemma mem {e : Disk K} : e ∈ c.holes ↔ ∃ k ∈ M.peers, ∃ j, c.hole k j = e := by
  simp [holes]

def φ (y : K) (k : I) : ℝ :=
  if k ∈ M.peers then (c.q k).potential p y - M.t else 0

lemma zero : c.φ (M.b.x M.i) = fun _ => 0 := by
  ext k
  rw [φ]
  split
  next hk => rw [Cut.fixed _ (c.near k hk) (M.a.sep_peer hk) M.a.tiny, sub_self]
  rfl

lemma φ_outer (h : M.Fresh y) : c.φ y = M.exit := by
  ext k
  rw [φ, exit]
  split
  next hk =>
    obtain ⟨hs, ne, e⟩ := peer hk
    have d := h.2 k hs ne
    rw [e, min_eq_left M.a.ordered] at d
    rw [Cut.fixed _ (c.near k hk) d (M.a.ordered.trans_lt M.a.tiny)]
  rfl

lemma outer_edge [IsAlgClosed K] :
    ∃ e : Disk K, M.outer.g = e.g ∧
      ∀ y, pt y ∈ e.opened → c.φ y = M.exit ∧ M.Edge M.exit y := by
  obtain ⟨e, r, s⟩ := Cut.branch M.outer (M.b.s.image M.b.x)
  refine ⟨e, r, fun y hy => ?_⟩
  obtain ⟨d, ds⟩ := s y hy
  rw [dist_eq_norm] at d
  have h : M.Fresh y := ⟨d, fun k hk ne =>
    Cut.fresh (M.a.sep M.a.live hk ne.symm) (ds _ (mem_image_of_mem _ hk))⟩
  exact ⟨c.φ_outer h, .inl ⟨rfl, h⟩⟩

lemma φ_hole (hk : k ∈ M.peers) (pot : (c.q k).potential p y = M.D k)
    {s : ℝ} (hs : M.t < s) (dep : Deep p (y - M.b.x k) s) :
    c.φ y = M.spike k := by
  ext d
  rcases eq_or_ne d k with rfl | ne
  · rw [φ, ite_eq_left hk, pot, spike, ite_eq_left rfl]
  rw [spike, ite_eq_right ne, φ]
  split
  next hd =>
    have h := M.a.sep (peer hk).1 (peer hd).1 ne.symm
    rw [M.a.row hk (peer hd).1, (peer hd).2.2] at h
    rw [Cut.fixed _ (c.near d hd) (Cut.move h dep hs) M.a.tiny, sub_self]
  rfl

lemma hole_edge (hk : k ∈ M.peers) (j) :
    ∃ e : Disk K, (c.hole k j).g = e.g ∧
      ∀ y, pt y ∈ e.opened → c.φ y = M.spike k ∧ M.Edge (M.spike k) y := by
  obtain ⟨e, r, spec⟩ := (c.nice k hk j).boundary
  refine ⟨e, r, fun y hy => ?_⟩
  obtain ⟨dy, ne, pot⟩ := spec y hy
  have hs := lt_min (M.D_gt hk) M.a.tiny
  have dep : Deep p (y - M.b.x k) (min (M.D k) 1) :=
    (dy.mono (min_le_left _ _)).trans ((c.near k hk j).symm.mono (min_le_right _ _))
  refine ⟨c.φ_hole hk pot hs dep, .inr ⟨k, hk, rfl, c.valid k hk y ?_ ne pot
    (fun h => dep.mono (le_min h R.tiny.le))⟩⟩
  apply M.a.domain
  rw [pt_apply, dist_eq_norm]
  exact ((dep.mono hs.le).trans (M.a.sep_peer hk).symm.deep).mono M.a.ordered

def set : Set (BLine K) :=
  {x | x (M.b.x M.i) ≤ pRad p M.l ∧ ∀ e ∈ c.holes, e.r ≤ x e.c}

lemma place {e} (he : e ∈ c.holes) :
    e.r ≤ dist e.c (M.b.x M.i) ∧ dist e.c (M.b.x M.i) ≤ pRad p M.l := by
  obtain ⟨k, hk, j, rfl⟩ := c.mem.mp he
  have h := c.nice k hk j
  have d := Cut.move (M.a.sep_peer hk).symm (c.near k hk j).symm M.a.tiny
  rw [h.center, dist_eq_norm, d.norm_eq]
  exact ⟨h.radius.trans (pRad_le_pRad.mpr (M.D_gt hk).le), pRad_le_pRad.mpr M.a.ordered⟩

lemma center : pt (M.b.x M.i) ∈ c.set := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [pt_apply, dist_self]
    exact pRad_nonneg _ _
  rw [pt_apply, dist_comm]
  exact (c.place he).1

lemma avoids (hk : k ∈ M.peers) (j) (x) (hx : x ∈ c.set) :
    0 < x ((c.q k).center j) := by
  rw [← (c.nice k hk j).center]
  exact (c.hole k j).pos.trans_le (hx.2 _ (c.mem.mpr ⟨k, hk, j, rfl⟩))

end Cuts

lemma harm_mul {x : BLine K} {f : K → ℝ} (h : HarmAt x f) (r : ℝ) :
    HarmAt x (fun y => f y * r) := by
  simpa only [mul_comm r] using h.const_mul r

lemma harm_div {x : BLine K} {f : K → ℝ} (h : HarmAt x f) (r : ℝ) :
    HarmAt x (fun y => f y / r) := by
  simpa only [div_eq_mul_inv] using harm_mul h r⁻¹

lemma Cuts.harm {M : Move R} (c : M.Cuts) (k) : HarmOn c.set (fun y => c.φ y k) := by
  intro x hx
  by_cases hk : k ∈ M.peers
  · simp only [Cuts.φ, ite_eq_left hk, Poles.potential]
    exact (harm_div (HarmAt.sum fun j _ =>
      (harm_div (harmAt_log_dist (c.avoids hk j x hx)) (Real.log p)).neg) _).sub (harmAt_const _)
  simp only [Cuts.φ, ite_eq_right hk]
  exact harmAt_const _

lemma cable [IsAlgClosed K] : Nonempty M.Cable := by
  obtain ⟨c⟩ := M.cuts
  obtain ⟨b, outer, holes, set⟩ := Box.exists_of_holes M.outer c.holes fun _ he =>
    ⟨(c.place he).2, (c.place he).1.trans (c.place he).2⟩
  change b.set = c.set at set
  refine ⟨b, c.φ, set.symm ▸ c.center, c.zero, ?_, fun k => set.symm ▸ c.harm k, ?_⟩
  · rw [set]
    exact fun x hx => M.a.domain x hx.1
  intro x hx
  rcases b.mem_bd.mp hx with rfl | ⟨d, hd, rfl⟩
  · rw [outer]
    obtain ⟨e, h, s⟩ := c.outer_edge
    exact ⟨e, _, h, s⟩
  obtain ⟨k, hk, j, rfl⟩ := c.mem.mp (holes hd)
  obtain ⟨e, h, s⟩ := c.hole_edge hk j
  exact ⟨e, _, h, s⟩

end Move

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep
