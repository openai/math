module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Curl
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Camera.Trough

/-!
# Request markup

Pricing from per-near-bank radial probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point

open Terrain Supply Rates _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  {D : Dress} {m : Micro}


namespace Antenna

variable [GenericKit.{0}] [VelocityKit.{0}] (a : Antenna S B b f t)
  {θ α : ℝ} (h : a.s.Wears D) {i : a.I} (c : a.Center i)
  (client : Client b D) (s : Skating S f D (a.s.m D i) θ α)

local notation "micro" => a.s.m D i
local notation "Site'" => a.s.sites D i
local notation "Depth" => S.clock.Osc → ℝ

abbrev Pencil (j) :=
  Radial (a.ear i).vox.geo ((s.skater.raw t).bank B.rates s.skater.proj.g (some (s.right j)))

structure Stripe (u : ℝ) (near : Site' → Depth → Prop) (j : s.card.I) where
  pitch : ℝ
  range : pitch ∈ Set.Icc 0 (a.feeCap θ α s.card j.val)
  pen : a.Pencil s j
  fits : pen.Fits (a.sNet h c s.skater (s.right j)) micro s.skater.cap u
    (a.sEnergy s.skater (s.right j))
  live {x d} : near x d → pen.Live micro s.skater.cap u (a.sEcho s.skater (s.right j) x)
  accuracy {x d} : near x d →
    |pen.price micro (a.sEcho s.skater (s.right j) x) 1 - d j.val * pitch| ≤ u / s.skater.cap

structure Markup (u : ℝ) (near : Site' → Depth → Prop) where
  stripe (j) : a.Stripe h c s u near j

namespace Markup

variable {a h c s} {u : ℝ} {near : a.s.sites D i → (S.clock.Osc → ℝ) → Prop}
  (M : a.Markup h c s u near)

def pitch (j : S.clock.Osc) : ℝ :=
  if h : 0 < s.card.mass j then (M.stripe ⟨j,h⟩).pitch else 0

lemma range : M.pitch ∈ Set.Icc 0 (a.feeCap θ α s.card) := by
  constructor
  · intro j
    unfold pitch; split
    · exact (M.stripe _).range.1
    · exact le_rfl
  · intro j
    unfold pitch; split
    · exact (M.stripe _).range.2
    · rename_i e
      simp [feeCap, le_antisymm (not_lt.mp e) (s.card.nonneg j)]

lemma total (d : Depth) :
    ∑ j : s.card.I, d j.val * (M.stripe j).pitch = d ⬝ᵥ M.pitch := by
  have := s.card.sum (fun j => d j * M.pitch j) (by intro j hj; simp [pitch,hj])
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) this
  simp [pitch,j.prop]

def tests : (s.skater.raw t).Tests (a.choir i) s.skater.proj.g
  | none => .sparse .empty
  | some (.inl y) => .sparse (a.sNet h c s.skater (s.skater.left y))
  | some (.inr j) => .radial (a.sNet h c s.skater (s.right j)) (M.stripe j).pen

lemma net (k) : (M.tests (some k)).net =
    s.skater.panel.shot.cloud (o := a.ear i) c (s.skater.raw t) k := by
  rw [a.sprig_eq h]
  cases k <;> rfl

lemma tests_fit
    (fine : s.skater.panel.shot.Fine (o := a.ear i) c (s.skater.raw t) s.skater.cap
      (a.s.m D i).coarse) :
    (s.skater.raw t).TestsFit (a.choir i) micro s.skater.cap u M.tests := by
  rintro (_|k)
  · exact ⟨Net.fits_empty .., fun _ h => by cases h⟩
  · constructor
    · rw [M.net]
      exact fine.fits k
    · rcases k with y | j
      · exact fun _ h => by cases h
      · rintro p e
        obtain rfl : (M.stripe j).pen = p := Option.some.inj e
        exact (M.stripe j).fits

def charge (x : Site') : Option s.skater.proj.g.Color → ℝ
  | some (.inr j) => (M.stripe j).pen.price micro (a.sEcho s.skater (s.right j) x) 1
  | _ => 0

lemma close {x d} (hx : near x d) :
    |∑ k, M.charge x k - d ⬝ᵥ M.pitch| ≤ Fintype.card s.card.I * (u / s.skater.cap) := by
  rw [Fintype.sum_option, s.skater.sum_bank,
    show M.charge x none = 0 from rfl,
    Finset.sum_eq_zero (f := fun y => M.charge x (some (s.skater.left y))) (fun _ _ => rfl),
    zero_add, zero_add, ← M.total, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum (fun j _ =>
    (M.stripe j).accuracy hx)).trans (by simp))

lemma low (x : Site') (k) :
    (M.tests k).Low micro s.skater.cap u
      ((s.skater.raw t).echo (a.choir i) s.skater.proj.g (a.film s.skater.proj x) k)
      (M.charge x k) := by
  rcases k with _ | (y | j)
  · exact Or.inl (.inl le_rfl)
  · exact Or.inl (.inl le_rfl)
  · exact Or.inr ⟨_,rfl,le_rfl⟩

omit [GenericKit] [VelocityKit] in
private lemma empty_sparse {K : LabelKit} {G : Geo K} {A : Lab K}
    (x : Echo G A) (m : Micro) (E δ) :
    (Net.empty.add x 0).Sparse m E δ := by
  let : Subsingleton (Net.empty.add x 0).Idx :=
    ⟨by
      rintro (_|y) (_|w)
      · rfl
      · cases w
      · cases y
      · cases y⟩
  refine ⟨max δ 0, le_max_left .., ?_, Glide.negative_single⟩
  rintro (_|y)
  · exact le_max_right ..
  · cases y

variable {air K n L client e X}
  (z : a.Glide h c client s.skater air K n L)
  (gl : a.Glazed c air s.rink e X)

include z gl in
lemma high {x d} (hx : near x d)
    (clear : a.ClearPass h c client s.skater K e X x) (k) :
    (M.tests k).High micro s.skater.cap u
      ((s.skater.raw t).energy (a.choir i) micro s.skater.proj.g k)
      ((s.skater.raw t).echo (a.choir i) s.skater.proj.g (a.film s.skater.proj x) k)
      (M.charge x k) := by
  rcases k with _ | (y | j)
  · exact ⟨empty_sparse .., le_rfl⟩
  · exact ⟨(z.far_sparse gl y).2 x clear, le_rfl⟩
  · exact ⟨(M.stripe j).live hx, le_rfl⟩

include z gl in
lemma terms {H fee : ℝ} (counter : Counter s.skater.cap u H)
    (margin : Fintype.card s.card.I * (u/s.skater.cap) + u/s.skater.cap ≤ fee)
    {optic : Optic (a.ear i) S (a.s.stock D i)}
    (watched : ∃ b, optic.Shows b ∧ s.request.Acts t c b)
    {Z : Type} (x : Z → Site') (claim : Z → ℝ → ℝ → Prop)
    (ok : ∀ y l h', claim y l h' →
      a.s.r.Allows D.hull n i (x y) ∧
      (l ≤ 0 ∨ ∃ d, near (x y) d ∧ l ≤ d ⬝ᵥ M.pitch - fee) ∧
      (H ≤ h' ∨ a.ClearPass h c client s.skater K e X (x y) ∧
        ∃ d, near (x y) d ∧ d ⬝ᵥ M.pitch + fee ≤ h')) :
    Insertion.Terms (fun y => Optic.image optic H (a.s.music D i (x y))) 1 H
      (a.s.stock D i).target ((a.s.stock D i).toll u) claim := by
  obtain ⟨b,shows,act⟩ := watched
  have hn := (div_nonneg counter.pos.le (Rates.rawCap_pos micro).le).trans counter.lower
  have fine := z.fine gl
  apply shows.terms
  refine fine.raw counter hn (M.tests_fit fine) M.net ?_ act
  intro y lo hi cl
  obtain ⟨allows,low,high⟩ := ok y lo hi cl
  refine ⟨z.shift.test _ allows, ?_, ?_⟩
  · rcases low with hl | ⟨d,nd,le⟩
    · exact Or.inl hl
    · refine Or.inr ⟨_, M.low (x y), ?_⟩
      linarith only [margin, le, (abs_le.mp (M.close nd)).1]
  · rcases high with hh | ⟨clear,d,nd,le⟩
    · exact Or.inl hh
    · refine Or.inr ⟨_, M.high z gl nd clear, ?_⟩
      linarith only [margin, le, (abs_le.mp (M.close nd)).2]

end Antenna.Markup
end OAI.NumberTheory.Langlands.LatticeModifications.Point
