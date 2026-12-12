module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.TensorCost
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade

/-!
# Supplying a single mask

Includes the copy tensors
for curtain and coupons.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

variable {v : Profile} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]

lemma charge_copy (hv : v.Tight) {L : Layout Plane Y} (s : Finset Plane) (hs : s.Nonempty)
    (f : X → Y) (h : ∀ p i j, L.rel p (f i) (f j) ↔ (p ∈ s → i = j)) :
    charge v L (draw f 1) = width s * size X := by
  rw [charge_copy' _ _ hs f h, hv.overhead]

variable {a b e f R : ℝ}

lemma span (s : Finset ℝ) (ha : a ∈ s) (hb : b ∈ s)
    (h : ∀ x ∈ s, a ≤ x ∧ x ≤ b) : width (s.image wall) = b - a := by
  have hs : s.Nonempty := ⟨_,ha⟩
  rw [width_wall hs]
  congr 1
  · exact le_antisymm (h _ (s.max'_mem hs)).2 (s.le_max' _ hb)
  · exact le_antisymm (s.min'_le _ ha) (h _ (s.min'_mem hs)).1

variable (X)
open Filter Topology

lemma curtain_income (hv : v.Tight) (side : Side) (hab : a ≤ b) :
    income v side (Tile.curtain X a b) = 0 := by
  let s : Finset ℝ := {a,b}
  have hs : s.Nonempty := by simp [s]
  have W := span (a := a) (b := b) s (by simp [s]) (by simp [s]) (by simp [s,hab])
  let t := Tile.curtain X a b
  have pay : width (s.image wall) / 2 * size X + t.pay = 0 := by rw [W]; exact add_neg_cancel _
  refine tendsto_nhds_unique (tendsto_net hv _ _) ?_
  rw [← pay]
  refine (((side.tends_hub_width hs).mul_const _).add_const _).congr fun h => ?_
  let pick (x : X) := (x,x,x)
  have vec : ThermalPrice.vec t.gen.mat = draw pick 1 := by
    apply read_ext
    intro g
    unfold t
    simp_rw [read_vec, read_curtain, read_emit]
    rfl
  change _ = net v side t _
  rw [net, vec, sub_mul,
    charge_copy hv (insert (side.hub h) (s.image wall)) (by simp) pick]
  intro p i j
  change ((Layout.atom _ _).prod (((PortLayout.atom a X).prod (PortLayout.atom b X)).bank)).rel _ _ _ ↔ _
  rw [PortLayout.prod_bank, PortLayout.atom_bank, PortLayout.atom_bank]
  simp [pick, s, or_imp]

variable {X} (c : Config X)

lemma signed_income (hv : v.Tight) (side : Side) (a b : ℝ) :
    income v side (Tile.signed c a b) = 0 := by
  rw [Tile.signed]
  split
  · exact curtain_income X hv side (by assumption)
  · rename_i h
    rw [income_wing, curtain_income X hv side (le_of_not_ge h)]

/-! **Tapped coupon**: shared four times on [a,b]. -/
variable (X)

@[implicit_reducible] def digitPhase (a b e f : ℝ) : Tile Unit where
  gen :=
    { portLayout := (PortLayout.atom a X).prod ((PortLayout.atom b X).prod
        ((PortLayout.atom e X).prod (PortLayout.atom f X)))
      mat := Matrix.of fun _ => draw (fun x => (x,x,x,x)) 1
      surj := surj_unit (draw_one_ne _) }
  pay := -((b-a) * size X)

lemma read_spool (a b e f : ℝ) (g) :
    read ((digitPhase X a b e f).gen.mat ()) g = ∑ x, g (x,x,x,x) :=
  read_emit _ _

lemma coupon_spool (hv : v.Tight)
    (ha : -R ≤ a) (hb : b ≤ R) (he : a ≤ e ∧ e ≤ b) (hf : a ≤ f ∧ f ≤ b) :
    Coupon v R (digitPhase X a b e f) := by
  have hab := he.1.trans he.2
  constructor
  · let s : Finset ℝ := {a,b,e,f}
    have hs : s.Nonempty := by simp [s]
    have W := span (a := a) (b := b) s (by simp [s]) (by simp [s]) (by simp [s,hab,he,hf])
    let pick (x : X) := ((),x,x,x,x)
    have vec : ThermalPrice.vec (digitPhase X a b e f).gen.mat = draw pick 1 := by
      apply read_ext
      intro g
      rw [read_vec, Fintype.sum_unique]
      exact (read_spool ..).trans (read_emit ..).symm
    intro side
    refine tendsto_nhds_unique (tendsto_net hv _ _) (tendsto_const_nhds.congr fun h => ?_)
    rw [net, vec, charge_copy hv _ (hs.image wall) pick, W, size_unit, mul_zero, sub_zero]
    · exact (add_neg_cancel _).symm
    · intro p i j
      simp [PortLayout.scene, digitPhase, PortLayout.prod_bank, PortLayout.atom_bank, pick, s, or_imp]
  · refine fixed_uniform (fun σ x i => draw_alg _ σ ?_ _)
    simp
  · exact small_prod (small_atom (abs_le.mpr ⟨ha,hab.trans hb⟩)) (small_prod
      (small_atom (abs_le.mpr ⟨ha.trans hab,hb⟩)) (small_prod
      (small_atom (abs_le.mpr ⟨ha.trans he.1,he.2.trans hb⟩))
      (small_atom (abs_le.mpr ⟨ha.trans hf.1,hf.2.trans hb⟩))))

/-! ## Single mask with a spare tap per frequency -/

abbrev Tap (X : Type) := X × X × X
abbrev Port (X : Type) := Tap X × Tap X

def tri {S : Type} (a b e : S) : Layout S (Tap X) :=
  (Layout.atom a X).prod ((Layout.atom b X).prod (Layout.atom e X))

def web {S : Type} (lo hi a b e f : S) : Layout S (Port X) :=
  (tri X lo a e).prod (tri X b hi f)

@[implicit_reducible] def wiring (R a b e f : ℝ) : PortLayout :=
  ((PortLayout.atom (-R) X).prod ((PortLayout.atom a X).prod (PortLayout.atom e X))).prod
    ((PortLayout.atom b X).prod ((PortLayout.atom R X).prod (PortLayout.atom f X)))

def pay (R a b : ℝ) := -((2*R + (a-b)/2) * size X)

variable {X}

def post (i j : X) : Port X := ((i,i,i),(j,j,j))

def face : Matrix X (Port X) ℂ :=
  Matrix.of fun x => draw (Function.uncurry post) (fun p => c.phase x (c.xor p.1 p.2))

lemma face_surj : Surj (face c) := by
  refine phase_sub_surj c (fun i => Function.uncurry post (i,dark c)) ?_
  intro x i
  rw [face, Matrix.of_apply, draw_at]
  · simp
  · rintro ⟨_,_⟩ ⟨_,_⟩
    simp [post]

@[implicit_reducible] def spare (R a b e f : ℝ) : Tile X :=
  ⟨⟨wiring X R a b e f, face c, face_surj c⟩, pay X R a b⟩

omit [Nonempty X] in
lemma read_face (x : X) (g) :
    read (face c x) g = ∑ i, ∑ j, c.phase x (c.xor i j) * g (post i j) := by
  change read (draw _ _) _ = _
  rw [read_draw, Fintype.sum_prod_type]
  rfl

lemma read_spare (R a b e f : ℝ) (x : X) (g) :
    read ((spare c R a b e f).gen.mat x) g =
      ∑ i, ∑ j, c.phase x (c.xor i j) * g (post i j) :=
  read_face ..

/-! ## Printing -/

def snip (z : X × X × X × X) : Tap X := (z.1, z.2.1, z.2.2.1)

lemma spare_pos (hv : v.Tight)
    (hab : a ≤ b) (he : -R ≤ e ∧ e ≤ a) (hf : b ≤ f ∧ f ≤ R) :
    Supply v R (Tile.signed c a b) (spare c R a b e f) := by
  rw [Tile.signed, ite_eq_left hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl (hab.trans (hf.1.trans hf.2)) he he)
    (coupon_spool X hv (he.1.trans (he.2.trans hab)) le_rfl hf hf), ?_⟩
  refine ⟨?_, (fun z => (snip z.2.1, snip z.2.2)), (fun z =>
    c.phase z.1.1 z.2.1.2.1 * c.phase z.1.2 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.curtain, digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨_, ⟨i,j,k,_⟩, l,m,n,_⟩
    exact ⟨⟨i,j,k⟩, l,m,n⟩
  · refine Layout.Pure.mul (Layout.At.pure (s := a) ?_) (Layout.At.pure (s := b) ?_)
    · exact fun _ _ h => congrArg₂ c.phase (h.1.1 rfl) (h.2.1.2.1 rfl)
    · exact fun _ _ h => congrArg₂ c.phase (h.1.2 rfl) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain, read_beside, read_spool, read_spare]
    simp_rw [read_spool, Config.phase_xor']
    rfl

def stitch (z i j : X) : ℂ :=
  if z = c.xor i j then Real.sqrt (Fintype.card X) else (0 : ℂ)

lemma sum_stitch (x : X) (g : X → X → X → ℂ) :
    (∑ z, (c.phase x z / Real.sqrt (Fintype.card X)) *
      ∑ i, ∑ j, stitch c z i j * g z i j) =
      ∑ i, ∑ j, c.phase x (c.xor i j) * g (c.xor i j) i j := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h : (Real.sqrt (Fintype.card X) : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt (Fintype.card X) ≠ 0 by positivity)
  simp [stitch, ← mul_assoc, div_mul_cancel₀ _ h]

/-- With extra top tap. -/
lemma spare_top (hv : v.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hf : b ≤ f ∧ f ≤ R) :
    Supply v R (Tile.signed c a b) (spare c R a b a f) := by
  rw [abs_le] at ha hb
  by_cases hab : a ≤ b
  · exact spare_pos c hv hab ⟨ha.1,le_rfl⟩ hf
  rw [Tile.signed, ite_eq_right hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl hb.2 ⟨hb.1,le_rfl⟩ ⟨hb.1,le_rfl⟩)
    (coupon_spool X hv hb.1 le_rfl hf ⟨le_of_not_ge hab,ha.2⟩), ?_⟩
  refine ⟨?_, (fun z =>
    let i := c.xor z.1.2 z.2.2.2.2.2
    ((z.2.1.1,i,i),snip z.2.2)),
    (fun z => stitch c z.1.1 z.2.1.2.1 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.wing, Tile.push, Tile.curtain,
      digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨⟨_,z⟩, ⟨i,_⟩, j,k,l,m⟩
    exact ⟨⟨i, (fun h => congrArg₂ c.xor (z h) (m h)), (fun h => congrArg₂ c.xor (z h) (m h))⟩,
      j,k,l⟩
  · refine Layout.At.pure (s := b) ?_
    intro _ _ h
    exact congr (congrArg₂ (stitch c) (h.1.1 rfl) (h.2.1.2.1 rfl)) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain_wing, read_spare]
    simp_rw [read_beside, read_spool]
    refine (sum_stitch c x (fun z i j =>
      g ((i, c.xor z j, c.xor z j),(j,j,j)))).trans ?_
    simp only [xor_xor', post]

/-- With extra bottom tap. -/
lemma spare_bot (hv : v.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (he : -R ≤ e ∧ e ≤ a) :
    Supply v R (Tile.signed c a b) (spare c R a b e b) := by
  rw [abs_le] at ha hb
  by_cases hab : a ≤ b
  · exact spare_pos c hv hab he ⟨le_rfl,hb.2⟩
  rw [Tile.signed, ite_eq_right hab]
  refine ⟨_, Coupon.beside hv
    (coupon_spool X hv le_rfl ha.2 he ⟨hb.1,le_of_not_ge hab⟩)
    (coupon_spool X hv ha.1 le_rfl ⟨le_rfl,ha.2⟩ ⟨le_rfl,ha.2⟩), ?_⟩
  refine ⟨?_, (fun z =>
    let j := c.xor z.2.1.2.2.2 z.1.1
    (snip z.2.1,(j,z.2.2.2.1,j))),
    (fun z => stitch c z.1.2 z.2.1.2.1 z.2.2.1), ?_, ?_, ?_⟩
  · simp only [Tile.beside, Tile.rows, Tile.prod, Tile.wing, Tile.push, Tile.curtain,
      digitPhase, spare, pay, size]
    ring
  · rintro _ _ _ ⟨⟨z,_⟩, ⟨i,k,l,m⟩, _,j,_⟩
    exact ⟨⟨i,k,l⟩, (fun h => congrArg₂ c.xor (m h) (z h)), j,
      (fun h => congrArg₂ c.xor (m h) (z h))⟩
  · refine Layout.At.pure (s := a) ?_
    intro _ _ h
    exact congr (congrArg₂ (stitch c) (h.1.2 rfl) (h.2.1.2.1 rfl)) (h.2.2.1 rfl)
  · intro x g
    rw [read_beside, read_curtain_wing, read_spare]
    simp_rw [read_beside, read_spool]
    refine (sum_stitch c x (fun z i j =>
      g ((i,i,i),(c.xor i z, j, c.xor i z)))).trans ?_
    simp only [Config.xor_xor, post]

/-! ## The single patch -/

abbrev solo (R a b : ℝ) : Tile X := spare c R a b a b

lemma solo_supply (hv : v.Tight) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    Supply v R (Tile.signed c a b) (solo c R a b) :=
  spare_top c hv ha hb ⟨le_rfl,(abs_le.mp hb).2⟩

lemma solo_uniform (R a b : ℝ) : (solo c R a b).Uniform := by
  refine fixed_uniform (fun σ x i => draw_alg _ σ (fun _ => phase_alg c ..) _)

/-- PortLayout of solo patch, reusable in crossing. -/
@[implicit_reducible] def ground (X : Type) [Fintype X] [Nonempty X] (R a b : ℝ) : PortLayout :=
  wiring X R a b a b

lemma small_ground (ha : |a| ≤ R) (hb : |b| ≤ R) : (ground X R a b).rad ≤ R := by
  have h : |R| ≤ R := (abs_of_nonneg ((abs_nonneg _).trans ha)).le
  have h' : |-R| ≤ R := (abs_neg _).trans_le h
  exact small_prod
    (small_prod (small_atom h') (small_prod (small_atom ha) (small_atom ha)))
    (small_prod (small_atom hb) (small_prod (small_atom h) (small_atom hb)))

/-- Affine layout. -/
def groundLeg (X : Type) (R : ℝ) (a b : Legs) : Layout Legs (Port X) :=
  web X (-R,-R) (R,R) a b a b

lemma ground_map (R : ℝ) (a b : Legs) (t : ℝ) :
    (groundLeg X R a b).map (mix t) = (ground X R (mix t a) (mix t b)).net := by
  simp only [groundLeg, web, tri, Layout.map_prod, Layout.map_atom, mix_diag]
  rfl

def single (R : ℝ) (a b : Legs) : Patch X where
  port := Port X
  net := groundLeg X R a b
  mat := face c
  surj := face_surj c
  pay := (pay X R a.1 b.1, pay X R a.2 b.2)

lemma single_tile (R : ℝ) (a b : Legs) (t : ℝ) :
    (single c R a b).tile t = solo c R (mix t a) (mix t b) := by
  simp only [single, Patch.tile]
  rw [ground_map,
    show mix t (pay X R a.1 b.1, pay X R a.2 b.2) =
      pay X R (mix t a) (mix t b) from by simp only [mix, pay]; ring]
  rfl

lemma solo_small (ha : |a| ≤ R) (hb : |b| ≤ R) : (solo c R a b).rad ≤ R := by
  have eq : (solo c R a b).gen.portLayout = ground X R a b := rfl
  rw [Tile.rad, eq]
  exact small_ground ha hb

lemma solo_income_le (hv : v.Tight) (side : Side) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) ≤ 0 :=
  ((solo_supply c hv ha hb).income_le hv side).trans_eq (signed_income c hv side a b)

lemma solo_income_of_center (hv : v.Tight) (hc : Score.Conic v) (side : Side)
    (center : 0 ≤ income v side (solo c R 0 0)) (ha : |a| ≤ R) (hb : |b| ≤ R) :
    income v side (solo c R a b) = 0 := by
  have mid := income_mid hv hc side (single c R (a,-a) (b,-b))
  rw [single_tile, single_tile, single_tile, mix_fst, mix_fst, mix_snd, mix_snd,
    mix_mid, mix_mid] at mid
  simp only [add_neg_cancel, zero_div] at mid
  have mirror := solo_income_le c hv side ((abs_neg a).trans_le ha) ((abs_neg b).trans_le hb)
  refine le_antisymm (solo_income_le c hv side ha hb) ?_
  linarith only [mid, mirror, center]
