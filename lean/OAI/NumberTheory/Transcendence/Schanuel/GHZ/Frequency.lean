module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.FourPoles

/-!
# GHZ painting

Conclusion `GHZ.paint` providing the single and crossing patches at
exact cost for cold template geometry.

Here we assemble the crossing patch by triangular changes of frequency
on the two sides, using spare taps in the mask supplies. Writes of the
same patch from both sides are local; at the interface we recover a
pair of ordinary masks, giving exact price; then interpolate.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PeriodRelations

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

open Presentation Tensor Tensor.Flat
open scoped Classical

variable {X Y : Type}

variable (c : Config X)

/-- Ordered as $(i,k,j,l)$ in the west input chart. -/
abbrev Freq (X : Type) := X × X × X × X

def stamp (z : Freq X) : Port X × Port X :=
  (post z.1 z.2.1, post z.2.2.1 (c.xor z.2.1 z.2.2.2))

def wave (p : X × X) (z : Freq X) :=
  c.phase p.1 (c.xor z.1 z.2.1) * c.phase p.2 (c.xor z.2.2.1 z.2.2.2)

lemma stamp_injective : Function.Injective (stamp c) := by
  let undo (t : Port X × Port X) :=
    (t.1.1.1, t.1.2.1, t.2.1.1, c.xor t.1.2.1 t.2.2.1)
  have h : Function.LeftInverse undo (stamp c) :=
    fun z => by simp [stamp, post, undo]
  exact h.injective

variable [Fintype X] [Nonempty X]

def image : Matrix (X × X) (Port X × Port X) ℂ :=
  Matrix.of fun p => draw (stamp c) (wave c p)

lemma image_surj : Surj (image c) := by
  refine phase_sub_surj (c.prod c) (fun p => stamp c (p.1,dark c,p.2,dark c)) ?_
  intro x p
  rw [image, Matrix.of_apply, draw_at (stamp_injective c)]
  simp [wave]

@[implicit_reducible] def cross (R a b u v : ℝ) : Tile (X × X) :=
  ⟨⟨(ground X R a u).prod (ground X R b v), image c, image_surj c⟩,
    pay X R a u + pay X R b v⟩

lemma read_cross (R a b u v : ℝ) (p : X × X) (g) :
    read ((cross c R a b u v).gen.mat p) g = ∑ z, wave c p z * g (stamp c z) :=
  read_draw ..

lemma cross_uniform (R a b u v : ℝ) : (cross c R a b u v).Uniform := by
  refine fixed_uniform (fun σ x i => draw_alg _ σ ?_ _)
  intro z
  rw [wave, map_mul, phase_alg, phase_alg]

variable {R a b u v : ℝ}

lemma cross_small (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) :
    (cross c R a b u v).rad ≤ R :=
  small_prod (small_ground ha hu) (small_ground hb hv)

def plainPair (z : Freq X) := (post z.1 z.2.1, post z.2.2.1 z.2.2.2)

lemma read_pair_spare (R a b u v e f e' f' : ℝ) (p : X × X) (g) :
    read (((spare c R a u e f).prod (spare c R b v e' f')).gen.mat p) g =
      ∑ z, wave c p z * g (plainPair z) := by
  simp only [read_prod, read_spare, Finset.mul_sum, ← mul_assoc,
    Fintype.sum_prod_type, wave, plainPair]

/-- Spare tap in first top row reaches second top endpoint. -/
def westMap (z : Port X × Port X) : Port X × Port X :=
  let k := z.1.2
  let l := z.2.2
  let t := c.xor k.2.2 l.1
  ((z.1.1,k.1,k.2.1,k.1), z.2.1,t,c.xor k.2.1 l.2.1,t)

lemma west_local (R a b u v : ℝ) :
    ((wiring X R a u a v).prod (ground X R b v)).net.Local
      ((ground X R a u).prod (ground X R b v)).net (westMap c) := by
  rintro _ _ _ ⟨⟨i,k,k',k''⟩,j,l,l',_⟩
  exact ⟨⟨i,k,k',k⟩,j, (fun h => congrArg₂ c.xor (k'' h) (l h)),
    (fun h => congrArg₂ c.xor (k' h) (l' h)),
    (fun h => congrArg₂ c.xor (k'' h) (l h))⟩

lemma print_west (R a b u v : ℝ) :
    Prints ((spare c R a u a v).prod (solo c R b v)) (cross c R a b u v) := by
  refine Prints.of _ rfl (west_local c R a b u v) ?_
  intro p g
  rw [read_cross, read_pair_spare]
  rfl

lemma print_tie (R a b u : ℝ) :
    Prints (cross c R a b u u) ((solo c R a u).prod (solo c R b u)) := by
  refine Prints.of _ rfl (west_local c R a b u u) ?_
  intro p g
  rw [read_cross, read_pair_spare]
  have e (z : Freq X) : westMap c (stamp c z) = plainPair z := by
    simp [stamp, plainPair, post, westMap]
  simp only [e]

/-! **The other direction.** Input frequencies $(i,l,j,k)$ with
respect to hubs $(x,x+y)$ and top temperatures $(v,u)$.
Output at bottom $(i+j,j)$, at top $(k+l,l)$. -/

def eastMap (z : Port X × Port X) : Port X × Port X :=
  let i := z.1.1
  let l := z.1.2
  let j := z.2.1
  let k := z.2.2
  let a := c.xor i.2.1 j.2.2
  let u := c.xor k.1 l.2.2
  (((c.xor i.1 j.1,a,a), (u,c.xor k.2.1 l.2.1,u)),
   ((j.1,j.2.1,j.2.1),(l.1,l.2.1,l.1)))

def turn (z : Freq X) : Freq X :=
  (c.xor z.1 z.2.2.1, c.xor z.2.2.2 z.2.1, z.2.2)

omit [Fintype X] [Nonempty X] in
lemma turn_involutive : Function.Involutive (turn c) :=
  fun z => by simp [turn]

omit [Fintype X] [Nonempty X] in
lemma east_stamp (z : Freq X) : eastMap c (plainPair z) = stamp c (turn c z) := by
  have cancel (k l : X) : c.xor (c.xor k l) k = l := by rw [c.xor_comm, c.xor_xor]
  simp [stamp, turn, eastMap, plainPair, post, cancel]

omit [Fintype X] [Nonempty X] in
lemma turn_wave (z : Freq X) (p : X × X) : wave c (c.shear p) z = wave c p (turn c z) := by
  obtain ⟨_,_⟩ := p
  simp [wave, turn]
  ring

lemma print_east (R a b u v : ℝ) :
    Prints (((spare c R a v a u).prod (spare c R b u a u)).rows c.shear)
      (cross c R a b u v) := by
  refine Prints.of (eastMap c) ?_ ?_ ?_
  · change pay X R a v + pay X R b u = pay X R a u + pay X R b v
    unfold pay; ring
  · rintro _ _ _ ⟨⟨⟨i,i',_⟩,l,l',l''⟩,⟨j,j',j''⟩,k,k',_⟩
    have a := fun h => congrArg₂ c.xor (i' h) (j'' h)
    have u := fun h => congrArg₂ c.xor (k h) (l'' h)
    exact ⟨⟨⟨(fun h => congrArg₂ c.xor (i h) (j h)),a,a⟩,
      u,(fun h => congrArg₂ c.xor (k' h) (l' h)),u⟩,⟨j,j',j'⟩,l,l',l⟩
  · intro p g
    rw [read_rows, read_pair_spare, read_cross]
    refine Fintype.sum_equiv (turn_involutive c).toPerm _ _ fun z => ?_
    exact congrArg₂ _ (turn_wave c z p) (congrArg g (east_stamp c z))

variable {w : Profile}

lemma cross_west (hw : w.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (huv : u ≤ v) :
    Supply w R (Tile.west c a b u v) (cross c R a b u v) :=
  (Supply.prod hw (spare_top c hw ha hu ⟨huv,(abs_le.mp hv).2⟩) (solo_supply c hw hb hv)).more
    (print_west ..)

lemma cross_east (hw : w.Tight)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (hab : a ≤ b) (huv : v ≤ u) :
    Supply w R (Tile.east c a b u v) (cross c R a b u v) :=
  ((Supply.prod hw (spare_top c hw ha hv ⟨huv,(abs_le.mp hu).2⟩)
    (spare_bot c hw hb hu ⟨(abs_le.mp ha).1,hab⟩)).rows c.shear).more (print_east ..)

lemma cross_income_le (hw : w.Tight) (s : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    income w s (cross c R a b u v) ≤ 0 := by
  rcases le_total u v with h|h
  · simpa [Tile.west, income_prod hw, signed_income c hw] using
      (cross_west c hw ha hb hu hv h).income_le hw s
  · simpa [Tile.east, income_rows hw, income_prod hw, signed_income c hw] using
      (cross_east c hw ha hb hu hv hab h).income_le hw s

def crossing (R : ℝ) (a b u v : Legs) : Patch (X × X) where
  port := Port X × Port X
  net := (groundLeg X R a u).prod (groundLeg X R b v)
  mat := image c
  surj := image_surj c
  pay := (pay X R a.1 u.1 + pay X R b.1 v.1, pay X R a.2 u.2 + pay X R b.2 v.2)

lemma crossing_tile (R : ℝ) (a b u v : Legs) (t : ℝ) :
    (crossing c R a b u v).tile t =
      cross c R (mix t a) (mix t b) (mix t u) (mix t v) := by
  simp only [Patch.tile, crossing]
  rw [Layout.map_prod, ground_map, ground_map,
    show mix t (pay X R a.1 u.1 + pay X R b.1 v.1, pay X R a.2 u.2 + pay X R b.2 v.2) =
      pay X R (mix t a) (mix t u) + pay X R (mix t b) (mix t v)
      from by simp only [pay, mix]; ring]
  rfl

lemma cross_income (hw : w.Tight) (hc : Score.Conic w) (s : Side)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    income w s (cross c R a b u v) = 0 := by
  refine le_antisymm (cross_income_le c hw s ha hb hu hv hab) ?_
  have mirror := cross_income_le c hw s ha hb hv hu hab
  have mid := income_mid hw hc s (crossing c R (a,a) (b,b) (u,v) (v,u))
  have eq : mix (1/2) (v,u) = mix (1/2) (u,v) := by rw [mix_mid, mix_mid]; simp [add_comm]
  simp only [crossing_tile, mix_fst, mix_snd, mix_diag, eq] at mid
  have bound : |mix (1/2) (u,v)| ≤ R := mix_bound ⟨by norm_num, by norm_num⟩ ⟨hu,hv⟩
  have tie := (print_tie c R a b (mix (1/2) (u,v))).income_le hw s
  rw [income_prod hw, solo_income c hw hc s ha bound, solo_income c hw hc s hb bound,
    add_zero] at tie
  linarith only [mirror,mid,tie]

lemma cross_covers (hw : w.Tight) (hc : Score.Conic w)
    (ha : |a| ≤ R) (hb : |b| ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R) (hab : a ≤ b) :
    (u ≤ v → Tile.Covers w R (cross c R a b u v) (Tile.west c a b u v)) ∧
      (v ≤ u → Tile.Covers w R (cross c R a b u v) (Tile.east c a b u v)) := by
  have cover {t} (h : Supply w R t (cross c R a b u v)) :=
    h.covers hw (fun s => cross_income c hw hc s ha hb hu hv hab)
      (cross_uniform c R a b u v) (cross_small c ha hb hu hv)
  exact ⟨fun h => cover (cross_west c hw ha hb hu hv h),
    fun h => cover (cross_east c hw ha hb hu hv hab h)⟩

end OAI.NumberTheory.Transcendence.Schanuel.GHZ.PhaseCost

namespace OAI.NumberTheory.Transcendence.Schanuel.GHZ
open Tensor.Flat PhaseCost

/-- Affine patch interface, including the two-chart crossing. -/
theorem paint {v : Profile} (hv : v.Tight) (hc : Score.Conic v) : RotationTree v := by
  constructor
  · intro X _ _ c R a b ha hb
    refine ⟨single c R a b, fun s hs => ?_⟩
    rw [single_tile]
    exact solo_covers c hv hc (mix_bound hs ha) (mix_bound hs hb)
  · intro X _ _ c R a b x y ha hb hx hy hab
    refine ⟨crossing c R a b x y, fun s hs => ?_⟩
    rw [crossing_tile]
    exact cross_covers c hv hc (mix_bound hs ha) (mix_bound hs hb)
      (mix_bound hs hx) (mix_bound hs hy) (mix_le hs hab)

end OAI.NumberTheory.Transcendence.Schanuel.GHZ
