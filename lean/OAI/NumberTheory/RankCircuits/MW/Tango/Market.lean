module
public import OAI.NumberTheory.RankCircuits.MW.Tango.Burst

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Tango

open scoped OAI.NumberTheory.RankCircuits.Tally
open Finset Axis

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : Finset ι}
  {X : Type*} [PseudoMetricSpace X]

/-- A pole indicates our choice of spectral direction, among
individual columns and sums or differences of two. -/
inductive Pole (ι : Type)
  | single (i : ι)
  | plus (i j : ι) (h : i ≠ j)
  | minus (i j : ι) (h : i ≠ j)

def Pole.vec : Pole ι → ι → ℤ
  | .single i => Pi.single i 1
  | .plus i j _ => Pi.single i 1 + Pi.single j 1
  | .minus i j _ => Pi.single i 1 - Pi.single j 1

/-- A mark matrix. The row index is the column (site for marking).
The column index is the label-space coordinate. -/
abbrev Mark (ι : Type) := ι → ι → ℝ

/-- Mark from shifting by label z at the pole. -/
def push (L : Pole ι) (z : ι → ℝ) : Mark ι :=
  fun i j => L.vec i * z j

lemma push_neg (L : Pole ι) (z : ι → ℝ) :
    push L (-z) = -push L z := by
  ext i j
  simp [push]


lemma push_smul (L : Pole ι) (z : ι → ℝ) (t : ℝ) :
    push L (t • z) = t • push L z := by
  ext i j
  simp only [push, Pi.smul_apply, smul_eq_mul]
  cash

lemma mass_smul (t : ℝ) (z : ι → ℝ) :
    mass (t • z) = t^2 * mass z := by
  unfold mass; focus_sum; intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  cash

/-- Label with entries in R/2. -/
def Admits (R : Subring ℝ) (z : ι → ℝ) : Prop := ∀ j, 2*z j ∈ R

def Valid (R : Subring ℝ) (W : Mark ι) : Prop := ∀ i, Admits R (W i)

variable {R : Subring ℝ} {W W' : Mark ι} {z : ι → ℝ}

lemma Admits.of_in (hz : ∀ j, z j ∈ R) : Admits R z :=
  fun j => R.mul_mem (by exact ofNat_mem R 2) (hz j)

lemma Admits.neg (hz : Admits R z) : Admits R (-z) := by
  intro j; rw [Pi.neg_apply, mul_neg]
  exact R.neg_mem (hz j)

lemma Admits.unit (n : ι) : Admits R (unit n) := by
  refine of_in fun j => ?_
  rw [Tango.unit, Pi.single_apply]; split; exact R.one_mem; exact R.zero_mem

lemma Admits.zero : Admits R (0 : ι → ℝ) :=
  of_in fun _ => R.zero_mem

lemma Admits.smul (hz : Admits R z) {t : ℝ} (ht : t ∈ R) : Admits R (t • z) := by
  intro j; rw [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  exact R.mul_mem ht (hz j)

lemma Admits.push (hz : Admits R z) (L : Pole ι) : Valid R (push L z) := by
  intro i j; rw [Tango.push, mul_left_comm]
  exact R.mul_mem (intCast_mem R _) (hz j)

lemma Valid.zero : Valid R (0 : Mark ι) := fun _ => Admits.zero

lemma Valid.add (h : Valid R W) (h' : Valid R W') : Valid R (W+W') := by
  intro i j
  rw [Pi.add_apply, Pi.add_apply, mul_add]
  exact R.add_mem (h i j) (h' i j)

/-- Pointwise lower semicontinuous bound in an epigraph. -/
def NearLower (P : X → ℝ → Prop) (y : X) (p : ℝ) : Prop :=
  ∀ q, q < p → ∃ δ : ℝ, 0 < δ ∧ ∀ x h, P x h → dist y x < δ → q ≤ h

/-- Closed convex epigraph in a space with blending. -/
structure Epigraph (seg : X → X → ℝ → X) (P : X → ℝ → Prop) : Prop where
  nn : ∀ ⦃x h⦄, P x h → 0 ≤ h
  closed : ∀ x h, (∀ ε : ℝ, 0 < ε →
    ∃ y k, P y k ∧ dist x y < ε ∧ k < h + ε) → P x h
  convex : ∀ ⦃t x y h k⦄, 0 ≤ t → t ≤ 1 → P x h → P y k →
    P (seg x y t) ((1-t)*h + t*k)

/-- Test shift price at a regular point. -/
def Bid (R : Subring ℝ) (Reg : X → Prop) (Price : Mark ι → X → ℝ → Prop)
    (W : Mark ι) (L : Pole ι) (z : ι → ℝ) (x : X) (h : ℝ) : Prop :=
  Admits R z ∧ Reg x ∧ Price (W + push L z) x h

/-- Market-level axioms for obtaining mixed tango support. -/
structure Market (ι : Type) [Fintype ι] [DecidableEq ι] (X : Type*) [PseudoMetricSpace X] where
  R : Subring ℝ
  fine : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < (n:ℝ) ∧ (n:ℝ)⁻¹ ∈ R ∧ (n:ℝ)⁻¹ < ε
  seg : X → X → ℝ → X
  cat : ∀ x y z t, 0 ≤ t → t ≤ 1 → dist z (seg x y t) ^ 2 ≤
    (1-t)*dist z x ^ 2 + t*dist z y ^ 2 - t*(1-t)*dist x y ^ 2
  joint : ∀ x y z u t, 0 ≤ t → t ≤ 1 →
    dist (seg x y t) (seg z u t) ^ 2 ≤ (1-t)*dist x z ^ 2 + t*dist y u ^ 2
  Reg : X → Prop
  Price : Mark ι → X → ℝ → Prop
  Energy : Pole ι → X → ℝ → Prop
  epi : ∀ ⦃W⦄, Valid R W → Epigraph seg (Price W)
  restore : ∀ ⦃W⦄, Valid R W → ∀ y, Reg y → ∀ t, 0 < t → ∀ x h, Price W x h →
    ∃ x' h', Reg x' ∧ Price W x' h' ∧
      t*h' + dist y x' ^ 2 / 2 ≤ t*h + dist y x ^ 2 / 2
  energy_nn : ∀ ⦃L x e⦄, Energy L x e → 0 ≤ e
  bg : ∀ ⦃W⦄, Valid R W → ∀ L y,
    Doublet y (Bid R Reg Price W L) (Price W) (Energy L)

namespace Market

variable {M : Market ι X} {L : Pole ι}
  {x y u : X} {J t h h' : ℝ}

/-- Ticket for spot finiteness. -/
structure Live (M : Market ι X) (W : Mark ι) (x : X) : Prop where
  val : Valid M.R W
  finite : ∃ h, M.Price W x h

/-- Spot price (with junk where the ticket doesn't hold). -/
def spot (M : Market ι X) (W : Mark ι) (x : X) : ℝ := sInf {h | M.Price W x h}

lemma up (v : Valid M.R W) (hx : M.Price W x h) (hh : h ≤ h') : M.Price W x h' :=
  (M.epi v).closed _ _ fun _ he => ⟨x, h, hx, by rwa [dist_self], by cash⟩

lemma spot_le (v : Valid M.R W) (hx : M.Price W x h) : M.spot W x ≤ h :=
  csInf_le ⟨0, fun _ hy => (M.epi v).nn hy⟩ hx

lemma Live.price (f : M.Live W x) : M.Price W x (M.spot W x) := by
  apply (M.epi f.val).closed
  intro ε he
  obtain ⟨p,hp,lt⟩ := exists_lt_of_csInf_lt (s := {h | M.Price W x h}) f.finite
    (by cash : M.spot W x < M.spot W x + ε)
  exact ⟨x,p,hp,by rwa [dist_self],lt⟩

lemma Live.nn (f : M.Live W x) : 0 ≤ M.spot W x := (M.epi f.val).nn f.price

lemma Live.nearLower (f : M.Live W x) : NearLower (M.Price W) x (M.spot W x) := by
  intro q hq
  by_contra! h
  have hh : M.Price W x q := by
    apply (M.epi f.val).closed
    intro ε he
    obtain ⟨p,k,hp,d,lt⟩ := h ε he
    exact ⟨p,k,hp,d,by cash⟩
  exact hq.not_ge (spot_le f.val hh)

/-- Recognize a blend. -/
structure Between (x u y : X) (t : ℝ) : Prop where
  nn : 0 ≤ t
  le : t ≤ 1
  fst : dist u x ^ 2 = t^2 * dist x y ^ 2
  snd : dist u y ^ 2 = (1-t)^2 * dist x y ^ 2

lemma on_seg (M : Market ι X) (hb : Between x u y t) :
    dist u (M.seg x y t) = 0 := by
  have hh := M.cat x y u t hb.nn hb.le
  rw [hb.fst,hb.snd] at hh
  cash

lemma carry (v : Valid M.R W) (hx : M.Price W x h) (d : dist y x = 0) : M.Price W y h := by
  apply (M.epi v).closed
  intro ε he
  exact ⟨x,h,hx,by cash,by cash⟩

lemma spot_blend (fx : M.Live W x) (fy : M.Live W y) (hb : Between x u y t) :
    M.spot W u ≤ (1-t)*M.spot W x + t*M.spot W y :=
  spot_le fx.val (carry fx.val ((M.epi fx.val).convex hb.nn hb.le fx.price fy.price)
    (M.on_seg hb))

/-- Energy and Koszul calibrated at a point. -/
structure Post (M : Market ι X) (y : X) (L : Pole ι) (J : ℝ) : Prop where
  reg : M.Reg y
  pos : 0 ≤ J
  near : NearLower (M.Energy L) y J
  koszul : ∀ W z p, Valid M.R W → Admits M.R z → M.Price W y p →
    ∃ h k, M.Price (W + push L z) y h ∧ M.Price (W + push L (-z)) y k ∧
      h + k ≤ 2*p + 2*mass z*J

lemma Post.add (p : M.Post y L J) (f : M.Live W y) (hz : Admits M.R z) :
    M.Live (W + push L z) y := by
  obtain ⟨_,_,h,_⟩ := p.koszul _ _ _ f.val hz f.price
  exact ⟨f.val.add (hz.push _), _, h⟩

lemma Post.lower (p : M.Post y L J) (f : M.Live W y) (hz : Admits M.R z)
    (hm : 0 < mass z)
    (h1 : M.Price (W + push L z) y h) (h2 : M.Price (W + push L (-z)) y h') :
    2*M.spot W y + 2*mass z*J ≤ h+h' := by
  by_contra! hlt
  obtain ⟨s,hs0,hs1⟩ := exists_between
    (by cash : (h+h'-2*mass z*J)/2 < M.spot W y)
  obtain ⟨q,hq0,hq1⟩ := exists_between
    (by cash : ((h+h')/2-s)/mass z < J)
  have gap : h+h' < 2*s+2*mass z*q := by cash
  obtain ⟨d,hd,gd⟩ := f.nearLower s hs1
  obtain ⟨e,he,ge⟩ := p.near q hq1
  obtain ⟨m,hm0,hm1⟩ : ∃ m : ℝ, 0 < m ∧ m*(h+h') < mass z*(min d e)^2 := by
    by_cases hh : 0 < h+h'
    · obtain ⟨m,pos,lt⟩ := exists_between
        (by cash only [hh,hd,he,hm] : 0 < mass z*(min d e)^2/(h+h'))
      exact ⟨m,pos,(lt_div_iff₀ hh).mp lt⟩
    exact ⟨1, by cash only, by cash only [hd,he,hm,hh]⟩
  obtain ⟨x,H,T,hH,hT,bg⟩ := M.bg f.val L y (fun _ : Unit => 1)
    (fun _ => z) (fun _ => y) (fun _ => h) (fun _ => h') m 2 (2*mass z)
    (fun _ => ⟨hz, p.reg, h1⟩) (fun _ => ⟨hz.neg, p.reg, h2⟩)
    (fun _ => by cash only) hm0 (by simp) (by simp) (by cash only) (by cash only [hm])
  simp [Qpair,Lmix,br_self] at bg
  have dx : dist y x < min d e := by
    have bound : (dist y x)^2 < (min d e)^2 := by
      cash only [bg,(M.epi f.val).nn hH,M.energy_nn hT,hm0,hm1,hm]
    cash only [bound,hd,he]
  cash only [bg,gap,gd x H hH (lt_min_iff.mp dx).1, ge x T hT (lt_min_iff.mp dx).2,hm0,hm,m*mass z]


lemma Post.parity (p : M.Post y L J) (f : M.Live W y) (hz : Admits M.R z) :
    M.spot (W + push L z) y + M.spot (W + push L (-z)) y =
    2*M.spot W y + 2*mass z*J := by
  by_cases hm : 0 < mass z
  · have f₁ := p.add f hz
    have f₂ := p.add f hz.neg
    refine le_antisymm ?_ (p.lower f hz hm f₁.price f₂.price)
    obtain ⟨_,_,h1,h2,h⟩ := p.koszul _ _ _ f.val hz f.price
    exact (add_le_add (spot_le f₁.val h1) (spot_le f₂.val h2)).trans h
  have zz : z = 0 := by
    ext i
    have : z i ^ 2 ≤ mass z := single_le_sum (f := fun j => z j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)
    rw [Pi.zero_apply]; cash
  have pe : push L z = 0 := by ext; simp [push,zz]
  rw [push_neg,pe,neg_zero,add_zero,zz,mass_zero]; cash only

def slope (M : Market ι X) (W : Mark ι) (y : X) (L : Pole ι) (z : ι → ℝ) (J : ℝ) : ℝ :=
  M.spot (W + push L z) y - M.spot W y - mass z*J

lemma Post.neg (p : M.Post y L J) (f : M.Live W y) (hz : Admits M.R z) :
    M.slope W y L (-z) J = -M.slope W y L z J := by
  unfold slope; rw [mass_neg]; cash [p.parity f hz]

lemma Post.quad (p : M.Post y L J) (f : M.Live W y) (hz : Admits M.R z) (n : ℕ) :
    M.spot (W + push L ((n:ℝ) • z)) y =
      M.spot W y + n*M.slope W y L z J + (n:ℝ)^2*mass z*J := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [push_smul]; simp
  | one =>
    rw [Nat.cast_one,one_smul]; cash unfold [slope]
  | more n hn hn' =>
    have s := p.parity (p.add f (hz.smul (natCast_mem M.R (n+1)))) hz
    have add :
        W + push L (((n+1:ℕ):ℝ) • z) + push L z =
        W + push L (((n+2:ℕ):ℝ) • z) := by
      rw [push_smul,push_smul]
      ext i j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      cash only
    have sub :
        W + push L (((n+1:ℕ):ℝ) • z) + push L (-z) =
        W + push L ((n:ℝ) • z) := by
      rw [push_smul,push_smul,push_neg]
      ext i j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.neg_apply]
      cash only
    rw [add,sub,hn,hn'] at s
    cash only [s]


lemma Post.slope_bound (p : M.Post y L J) (f : M.Live W y) (hz : Admits M.R z)
    {n : ℕ} (hn : 0 < (n:ℝ)) (hi : (n:ℝ)⁻¹ ∈ M.R) :
    |M.slope W y L z J| ≤ n*M.spot W y + (n:ℝ)⁻¹*(mass z*J) := by
  let w := (n:ℝ)⁻¹ • z
  have hw : Admits M.R w := hz.smul hi
  have bd : |M.slope W y L w J| ≤ M.spot W y + mass w * J := by
    cash -zeta only [p.parity f hw,(p.add f hw).nn,(p.add f hw.neg).nn] unfold [slope]
  have wz : (n:ℝ) • w = z := by
    unfold w
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  have eq : M.slope W y L z J = n*M.slope W y L w J := by
    conv_lhs => rw [← wz]
    rw [slope,p.quad f hw,mass_smul (n:ℝ) w]
    cash -zeta only
  rw [eq,abs_mul,abs_of_pos hn]
  refine (mul_le_mul_of_nonneg_left bd hn.le).trans_eq ?_
  unfold w
  rw [mass_smul]
  cash only [hn,(n:ℝ)⁻¹*(mass z*J)]

lemma slope_blend (fx : M.Live W x) (fy : M.Live W y) (fu : M.Live W u)
    (px : M.Post x L J) (py : M.Post y L J) (pu : M.Post u L J)
    (hb : Between x u y t) (hz : Admits M.R z) :
    M.slope W u L z J =
      (1-t)*M.slope W x L z J + t*M.slope W y L z J := by
  have one (w : ι → ℝ) (hw : Admits M.R w) :
      M.slope W u L w J ≤ (1-t)*M.slope W x L w J + t*M.slope W y L w J := by
    let gap := M.slope W u L w J - ((1-t)*M.slope W x L w J + t*M.slope W y L w J)
    by_contra! fail
    have pos : 0 < gap := sub_pos.mpr fail
    obtain ⟨n,hn⟩ := exists_nat_gt (((1-t)*M.spot W x + t*M.spot W y - M.spot W u)/gap)
    have nw := hw.smul (natCast_mem M.R n)
    have cv := spot_blend (px.add fx nw) (py.add fy nw) hb
    rw [pu.quad fu hw,px.quad fx hw,py.quad fy hw] at cv
    cash only [cv,(div_lt_iff₀ pos).mp hn]
  refine le_antisymm (one z hz) ?_
  have h := one _ hz.neg
  rw [pu.neg fu hz,px.neg fx hz,py.neg fy hz] at h
  cash only [h]

/-- Extend a tariff along a spatial axis by pinching at a
cheap cusp. The axis shift sees the same nominal J across
the witness triple (and its spot slope is therefore affine). -/
lemma extend (fx : M.Live W x) (px : M.Post x L J) (hz : Admits M.R z)
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ u y : X, Between x u y (1/2) ∧
      M.Price W u ε ∧ M.Price W y ε ∧ M.Post u L J ∧ M.Post y L J) :
    M.spot (W + push L z) x = M.spot W x + mass z*J := by
  suffices h : M.slope W x L z J = 0 by cash only [h] unfold [slope]
  by_contra ne
  let ε := |M.slope W x L z J| / 8
  have he : 0 < ε := by cash
  have cost : 0 ≤ mass z*J := mul_nonneg (mass_nonneg _) px.pos
  obtain ⟨n,hn,hi,hs⟩ := M.fine (ε / (mass z*J+1)) (by cash -zeta only [cost,he])
  have he' : (n:ℝ)⁻¹*(mass z*J) ≤ ε := by
    cash -zeta only [hn, (lt_div_iff₀ (by cash only [cost] : 0 < mass z*J+1)).mp hs]
  obtain ⟨u,y,hb,iu,iy,pu,py⟩ := cheap (ε / n) (by cash -zeta only [he,hn])
  have fu : M.Live W u := ⟨fx.val,_,iu⟩
  have fy : M.Live W y := ⟨fx.val,_,iy⟩
  cash only [pu.slope_bound fu hz hn hi,py.slope_bound fy hz hn hi,
    slope_blend fx fy fu px py pu hb hz,spot_le fu.val iu,spot_le fy.val iy,he,hn,he']

end Market
end OAI.NumberTheory.RankCircuits.MW.Tango
