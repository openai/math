module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch.Firing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fan.Dial
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tiara.Jewel
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Air

@[expose] public noncomputable section

/-!
## Room

Cash tuning and crew range.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Staffing

open FieldSetup Scope Quake Wall Insertion Pie Till Filter _root_.Topology


private lemma cash_sum {A : Type} [Fintype A] {f : A → ℝ} (h : ∀ i, Cash (f i)) :
    Cash (∑ i, f i) := by
  choose q hq using h
  exact ⟨∑ i, q i, by simp [hq]⟩

private lemma cash_point {A : Type} (i j : A) :
    Cash (point i j) := by
  classical
  rw [point_eq,Pi.single_apply]
  split
  · exact Cash.one
  · exact Cash.zero

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}
    {ι : Type} [Fintype ι] {T : Tiara a ι}
    {h : Neutral l.perm (a.profile false).word}

lemma tune (g : T.Good p) {x : T.Socket → ℝ}
    {r : (T.Socket → ℝ) → Prop} (room : ∀ᶠ y in 𝓝 x, r y) :
    ∃ y, r y ∧ ∀ i, Cash (T.base.hope p y i) := by
  let op := (T.base.hope p).isOpenMap_of_finiteDimensional g.toGood.hope_onto
  have d : Dense (Set.univ.pi (fun _ : T.base.marks.Atom => {s | Cash s})) :=
    dense_pi _ (fun _ _ => Rat.denseRange_cast)
  obtain ⟨_,⟨y,hy,rfl⟩,ok⟩ := mem_closure_iff_nhds.mp (d _) _ (op.image_mem_nhds room)
  exact ⟨y,hy,fun _ => ok _ (Set.mem_univ _)⟩

variable (U : Staffing h T)

lemma cash_exposure (cj : Cash U.s.j) (ca : Cash U.s.a)
    (cw : ∀ i, Cash (U.w i))
    (c : ∀ i, Cash (T.base.hope p U.y i))
    (v i) : Cash (U.χ v i) := by
  simp only [χ,Tiara.hope, Marks.transfer, tally_apply,Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
  refine (cash_sum fun j => (c j).mul (cash_point ..)).add (cash_sum fun k =>
    Cash.mul ?_ (cash_sum fun _ => (cash_point ..).sub (cash_point ..)))
  refine (cj.mul (ca.add ?_)).div (cw _)
  split
  · exact Cash.one
  · exact Cash.zero

/-- Restricting surcharge by any sufficiently small threshold suffices.
 Avoids threading the padding slack through late choices. -/
lemma clear
    (g : T.Good p) (pos : ∀ i, 0 < U.w i)
    (wages : ∀ v, T.Possible U.y (U.g v))
    (used : ∀ i, 0 ≤ U.use i) :
    (∀ v i, 0 < U.χ v i) ∧
    ∃ σ > 0, ∃ L ≥ 1, ∀ b N, Tiara.surcharge p b N ≤ σ → U.Ready b N L := by
  refine ⟨fun v => g.hope_pos (wages v),?_⟩
  have r : ∀ᶠ σ in 𝓝[>] (0:ℝ), ∀ v j, σ * U.g v j ≤ U.g none j := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun j => ?_
    exact (continuous_id'.mul continuous_const).continuousWithinAt
      (ge_mem_nhds (by simpa only [Pi.mul_apply,zero_mul] using (wages none).g_pos j))

  obtain ⟨σ,pad,(hp : 0 < σ)⟩ := (r.and self_mem_nhdsWithin).exists
  have ok : ∀ᶠ L in atTop, ∀ v, T.Range L U.y (U.g v) (U.g none) := by
    refine eventually_all.mpr fun v => ?_
    filter_upwards [
      eventually_all.mpr (fun i => Pitch.roomy (g.plain_pos (wages v) i)),
      eventually_all.mpr (fun i => Pitch.roomy (g.pair_pos (wages v) i)),
      eventually_all.mpr (fun i => eventually_ge_atTop (T.pair (U.g none) i))] with _ a b c
    exact ⟨a,b,c⟩
  obtain ⟨L,range,l⟩ := (ok.and (eventually_ge_atTop 1)).exists
  exact ⟨σ,hp,L,l,fun _ _ e => ⟨pos,range,fun v j =>
    (mul_le_mul_of_nonneg_right e ((wages v).g_pos j).le).trans (pad v j),used⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Staffing

/-!
## Booking

Staffing the shops near nominal.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

def Simplex.carry {A B : Type} [Fintype A] [Fintype B] (s : Simplex A) (e : A ≃ B) :
    Simplex B :=
  { s with small := by rw [← Fintype.card_congr e]; exact s.small }

namespace Patch

open FieldSetup Scope Quake Wall Insertion Pie Till Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {L : Patch l}
    {h : Neutral l.perm (L.q.shape.profile false).word}
    {T : Tiara L.q.shape L.Shop}

structure Equipped (fit : L.Fit) (T : Tiara L.q.shape L.Shop) : Prop where
  good : T.Good p
  color (i) : T.color i = i.val.2
  dock (z) : T.dock z = center fit z

/-- Specs. Charge fraction `1-a`. -/
structure Booked (L : Patch l) {h : Neutral l.perm (L.q.shape.profile false).word}
    {T : Tiara L.q.shape L.Shop} (U : Staffing h T) (j : ℝ) : Prop where
  speed : U.w = L.w
  leaves : U.s.due < j
  keeps : U.s.a < 1
  cj : Cash U.s.j
  ca : Cash U.s.a
  cash (v i) : Cash (U.χ v i)
  chi (v i) : 0 < U.χ v i
  use (i) : U.use i < (1-U.s.a)*L.till i.1
  clear : ∃ σ > 0, ∃ w ≥ 1, ∀ b N, Tiara.surcharge p b N ≤ σ → U.Ready b N w

namespace Equipped

variable {fit : L.Fit} (e : Equipped fit T)
include e

lemma hub : T.hub = L.hub := by rw [Tiara.hub,e.color,e.dock]; rfl

lemma mass (j : Pin h) :
    T.mass (pegs h j) = S.clock.linkBand L.hub (beams h j) := by
  rw [← e.hub,← pegs_beam]
  rfl

variable {U : Staffing h T} (speed : U.w = L.w)
include speed
local notation "s₀" => U.s.carry (beams h)

lemma pair (v j) :
    T.pair (U.g v) (pegs h j) =
      L.strike s₀ (v.map (beams h)) (beams h j) := by
  classical
  rw [Tiara.pair,e.mass, Staffing.g, Equiv.symm_apply_apply,strike]
  cases v <;> simp [Simplex.carry, Simplex.slope, Staffing.tempo,speed]

variable (ha : U.s.a ≤ 1) (room : U.s.j ≤ L.aperture)
    (wages : ∀ i, U.y i ∈ L.seat (U.s.carry (beams h)) i.1)

include ha room wages

lemma possible (v) : T.Possible U.y (U.g v) where
  wage_pos i := (seat_fits _ (wages i)).1
  g_pos _ := U.s.slope_pos _ _ _ (by rw [Staffing.tempo,speed]; exact fit.span.native.pos _)
  room k lane := by
    rw [← e.good.pair_mass (U.g v) k]
    refine mul_lt_mul_of_pos_right ?_ (e.good.mass_pos k)
    obtain ⟨j,rfl⟩ := (pegs h).surjective k
    rw [e.pair speed]
    refine strike_fits fit room ha _ _ lane ?_
    rw [← e.dock]
    exact wages (T.socket (pegs h j) lane)

lemma limit (i) : U.use i ∈ Set.Ioo 0 ((1-U.s.a)*L.till i.1) := by
  unfold Staffing.use
  rw [Pi.add_apply]
  have s := seat_fits _ (wages i)
  by_cases free : ∀ k z, T.socket k z ≠ i
  · rw [T.spent_free _ _ free,add_zero]; exact s
  push Not at free
  obtain ⟨k,z,rfl⟩ := free
  rw [T.spent_socket]
  refine ⟨add_pos s.1 (e.good.pair_pos (e.possible speed ha room wages none) k),?_⟩
  refine (add_lt_add_of_lt_of_le (wages _).2
    (show _ ≤ U.s.a * L.till (T.dock z) from ?_)).trans_eq ?_
  swap
  · change (1-2*U.s.a)*L.till (T.dock z) + _ = (1-U.s.a)*L.till (T.dock z)
    ring
  · obtain ⟨j,rfl⟩ := (pegs h).surjective k
    rw [e.pair speed,e.dock]
    exact pad_spend (s:=s₀) fit room z _

end Equipped

variable {fit : L.Fit} (h)

/-- The socket wage at full nominal use before any reserve. -/
def nominal (T : Tiara L.q.shape L.Shop) : T.Socket → ℝ :=
  T.base.full L.shopWidth

lemma book (e : Equipped fit T) (rat : L.Rational) {j}
    (low : 0 < j) (high : j ≤ L.aperture)
    {s} (near : s ∈ 𝓝 (j,(0:ℝ),nominal T)) :
    ∃ U : Staffing h T, L.Booked U j ∧ (U.s.j,U.s.a,U.y) ∈ s := by
  obtain ⟨r,rj,_,b,both⟩ := mem_nhds_prod_iff.mp near
  obtain ⟨c,cj,inside⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds rj)
  obtain ⟨q,cq,qj⟩ := exists_rat_btwn (max_lt low cj)
  obtain ⟨A,a0,W,w,near⟩ := mem_nhds_prod_iff.mp b
  let n := Fintype.card (Pin h)
  let y := fun a : ℝ => fun i => (1-3*a)*nominal T i
  have ev : ∀ᶠ a : ℝ in 𝓝 0,
      6*a < 1 ∧ a*n ≤ 1 ∧ (q:ℝ)*(2*a*n + 1) < j ∧
      a ∈ A ∧ W ∈ 𝓝 (y a) := by
    have cont : Continuous y := by unfold y; fun_prop
    have n0 : y 0 = nominal T := by ext; simp [y]
    rw [← n0] at w
    refine Eventually.and ?_ (Eventually.and ?_ (Eventually.and ?_
      (Eventually.and a0 (cont.continuousAt.eventually (eventually_eventually_nhds.2 w)))))

    · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by norm_num)
    · exact (continuous_id'.mul_const _).continuousAt (ge_mem_nhds (by norm_num))
    · exact (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa)
  obtain ⟨a,pos,cash,tiny,small,leaves,inA,inW⟩ :=
    exists_cash_scale (ev.filter_mono nhdsWithin_le_nhds)
  let b : Simplex (Pin h) := ⟨q,a,(max_lt_iff.mp cq).1,pos,small⟩
  have ok : ∀ᶠ x in 𝓝 (y a), ∀ i, x i ∈ L.seat (b.carry (beams h)) i.1 :=
    eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt (isOpen_Ioo.mem_nhds (inner_seat tiny i.1))
  obtain ⟨x,⟨inW,wages⟩,tuned⟩ := Staffing.tune e.good (Eventually.and inW ok)
  let U : Staffing h T := ⟨L.w,b,x⟩
  have keep : U.s.a < 1 := show a < 1 by linarith only [tiny]
  have ok := e.limit (U:=U) rfl keep.le (qj.le.trans high) wages
  obtain ⟨chi,clear⟩ := U.clear e.good fit.span.native.pos
    (e.possible rfl keep.le (qj.le.trans high) wages) (fun i => (ok i).1.le)
  exact ⟨U,⟨rfl,leaves,keep,Cash.cast _,cash,U.cash_exposure (Cash.cast _) cash rat tuned,chi,
    fun i => (ok i).2,clear⟩,both ⟨inside ⟨(max_lt_iff.mp cq).2,qj⟩,near ⟨inA,inW⟩⟩⟩

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Link

/-!
## Extent

Approach the nominal coefficient.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open FieldSetup Scope Quake Wall Insertion Pie Crochet Marks Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

section

variable {a : S.QuakeShape} (h : Neutral l.perm (a.profile false).word)
    {ι : Type} [Fintype ι]

def mask (x : (left a).Atom) : Pin h → ℝ :=
  (left a).casesAtom x
    (fun s _ w =>
      (a.one false h).deskMask () ((a.profile false).seat
        ((Finset.mem_singleton.mp s.2) ▸ w))) (fun h => by cases h)

set_option backward.isDefEq.respectTransparency.types false in
/-- Width coefficients to use for the Yacht. -/
def extent (T : Tiara a ι) : (T.Socket → ℝ) →ₗ[ℝ] (Pin h → ℝ) :=
  (tally (mask h)).comp (T.base.hope p)

variable {h} {T : Tiara a ι} (U : Staffing h T)

def Staffing.floor := U.s.slope U.tempo none

/-- Nominal gross, per area, before insertion losses. -/
def Staffing.gross {f : Fan (a.one false h)} (d : f.Dial) :=
  d.V (extent h T U.y) U.floor U.s.j

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

set_option backward.isDefEq.respectTransparency.types false in
lemma Staffing.total
    (H : (Pin h → ℝ) →ₗ[ℝ] V) (dir : Pin h → V)
    (r : T.marks.Atom → V)
    (unary : ∀ k w,
      r (T.marks.usual (first a) k w) =
        H ((a.one false h).deskMask () ((a.profile false).seat w)))

    (pair : ∀ j, ∑ z, (r (away (pegs h j) z) - r (home (pegs h j))) = -dir j)
    (v) :
    tally r (U.χ v) = H (extent h T U.y) - ∑ j, U.s.slope U.tempo v j • dir j := by
  have m (x : (left a).Atom) : r (embed a x) = H (mask h x) := by
    refine (left a).casesAtom x (fun s => ?_) (fun h => by cases h)
    have e : s = prev a := Subtype.ext (Finset.mem_singleton.mp s.2)
    subst s
    exact unary
  rw [Staffing.χ,Tiara.hope,tally_transfer,sub_eq_add_neg]
  congr 1
  · rw [extent, LinearMap.comp_apply,tally_apply,tally_apply, map_sum]
    simp_rw [m,map_smul]
  · rw [← (pegs h).sum_comp]
    simp_rw [pair, smul_neg, Finset.sum_neg_distrib, Staffing.g, Equiv.symm_apply_apply]

end

namespace Patch

variable {L : Patch l} (h : Neutral l.perm (L.q.shape.profile false).word)
    {T : Tiara L.q.shape L.Shop} {fit : L.Fit} (e : Equipped fit T)

include e

lemma extent_nominal :
    extent h T (nominal T) = (S.clock.span L.polar) ∘ beams h := by
  have x := calibrate_one T.base e.good.toGood h LinearMap.id (mask h) (fun _ _ => rfl)
    L.shopWidth
  have u : ∑ d : L.Shop, L.shopWidth d • S.clock.len (T.color d) = L.polar := by
    ext i
    simp only [e.color, Finset.sum_apply, Pi.smul_apply,smul_eq_mul]
    exact shop_polar fit i
  rw [extent,LinearMap.comp_apply,nominal,x,← u,map_sum]
  funext k
  simp only [Finset.sum_apply, map_smul, Function.comp_apply]
  rfl

variable {h}
    {f : Fan (L.q.shape.one false h)} (d : f.Dial)

lemma matches_nominal
    (speed : f.speed = L.w ∘ beams h)
    (dims : ∀ j, S.clock.dim (beams h j) = (L.q.shape.one false h).panelDim j)
    {j} (pj : 0 ≤ j) :
    d.V (extent h T (nominal T)) 0 j = L.volume j := by
  have di (i) : S.clock.dim i = (L.q.shape.one false h).panelDim ((beams h).symm i) :=
    by rw [← dims,Equiv.apply_symm_apply]
  rw [extent_nominal h e,d.zero S.clock _ di _ pj,speed,volume]
  congr 1
  · ext
    simp
  · ext i
    obtain ⟨⟨_,k⟩,rfl⟩ := (beams h).surjective i
    rw [Function.comp_apply,Equiv.symm_apply_apply]
    cases k <;> rfl

lemma approaches
    (speed : f.speed = L.w ∘ beams h)
    (dims : ∀ j, S.clock.dim (beams h j) = (L.q.shape.one false h).panelDim j)
    (rat : L.Rational) {j} (low : 0 < j) (high : j ≤ L.aperture)
    {target} (slack : target < L.volume j) :
    ∃ U : Staffing h T, L.Booked U j ∧ target < U.gross d := by
  let floor (c a : ℝ) := fun i => c*a / L.w (beams h i)
  let gross : ℝ × ℝ × (T.Socket → ℝ) → ℝ :=
    fun x => d.V (extent h T x.2.2) (floor x.1 x.2.1) x.1

  have c : Continuous gross := d.continuous.comp
    (((extent h T).continuous_of_finiteDimensional.comp (by fun_prop)).prodMk
      ((continuous_pi fun _ => (continuous_fst.mul (by fun_prop)).div_const _).prodMk
        continuous_fst))
  have goal : {x | target < gross x} ∈ 𝓝 (j,0,nominal T) := by
    apply (isOpen_lt continuous_const c).mem_nhds
    have z : floor j 0 = 0 := by ext; simp [floor]
    simpa only [Set.mem_ofPred, gross,z,matches_nominal e d speed dims low.le] using slack
  obtain ⟨U,b,v⟩ := book h e rat low high goal
  have eq : U.floor = floor U.s.j U.s.a := by
    ext
    rw [Staffing.floor,Simplex.slope_none,Staffing.tempo,b.speed]
  refine ⟨U,b,?_⟩
  rw [Staffing.gross, eq]
  exact v

end Patch
end OAI.NumberTheory.Langlands.LatticeModifications.Link
