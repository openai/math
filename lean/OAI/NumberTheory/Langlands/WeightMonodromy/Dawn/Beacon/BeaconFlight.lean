module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
import OAI.NumberTheory.Langlands.Search.WindowFacts

/-!
# Positive placement and route

Pointwise in the search parameters. Reserve consists of all slots
in the fundamental band on N equal pieces, ample cubic tolerance.
One broadcast pays for the list together. Everything else uses individual
pitches. After one step the route is terminal since we have a single axis.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
open Search Real Filter

variable {L G : Type} [CompleteLattice L] [Ranked L] [CutOK L] [Fintype G] [Nonempty G]
  {b : Beacon L G} {n : ℕ} {p : Cfg 0 n}

public lemma Geometry.bump_size (hb : b.Geometry) (p : Cfg 0 n) :
    p.m = p.y0/b.A * b.D p / 2 := by
  have ha := hb.A_pos
  simp [Cfg.m, Ax, Cfg.v, D, Nat.factorial]
  field_simp

variable (hb : b.Geometry) (hc : Clear b p)
include hb hc

public lemma pair_bump (g x y) (hxy : |x-y| ≤ b.D p) :
    (b.bump p g x).pair (b.bump p g y) =
      den L * p.σ ^ 2 * (1 - |x-y| / b.D p) := by
  have hp := hc.spike.pos
  rw [bump, bump, hb.pair hc.spike g _ _ hxy, p.σ_sq hc.c_pos, hb.bump_size]
  norm_num
  field_simp

public lemma spike (g x) : IsSpike p (b.bump p g x) := by
  refine ⟨hb.range hc.spike .., ?_, ?_⟩
  · rw [bump, hb.mean hc.spike, hb.bump_size]
    ring
  · rw [pair_bump hb hc _ _ _ (by simpa using hc.spike.pos.le)]
    simp

private noncomputable def left (b : Beacon L G) (p : Cfg 0 n) (X : ℝ) (k : Win 0 n) : ℝ :=
  X + scanLeft (b.D p) k

omit hb [Nonempty G] [Ranked L] [CutOK L] in
private lemma left_mem (X k) : left b p X k ∈ Set.Icc (X - b.D p) X := by
  unfold left scanLeft
  have h := hc.spike.pos
  exact ⟨by linarith [mul_pos h (offset_pos k)],
    le_of_lt (add_lt_of_neg_right X (mul_neg_of_pos_of_neg h (by linarith [offset_lt_one k])))⟩

private lemma scan_pair (g X k j) :
    (b.bump p g (left b p X k)).pair (b.bump p g (left b p X j)) =
      den L * p.σ ^ 2 * overlap 0 n k j := by
  have eq : left b p X k - left b p X j =
      b.D p * (offset 0 n k - offset 0 n j) := by unfold left scanLeft; ring
  rw [pair_bump hb hc]
  · rw [eq, abs_mul, abs_of_pos hc.spike.pos, overlap, mul_div_cancel_left₀ _ hc.spike.pos.ne']
  · obtain ⟨hk1,hk2⟩ := left_mem hc X k
    obtain ⟨hj1,hj2⟩ := left_mem hc X j
    exact abs_le.mpr ⟨by linarith,by linarith⟩

private lemma near (g X k) {y}
    (hy : y ∈ Set.Ico (scanLeft (b.D p) k) (scanRight (b.D p) k)) :
    Near p (b.bump p g (X+y)) (b.bump p g (left b p X k)) := by
  refine ⟨(spike hb hc ..).range, (spike hb hc ..).sq, ?_⟩
  have he : |X+y - left b p X k| / b.D p ≤ pitch 0 n := by
    have hu := hy.2
    rw [scanRight] at hu
    rw [div_le_iff₀ hc.spike.pos, left, abs_of_nonneg (by linarith [hy.1])]
    linarith
  rw [pair_bump hb hc _ _ _ ((div_le_one hc.spike.pos).mp (he.trans (by
    linarith [offset_pos k, offset_pitch_lt_one k])))]
  have hm := hb.den_pos
  refine mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (he.trans ?_)) (by positivity)
  have hb₀ : (1:ℝ) ≤ B n := by exact_mod_cast B_pos n
  have ht := T_pos' 0 n
  unfold pitch
  gcongr
  norm_num

variable {ℓ u : ℝ}

private lemma strong (hv : Valid ℓ u) (g X k) {y r} (hy : y ∈ coverWindow (b.D p) ℓ)
    (hr : p.y0/u ≤ r) :
    1 - r ≤ predict p (b.sig g (X+y) ℓ u) (b.bump p g (left b p X k)) := by
  obtain ⟨hk1,hk2⟩ := left_mem hc X k
  have he := hb.captures hc.spike hv g (left b p X k) (X+y)
    (by linarith [hy.2]) (by linarith [hy.1])
  rw [← bump, (spike hb hc ..).mean] at he
  have hp := mul_pos hb.den_pos (p.m_pos hc.c_pos)
  rw [predict, div_div, le_div_iff₀ hp, mul_comm]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl hr) hp.le).trans he

variable {S : Type} [CompleteLattice S] [Ranked S]
  {H : Score L → Score S} {h : S → EReal} {W : ℝ}
  {x : Tray 0 n L} (hx : Paid b p H h W x)

omit hb hc [Fintype G] [Nonempty G] [Ranked L] [CutOK L] in
private lemma grid_sep (w : ℝ) (hw : 0 ≤ w) (i j : G × Fin (N n))
    (hij : i ≠ j) (he : i.1 = j.1) :
    w ≤ |w * i.2.val - w * j.2.val| := by
  rw [← mul_sub, abs_mul, abs_of_nonneg hw]
  apply le_mul_of_one_le_right hw
  have hn : i.2.val ≠ j.2.val := fun h => hij (Prod.ext he (Fin.ext h))
  rcases lt_or_gt_of_ne hn with hij | hij
  · rw [abs_sub_comm]
    exact (le_sub_iff_add_le'.mpr (by exact_mod_cast hij)).trans (le_abs_self _)
  · exact (le_sub_iff_add_le'.mpr (by exact_mod_cast hij)).trans (le_abs_self _)

include hx

private lemma reserve (e k) :
    ReservePitch H h p W (b.D p) (b.reserveWidth n)
      (fun X => b.bump p e (left b p X k)) := by
  classical
  let w := b.reserveWidth n
  let v := reserveFill n
  let z (i : G × Fin (N n)) : ℝ := w * i.2.val
  let ray (i : G × Fin (N n)) := b.sig i.1 (z i) w v
  let R := Finset.univ.image ray
  have hm (i) : ray i ∈ R := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hp := (hx.echoes w v hc.reserve e).many Prod.fst z (grid_sep w hc.reserve.pos.le) hm
  refine ⟨R, _, _, ?_, ?_, ?_, hp, ?_⟩
  · refine Finset.card_image_le.trans ?_
    simpa using hc.card
  · intro f hmem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨hb.range hc.reserve .., hx.moves hc.reserve ..⟩
  · apply le_of_eq
    have hpos := hb.P_pos
    have hn := N_pos' n
    change W * v = _
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, A, reserveWidth]
    field_simp
  · have held (f) (hf : f ∈ R) : b.Held v f := by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      have hw : 0 < w := hc.reserve.pos
      refine ⟨i.1,z i,w,hc.reserve,by unfold z; positivity,?_,rfl⟩
      calc
        _ = w * (i.2.val + 1 : ℝ) := by rw [mul_add,mul_one]
        _ ≤ w * N n := mul_le_mul_of_nonneg_left (by exact_mod_cast i.2.isLt) hw.le
        _ = _ := div_mul_cancel₀ _ (N_pos' n).ne'
    filter_upwards [eventually_ge_atTop (b.P + b.D p)] with X hX
    have hx₀ := (left_mem hc X k).1
    obtain ⟨hg,hpair⟩ := hb.separate hc.spike hc.slack e (left b p X k) (by linarith) R held
    refine ⟨hg, ?_, ?_⟩
    · intro f hf
      rw [predict,bump,hpair f hf,zero_div,zero_div]
      unfold tolerance
      positivity
    · rintro y hy _ rfl
      exact ⟨hb.range hc.reserve .., strong hb hc hc.reserve e X k hy hc.near⟩

public lemma fly (g z) (hv : Valid ℓ u) {r} (hr : p.y0/u ≤ r)
    (V : Ax 0 → ℝ) (hV : V 0 = (u/b.A) * (1-exp (-ℓ)))
    (hW : 0 < W) :
    ∃ Y, Flight H h p W b.A (b.reserveWidth n) ℓ (W*u/b.A) r V x Y (b.sig g z ℓ u) := by
  choose f proxy rate using hx.rich
  -- any output label; here g
  let Y (X) : Tray 0 n L :=
    ⟨fun _ k => b.bump p g (left b p X k), fun _ k => f g (left b p X k)⟩
  have ok (X) : (Y X).OK p 1 :=
    ⟨fun _ _ => spike hb hc .., fun _ _ => proxy .., fun _ _ _ => ⟨rfl,rfl⟩⟩
  have ox : x.OK p 0 := by
    refine ⟨fun l k => ?_, hx.proxy, fun l l' he => ?_⟩
    · obtain ⟨_,_,he⟩ := hx.old l k
      rw [he]; exact spike hb hc ..
    · rw [funext (fun i => he i (Nat.zero_le _))]
      exact ⟨rfl,rfl⟩
  have cruise : Cruise H h p W b.A (b.reserveWidth n) x Y := by
    refine ⟨ox, fun _ _ => ⟨_,hx.cheap _ _⟩, Eventually.of_forall ok,
      Eventually.of_forall fun X _ k => rate _ _ X (left_mem hc X k).2,
      fun _ k => reserve hb hc hx g k, fun l s => ?_⟩
    obtain ⟨g',z',he⟩ := hx.old l s
    rw [he]
    refine ⟨(fun t f => f = b.bump p g t),
      (hx.echoes _ _ hc.spike g).pitch g' z', Eventually.of_forall ?_⟩
    rintro X k y hy _ rfl
    exact ⟨l,k,near hb hc g X k hy⟩
  refine ⟨Y, cruise, ?_, hb.range hv .., hx.moves hv ..,
    (fun t f => f = b.sig g t ℓ u),
    (hx.echoes _ _ hv g).pitch g z, Eventually.of_forall ?_⟩
  · rw [hV]
    field_simp
  · rintro X y hy _ rfl
    refine ⟨hb.range hv .., _, le_rfl, hb.split hv _ _, (route_done le_rfl).mpr
      ⟨ok X, hb.range hv .., ?_, fun _ k j => scan_pair hb hc g X k j,
        fun _ k => strong hb hc hv g X k hy hr⟩⟩
    exact fun _ => hb.grid hc.spike g X _ (left_mem hc X)

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Beacon
