module

public import OAI.NumberTheory.Langlands.Search.Upper.Bank
public import OAI.NumberTheory.Langlands.Search.Upper.Estimates
public import OAI.NumberTheory.Langlands.Search.Upper.Mesh

/-!
# The one-step budget inequality

## Region bounds and matching new prices
-/

open OAI.Combinatorics.Langlands

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset

variable {g n : ℕ} {p : Cfg g n}
  {L S : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice S] [Ranked S]
  {H : Score L → Score S}
  {z δ η : ℝ} {i : ℕ} {x : Tray g n L}

theorem Sharp.eta_nn (sh : Sharp p η) : 0 ≤ η := sh.t_pos.le.trans sh.tiny'

theorem Sharp.per (sh : Sharp p η) (i) : fee g n ≤ η * amount p i :=
  (le_mul_of_one_le_left sh.fee_nn (le_add_of_nonneg_left (count_nn g n i))).trans (sh.afford i)

theorem Sharp.total (sh : Sharp p η) (i) :
    count g n i * fee g n ≤ η * amount p i :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) sh.fee_nn).trans (sh.afford i)

theorem Clear.spike (cl : Clear p z δ H) (ok : x.OK p i) (l s) :
    LeafView p z δ H (x.spike l s) (x.proxy l s) :=
  cl.leaf (ok.shape ..) (ok.close ..)

theorem leaf_sum {f : Leaf g n i → ℝ} {b : ℝ} (h : ∀ j, f j ≤ b) :
    ∑ j, f j ≤ count g n i * b := by
  simpa [count] using sum_le_sum (s := univ) (fun j _ => h j)

theorem close_region (sh : Sharp p η) (cl : Clear p z δ H) (ok : x.OK p i) :
    rdist (x.exact H z) (x.region H z) ≤ η * amount p i := by
  rw [exact_sup H ok, region_sup H ok,rdist]
  apply (add_le_add (gap_sup ..) (gap_sup ..)).trans
  rw [← sum_add_distrib]
  apply le_trans _ (sh.total i)
  exact leaf_sum (fun j => (cl.spike ok _ _).close)

theorem small_region [CutOK S] (sh : Sharp p η) (cl : Clear p z δ H)
    (ok : x.OK p i) :
    tolerance n * rk (x.region H z) ≤ η * amount p i := by
  have eq (u : S) : gap u ⊥ = rk u := by simp [gap]
  rw [region_sup H ok, ← eq]
  apply (mul_le_mul_of_nonneg_left (gap_sup_left ..) sh.t_pos.le).trans
  simp_rw [mul_sum,eq]
  apply le_trans _ (sh.total i)
  exact leaf_sum (fun j => (cl.spike ok _ _).small)

theorem low_region (sh : Sharp p η) (cl : Clear p z δ H)
    (ok : x.OK p i) {f : Score L} (hf : f.InRange 0 1)
    {t : ℝ} (ht : ∀ l s, t ≤ predict p f (x.spike l s) - tolerance n) :
    gap (x.region H z) ((H f).ge t) ≤ η * amount p i := by
  rw [region_sup H ok]
  apply (gap_sup_left ..).trans
  apply le_trans _ (sh.total i)
  refine leaf_sum fun j => ?_
  exact (gap_anti_right ((H f).ge_antitone (ht _ _)) _).trans
    (((cl.spike ok _ _).low hf).trans sh.small)

variable [CutOK S]

theorem reserve_cost (b : Bank S) (sh : Sharp p η) (cl : Clear p z δ H)
    {Y Y' : Score L} (view : LeafView p z δ H Y Y')
    (res : HasReserve H b.h p b.M Y)
    (v : S) (hv : v ≤ level g n H Y' z) (ok : b.OK v) :
    rk v ≤ b.cost v + 12 * fee g n := by
  obtain ⟨R,size,grid,hR,pay⟩ := res
  choose F close cheap using (fun i : R => (hR i i.property).2.1)
  let pieces i := (H (F i)).ge (3*tolerance n)
  let u := univ.sup pieces
  obtain ⟨oku,price⟩ := b.cheap_family univ pieces (fun i _ => cheap i _)
  have cost : b.cost u ≤ dust g n :=
    price.trans ((mul_le_mul_of_nonneg_right (by simpa using size) (sq_nonneg _)).trans sh.cheap_many)
  have meet : rk (u ⊓ v) ≤ dust g n :=
    (rk_mono (inf_le_inf_left u hv)).trans
      (view.reserve R size grid F (fun i => (hR i i.property).1) (fun i => (hR i i.property).2.2)
        close)
  have ep := sh.t_pos
  have tiny := sh.tiny
  have collect :
      (1 - tolerance n) * ((1-2*tolerance n) - 4*tolerance n) * gap v u ≤
        b.gain u v + 3*dust g n := by
    apply b.collect (by linarith) (by linarith) le_rfl pay oku ok sh.dust_nn sh.cheap
      (by linarith) (by linarith)
    rintro f k ⟨h,hr,hp⟩
    constructor
    · have sub : pieces ⟨f,h⟩ ≤ u := Finset.le_sup (mem_univ _)
      exact (gap_anti_right sub _).trans
        (cl.blur (hR f h).1 (close ⟨f,h⟩) (by linarith)).1
    · exact (gap_mono_left hv _).trans ((gap_anti_right ((H k).ge_antitone (by linarith)) _).trans
        (view.low hr))
  have loss : tolerance n * gap v u ≤ fee g n := by
    apply le_trans _ view.small
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (rk_mono hv)) ep.le
    rw [gap]; exact sub_le_self _ (rk_nonneg _)
  have small := mul_nonneg (sq_nonneg (tolerance n)) (gap_nonneg v u)
  have gm : rk v ≤ gap v u + dust g n := by rw [gap,inf_comm]; linarith only [meet]
  unfold Bank.gain at collect
  linarith only [collect, cost, loss, small, gm, b.nn (u ⊓ v), b.nn (u ⊔ v), sh.small]

omit [CutOK S] in
theorem rate_region (b : Bank S) (ok : x.OK p i)
    {base : S} {c e total : ℝ}
    (h : ∀ l s, b.Rate base c e (level g n H (x.proxy l s) z))
    (le : count g n i * e ≤ total) :
    b.Rate base c total (x.region H z) := by
  rw [region_sup H ok]
  have r := b.rate_family univ _ (fun j _ => h (label (j : Leaf g n i)) j.2)
  rw [card_univ] at r
  exact ⟨r.ok,fun u hu hb => (r.saving u hu hb).trans (add_le_add le_rfl le)⟩

theorem new_rate (b : Bank S) (sh : Sharp p η) (cl : Clear p z δ H)
    {i : Ax g} {r V : ℝ} {y : Tray g n L} {test next}
    (st : StepAt H b.h p r V i x y test next b.M) :
    b.Rate ⊥ (-1) (13 * (η * amount p (i+1 : ℕ))) (y.region H z) := by
  apply rate_region b st.ok (e := fee g n + 12 * fee g n)
  · intro l s
    have view := cl.spike st.ok l s
    obtain ⟨ok,price⟩ := b.cap (view.budget b.pos (st.budget l s))
    exact b.matched ok price (reserve_cost b sh cl view (st.reserve l s))
  · linarith [sh.total (i+1 : ℕ)]

end OAI.NumberTheory.Langlands.Search.Upper
end
end

/-!
## Paying with shift comparisons
-/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset

namespace Mesh

variable (m : Mesh)

/-- Route tolerance budget for the shift pay. -/
def margin : ℝ := 1 / (2*m.k + 4)

theorem margin_pos : 0 < m.margin := by unfold margin; positivity

theorem margin_lt : m.margin < 1 := by
  unfold margin; rw [div_lt_one (by positivity)]; linarith

theorem width {r : ℝ} (rp : 0 < r) (hr : r ≤ m.margin)
    {j : ℕ} (hj : j ∈ range m.k) (z : ℝ) :
    ((j:ℝ)+1) * m.δ ≤ (1-r) * ((z+m.off j - m.δ/4) - (z + m.δ/4)) := by
  have jle : (j:ℝ) < m.k := by exact_mod_cast mem_range.mp hj
  have le : (j:ℝ) + 1 ≤ (1-r)*((j:ℝ)+3/2) := by
    rw [margin, le_div_iff₀ (by positivity)] at hr
    linarith [mul_le_mul_of_nonneg_left jle.le rp.le]
  unfold off
  linarith [mul_le_mul_of_nonneg_right le m.pos.le]

end Mesh

variable {g n : ℕ} {p : Cfg g n}
  {L S : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice S] [Ranked S]
  {H : Score L → Score S}
  {η r V z : ℝ} {i : Ax g} {x y : Tray g n L} {test : Score L} {next : Score L → Prop}

/-- Each old region gives a rate over the new region, by paying on
the individual shifted leaves and combining. -/
theorem old_rate (m : Mesh) (rp : 0 < r) (hr : r ≤ m.margin)
    (b : Bank S) (ok : x.OK p i)
    (st : StepAt H b.h p r V i x y test next b.M)
    (sh : Sharp p η)
    (cl : Clear p z (m.δ/4) H)
    {j : ℕ} (hj : j ∈ range m.k)
    (old : Clear p (z + m.off j) (m.δ/4) H) :
    b.Rate (y.region H z) (((j:ℝ)+1) * (m.δ / p.K i))
      (4 * (η * amount p (i.val+1))) (x.region H (z + m.off j)) := by
  have kp := p.K_pos sh.c i
  apply rate_region b ok (e := 4 * dust g n)
  case le =>
    apply (mul_le_mul_iff_right₀ kp).mp
    have h := sh.total i
    rw [amount_step p i] at h
    linarith [mul_le_mul_of_nonneg_left (sh.tiny_dust i) (count_nn g n i)]
  intro l s
  obtain ⟨paid,cost⟩ := b.cap (st.cheap l s (high g n (z + m.off j)))
  let v := level g n H (x.proxy l s) (z + m.off j)
  change b.cost v ≤ _ at cost
  refine ⟨paid,?_⟩
  intro u hu hb
  let T := p.v i * (1-r)
  have tp : 0 < T := mul_pos (p.v_pos sh.c i) (sub_pos.mpr (hr.trans_lt m.margin_lt))
  have t1 : T ≤ 1 :=
    (mul_le_of_le_one_right (p.v_pos sh.c i).le (by linarith)).trans (sh.v i)
  let a := z + m.δ/4
  let c := z + m.off j - m.δ/4
  have w : ((j:ℝ)+1) * m.δ ≤ (1-r) * (c-a) := m.width rp hr hj z
  have hac : a ≤ c := by
    unfold a c Mesh.off
    linarith [m.pos,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) m.pos.le]
  have w1 : high g n c - high g n a ≤ 1 :=
    sub_le_self _ (cl.bound.1.trans (high_mono (show z ≤ a by dsimp [a]; linarith [m.pos])))
      |>.trans ((high_mono (sub_le_self _ (by linarith [m.pos]))).trans old.bound.2)
  have collect : T * (high g n c - high g n a) * gap v u ≤ b.gain u v + 3*dust g n := by
    refine b.collect tp t1 ?_ (st.shift l s) hu paid sh.dust_nn sh.cheap (high_mono hac) w1 ?_
    · exact (mul_assoc ..).symm.le
    · rintro f _ ⟨⟨l',s',near⟩,rfl⟩
      exact ⟨(gap_anti_right ((in_region H y l' s' z).trans hb) _).trans
          ((cl.spike st.ok l' s').near near),
        (old.spike ok l s).down⟩
  have rate : ((j:ℝ)+1) * (m.δ / p.K i) ≤ T * (high g n c - high g n a) := by
    dsimp only [T]
    rw [mul_comm (p.v i),mul_assoc (1-r),high_shift sh.c,←mul_div_assoc,←mul_div_assoc]
    exact div_le_div_of_nonneg_right w kp.le
  unfold Bank.gain at collect
  change b.cost (u ⊔ v) + _ * gap v u ≤ _
  linarith only [mul_le_mul_of_nonneg_right rate (gap_nonneg v u),
    collect,cost,b.nn (u ⊓ v),sh.cheap]

/-- Lower bound on cost normalized in new-stage units, allowing a rank
loss in old units. -/
theorem shift_cost (m : Mesh) (rp : 0 < r) (hr : r ≤ m.margin)
    (b : Bank S) (ok : x.OK p i)
    (st : StepAt H b.h p r V i x y test next b.M)
    (sh : Sharp p η)
    (cl : Clear p z (m.δ/4) H)
    (old : ∀ j ∈ range m.k, Clear p (z + m.off j) (m.δ/4) H)
    {u Z : S} (hu : b.OK u) (hb : y.region H z ≤ u)
    (loss : gap u Z ≤ 2 * η * amount p i) :
    m.one (fun z => gap (x.region H z) Z / amount p i) z ≤
      b.cost u / amount p (i.val+1) + (4+2*m.δ) * m.k * η := by
  let X (j) := x.region H (z + m.off j)
  have stair := b.staircase (div_nonneg m.pos.le (p.K_pos sh.c i).le) X m.k
    (fun j hj => old_rate m rp hr b ok st sh cl hj (old j hj)) u hu hb
  have an := sh.pos (i.val+1)
  have t (j) : gap (X j) Z / amount p i ≤ gap (X j) u / amount p i + 2 * η := by
    apply (div_le_iff₀ (sh.pos _)).mpr
    rw [add_mul,div_mul_cancel₀ _ (sh.pos _).ne']
    exact (gap_triangle _ u _).trans (add_le_add le_rfl loss)
  unfold Mesh.one
  apply (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => t j)) m.pos.le).trans
  rw [sum_add_distrib,← sum_div,amount_step p i, ← div_div,
    sum_const,card_range,nsmul_eq_mul, mul_add]
  apply (mul_le_mul_iff_left₀ an).mp
  rw [add_mul,add_mul (b.cost u / _),div_mul_cancel₀ _ an.ne',
    mul_assoc m.δ (_ / _) _, div_mul_cancel₀ _ an.ne']
  simp only [div_eq_mul_inv] at stair ⊢
  linarith only [stair]

end OAI.NumberTheory.Langlands.Search.Upper
end
end

/-!
## Advancing the test

We charge from a cheap test level against the new region. This gives
an upper bound for the same cost bounded below by shift comparisons.
-/

section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset MeasureTheory

namespace Bank
variable {S : Type} [CompleteLattice S] [Ranked S]

public theorem gap_int (v : S) (F : Score S) {t : ℝ} (ht : 0 < t) (a : ℝ) :
    IntervalIntegrable (fun r => gap v (F.ge (a+r/t))) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h =>
    gap_anti_right (F.ge_antitone (by gcongr)) _

theorem hit_charge (x y : S) (F G child : Score S)
    {t V : ℝ} (ht : 0 < t) (hp : 0 < V) {d a u : ℝ}
    (hit : gap (F.ge a) x ≤ d)
    (order : ∀ r ∈ Set.Icc (0:ℝ) 1,
      gap (y ⊓ child.ge (u+r/V)) (G.ge (a+r/t)) ≤ d) :
    gap y x - 2*d - (∫ r in (0:ℝ)..1, gap y (child.ge (u+r/V))) ≤
      t * charge x y F G a (a+1/t) := by
  have h : (∫ r in (0:ℝ)..1, gap y (G.ge (a+r/t))) ≤
      ∫ r in (0:ℝ)..1, gap y (child.ge (u+r/V)) + d := by
    refine intervalIntegral.integral_mono_on zero_le_one (gap_int y G ht a)
      ((gap_int y child hp u).add intervalIntegrable_const) ?_
    · intro r hr
      apply (gap_triangle y (y ⊓ child.ge (u+r/V)) _).trans
      apply add_le_add _ (order r hr)
      rw [gap,gap, ← inf_assoc, inf_idem]
  rw [intervalIntegral.integral_add (gap_int y child hp u) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, one_smul] at h
  rw [unit_charge _ _ _ _ _ ht]
  linarith

theorem upper (b : Bank S) {x y : S} (hx : b.OK x)
    {e d : ℝ} (cheap : b.cost x ≤ d) (rate : b.Rate ⊥ (-1) e y)
    {L : Type} [CompleteLattice L] {H : Score L → Score S}
    {D : Draw} {F G : D.I → Score L} {t err V : ℝ} (ht : 0 < t) (hp : 0 < V)
    (check : b.Checked H t err D F G) (child : D.I → Score L)
    {a u : ℝ}
    (hit : ∀ j, gap ((H (F j)).ge a) x ≤ d)
    (order : ∀ j r, r ∈ Set.Icc (0:ℝ) 1 →
      gap (y ⊓ (H (child j)).ge (u+r/V)) ((H (G j)).ge (a+r/t)) ≤ d) :
    b.cost (x ⊔ y) ≤
      D.avg (fun j => ∫ r in (0:ℝ)..1, gap y ((H (child j)).ge (u+r/V))) +
        3*d + t*err + e := by
  let target j := ∫ r in (0:ℝ)..1, gap y ((H (child j)).ge (u+r/V))
  have bound : gap y x - 2*d - t*err - D.avg target ≤ b.gain x y := by
    rw [← D.avg_const (gap y x - 2*d - t*err), ← D.avg_sub]
    apply le_trans _ (check hx rate.ok (show a ≤ a+1/t by simp [ht.le]))
    apply D.avg_mono
    intro j
    unfold target
    linarith [hit_charge x y _ _ _ ht hp (hit j) (order j)]
  have diff := b.diff rate (b.ok_inf hx rate.ok) inf_le_right
  rw [gap,inf_comm,gain] at bound
  change b.cost (x ⊔ y) ≤ D.avg target + 3*d + t*err + e
  linarith

end Bank

variable {g n : ℕ} {p : Cfg g n}
  {L S : Type} [CompleteLattice L] [Ranked L]
  [CompleteLattice S] [Ranked S]
  {H : Score L → Score S}
  {i : Ax g} {x y : Tray g n L} {test : Score L} {next : Score L → Prop}

/-- Residual at an individual threshold (unseen mass in stage units). -/
@[expose] public def miss (p : Cfg g n) (H : Score L → Score S) (i : ℕ) (x : Tray g n L)
    (test : Score L) (u z : ℝ) :=
  gap (x.region H z) ((H test).ge u) / amount p i

def errorFactor (m : Mesh) (t : ℝ) := (16+t) + (4+2*m.δ)*m.k

variable [CutOK S] {r z η V t s : ℝ}

theorem advance (m : Mesh) (rp : 0 < r) (hr : r ≤ m.margin)
    (b : Bank S) (ok : x.OK p i)
    (st : StepAt H b.h p r V i x y test next b.M)
    (sh : Sharp p η)
    (cl : Clear p z (m.δ/4) H)
    (old : ∀ j ∈ range m.k, Clear p (z + m.off j) (m.δ/4) H)
    (htest : test.InRange 0 1) (hp : 0 < V) (tp : 0 < t)
    (sl : η ≤ s) (lag : 1/t ≤ 1/V + s)
    (reg : RegionView g n s 0 1 H (y.region H z))
    (D : Draw) (F G child : D.I → Score L)
    (check : b.Checked H t (tailBase g n ^ 2) D F G)
    (child_ok : ∀ j, F j = test ∧ (G j).InRange 0 1 ∧ child j ≤ G j ∧
      Split (child j) ∧ (child j).InRange 0 1)
    (u : ℝ) :
    m.one (miss p H i x test u) z ≤
      D.avg (fun j => ∫ q in (0:ℝ)..1,
        miss p H (i.val+1) y (child j) (u+4*s+q/V) z)
      + errorFactor m t * η := by
  obtain ⟨proxy,close,cheap⟩ := st.moves
  let Z := (H test).ge u
  let v := (H proxy).ge (u+s)
  let w := y.region H z
  let a := u+2*s
  have es := sh.tiny'.trans sl
  have sn := sh.eta_nn.trans sl
  have new := new_rate b sh cl st
  obtain ⟨paid,cost⟩ := b.cap (cheap (u+s))
  have hit (j) : gap ((H (F j)).ge a) v ≤ dust g n := by
    rw [(child_ok j).1]
    exact (cl.blur htest close (by unfold a; linarith)).1
  have order (j q) (hq : q ∈ Set.Icc (0:ℝ) 1) :
      gap (w ⊓ (H (child j)).ge (u+4*s+q/V)) ((H (G j)).ge (a+q/t)) ≤ dust g n := by
    have tq : q/t ≤ q/V + s := by
      rw [div_eq_mul_one_div _ t,div_eq_mul_one_div _ V]
      linarith [mul_le_mul_of_nonneg_left lag hq.1,mul_le_mul_of_nonneg_right hq.2 sn]
    have low : a+q/t ≤ u+4*s+q/V-s := by unfold a; linarith
    obtain ⟨_,hr,le,split,hchild⟩ := child_ok j
    exact (gap_anti_right ((H (G j)).ge_antitone low) _).trans
      (reg.order hchild hr split le _)
  have upper := b.upper paid (cost.trans sh.cheap) new tp hp check child hit order
  have loss : gap (v ⊔ w) Z ≤ 2 * η * amount p i.val := by
    rw [mul_assoc,two_mul]
    apply (gap_sup₂_left ..).trans
    apply add_le_add
    · exact (cl.blur htest close (by linarith)).2.trans (sh.small.trans (sh.per i))
    · calc
        _ ≤ rk w := sub_le_self _ (rk_nonneg _)
        _ ≤ p.K i * (tolerance n * rk w) := by
          rw [← mul_assoc]
          exact le_mul_of_one_le_left (rk_nonneg _) (sh.steep i)
        _ ≤ p.K i * (η * amount p (i.val+1)) :=
          mul_le_mul_of_nonneg_left (small_region sh cl st.ok) (p.K_pos sh.c i).le
        _ = _ := by rw [amount_step p i, mul_left_comm]
  apply (shift_cost m rp hr b ok st sh cl old (b.ok_sup paid new.ok) le_sup_right loss).trans
  rw [errorFactor,add_mul (16+t),← add_assoc]
  apply add_le_add _ le_rfl
  apply (div_le_iff₀ (sh.pos _)).mpr
  rw [add_mul,mul_comm (D.avg _), ← D.avg_mul]
  apply upper.trans
  rw [add_assoc,add_assoc]
  apply add_le_add
  · refine D.avg_mono fun j => ?_
    simp only [miss, intervalIntegral.integral_div]
    rw [mul_div_cancel₀ _ (sh.pos _).ne']
  · have small := sh.small.trans (sh.per (i.val+1))
    linarith only [small,mul_le_mul_of_nonneg_left (sh.cheap.trans small) tp.le]

end OAI.NumberTheory.Langlands.Search.Upper

namespace OAI.NumberTheory.Langlands.Search.Upper

open Finset Filter

/-- All one-step bounds needed at finitely many offsets,
with a single fixed distribution of child tests. -/
@[expose] public def Advances {g n : ℕ} (p : Cfg g n)
    (m : Mesh) (V s ε bound : ℝ) {J : Type} (z : J → ℝ) : Prop :=
  ∀ {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
      [CompleteLattice S] [Ranked S] [CutOK S]
      (H : Score L → Score S) (h : S → EReal),
    IsGLift p.Λ H → IsBudget h →
    ∀ {r : ℝ}, 0 < r → r ≤ bound →
      ∀ (i : Ax g) (x y : Tray g n L) (test : Score L) (next : Score L → Prop),
        x.OK p i → test.InRange 0 1 →
        Step H h p r V i x y test next →
        (∀ f, next f → f.InRange 0 1) →
        ∃ (D : Draw) (child : D.I → Score L), (∀ j, next (child j)) ∧
        ∀ u k,
          m.one (miss p H i x test u) (z k) ≤
            D.avg (fun j => ∫ q in (0:ℝ)..1,
              miss p H (i.val+1) y (child j) (u+s+q/V) (z k)) + ε

public theorem advances [Estimates] {I : Type} (d : Setup I) (m : Mesh)
    {V s ε : ℝ} (hp : 0 < V) (sp : 0 < s) (ep : 0 < ε)
    {J : Type} [Fintype J] (z : J → ℝ) :
    ∃ bound > 0, ∀ᶠ w in d.W.f, Advances (d.cfg w) m V s ε bound z := by
  let t := 1/(1/V + s/4)
  have tp : 0 < t := by unfold t; positivity
  have lag : 1/t = 1/V + s/4 := one_div_one_div _
  have lt : t < V := by rw [← one_div_lt_one_div hp tp, lag]; linarith
  have mp := m.pos
  have ef : 0 < errorFactor m t := by unfold errorFactor; positivity
  let η := min (s/4) (ε / errorFactor m t)
  have hn : 0 < η := by unfold η; positivity
  have small : errorFactor m t * η ≤ ε := (le_div_iff₀' ef).mp (min_le_right ..)
  refine ⟨min m.margin (V-t), lt_min m.margin_pos (sub_pos.mpr lt), ?_⟩
  have dp : 0 < m.δ/4 := by positivity
  filter_upwards [Estimates.sharp d hn,
    eventually_all.mpr (fun k => Estimates.clear d (z k) dp),
    eventually_all.mpr (fun k => eventually_all.mpr
      (fun j : Fin m.k => Estimates.clear d (z k + m.off j) dp)),
    eventually_all.mpr (fun k => Estimates.region d (z k) 0 1
      (show 0 < s/4 by positivity))] with w sh cur old reg
  intro L S _ _ _ _ _ _ H h lift budget r rp rb i x y test next ok range step good
  obtain ⟨M,st⟩ := step
  rw [le_min_iff] at rb
  let b : Bank S := ⟨h,M,budget,st.pos⟩
  have tv : t ≤ V-r := by linarith [rb.2]
  obtain ⟨D,F,G,spec,check⟩ :=
    b.checked tp (mul_le_mul_of_nonneg_left tv b.pos.le) st.advance
  choose child le split nxt using (fun j => (spec j).2.2)
  refine ⟨D, child, nxt, fun u k => ?_⟩
  have h := advance m rp rb.1 b ok st sh (cur k H lift)
    (fun j hj => old k ⟨j,mem_range.mp hj⟩ H lift) range hp tp
    (min_le_left ..) lag.le (reg k H lift _ _ st.ok) D F G child check
    (fun j => ⟨(spec j).1,(spec j).2.1,le j,split j,good _ (nxt j)⟩) u
  rw [show 4*(s/4) = s by ring] at h
  exact h.trans (add_le_add le_rfl small)

end OAI.NumberTheory.Langlands.Search.Upper
