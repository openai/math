module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Sheets
import OAI.NumberTheory.Langlands.PhaseFold
import OAI.NumberTheory.Langlands.FinPlace.PhaseValid
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChamberClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartRig
import OAI.NumberTheory.Langlands.AR.Maps
import OAI.NumberTheory.Langlands.AR.Determinant

/-!
# Sheet interpolation on packet charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open scoped Ac
open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {L : Panel.Law Ω}
  {C : Chart A}

private lemma fit {ν} (h : FitsCut D ν) : Rig.Fit D ν := ⟨h.1, h.2⟩

theorem traffic (g : A.Good L) (H : C.Law) : Traffic C := by
  have R := H.rig_law hubAPI g
  exact {
    flat := R.flat
    single h := H.single h
    mono h := R.mono_mark (fit h)
    self h := R.self (fit h)
    comp h k m := R.trans (fit h) (fit k) (fit m)
    degree h k e := R.flat.d_pull (H.proj_epic h k e)
    identity h v l u := by
      refine Eq.trans ?_ ((A.ar.winAt v l u).map_aid _)
      exact A.ar.winAt_map_congr _ (by rw [A.ar.gen.map_aid]; exact R.self (fit h)) _ _
    path h k m a b v l u := by
      refine Eq.trans ((A.ar.winAt v l u).map_seq _ _).symm ?_
      exact A.ar.winAt_map_congr _ (by
        rw [A.ar.gen.map_seq]
        exact R.trans (fit h) (fit k) (fit m) a b) _ _
    strict h k e v l u := by
      rw [← H.proj_ker h k e]
      exact ⟨(R.flat.strict _).epic (H.proj_epic h k e) v l u, ((R.flat.strict _).sp_ker ..).symm⟩
    lands h k e x v := A.ar.sp_naturalAt v _ (H.proj_mark h k e x).le
    digit h k e q a v l u := by
      rw [← H.proj_digit h k e q a]
      exact (R.flat.sp_push_zero _ (H.d_digit h q a) v l u).symm
  }

/-- If disjoint by inertia row on one period, disjoint after folding. -/
private lemma apart {G : Type} [Finite G] (p : PhaseData G) (pos : 0 < p.L)
    {x y : StepProfile G} {a} (hx : x.support ≤ Band.Ico a (a + p.L))
    (hy : y.support ≤ Band.Ico a (a + p.L))
    (h : ∀ s g j, p.row g = p.row j → x s g = 0 ∨ y s j = 0) :
    p.Apart x y := by
  intro t k
  obtain ⟨i, hi⟩ := (existsUnique_add_zsmul_mem_Ico pos t a).exists
  rw [zsmul_eq_mul] at hi
  let t' := t + i * p.L
  let k' := (p.step ^ i) k
  have back {x : StepProfile G} (hx : x.support ≤ Band.Ico a (a+p.L)) :
      p.fold x t k = ∑' g : {g // p.row g = k'}, x t' g := by
    calc
      _ = p.fold x t' k' := (p.fold_period _ _ _ _).symm
      _ = p.raw x t' k' := (p.raw x).fold_of_short pos p.step (x.lump_support _ hx) hi _
      _ = _ := x.lump_fiber ..
  rw [back hx, back hy]
  by_cases hz : ∀ g : {g // p.row g = k'}, x t' g = 0
  · left
    simp_rw [hz]
    exact tsum_zero
  · obtain ⟨g, hg⟩ := not_forall.mp hz
    right
    exact (tsum_congr fun j => (h _ _ _ (g.property.trans j.property.symm)).resolve_left hg).trans tsum_zero

theorem tests (r : Request K P) (v : FinPlace P) : Tests r v := by
  have V : (r.phase v).Valid := (r.basePlace v).phaseData_valid
  exact {
    valid := V
    adm h he b g := le_trans (mul_le_mul_of_nonneg_right (h b g)
      (Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le))) he
    mass h := by
      simpa only [K.card_G] using ((r.phase v).mass_eq_iff V.L_pos _).mpr h
    cost {x b} h := calc
      _ ≤ b / (r.phase v).e * (r.phase v).L := V.cost_le (fun k => by
        rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr V.e_pos.ne')]
        exact (r.phase v).peak_le _ (fun t => h t k))
      _ = b * paperA r v := by unfold paperA; ring
    short h t := V.cost_short t h
    apart := apart (r.phase v) V.L_pos
  }

variable (g : A.Good L) (H : C.Law) (v : FinPlace P)
  {ν : Digits} (h : FitsCut D ν)
include g H h

/-- If a profile would still fit after shrinking away from p, then shrinking
identifies its specialization: image has equal length. -/
private lemma away {μ} (k : FitsCut D μ) (e : ν ≤ μ) (q : μ v.p = ν v.p)
    {x} (a : Admit r D x) (c : (r.phase v).cost x ≤ rest D μ) (l u) :
    (project C v ν μ l u).push (image C v ν x l u) = image C v μ x l u := by
  have T := traffic g H
  have old := hubAPI g H h v
  have new := hubAPI g H k v
  have inject : image C v ν x l u ⊓ (project C v ν μ l u).ker = ⊥ := by
    rw [(T.strict h k e ..).2]
    exact old.away a (sub_nonneg.mpr e) (by simp [q])
      (le_trans (add_le_add_left c _) (rest_total_sub D μ ν).le) l u
  have length := (len _).sb_push_add (project C v ν μ l u) (image C v ν x l u)
  rw [inject, Length.sb_bot, add_zero] at length
  refine eq_of_le_of_rk_ge (T.lands h k e ..) ?_
  refine le_trans ?_ length.ge
  change rk (A.ar.sp ..) ≤ rk (A.ar.sp ..)
  rw [A.ar.rk_sp, A.ar.rk_sp, new.rk_mark a c, old.rk_mark a (c.trans (rest_anti D e))]

private lemma disjoint {x y} (p : (r.phase v).Apart x y) (a : Admit r D (x+y))
    (c : (r.phase v).cost (x+y) ≤ rest D ν) (l u) :
    image C v ν x l u ⊔ image C v ν y l u = image C v ν (x+y) l u := by
  have T := traffic g H
  have hub := hubAPI g H h v
  have xle : x ≤ x+y := le_self_add
  have yle : y ≤ x+y := le_add_self
  have room {z} (e : z ≤ x+y) : (r.phase v).cost z ≤ rest D ν :=
    ((r.phase v).cost_mono (tests r v).valid.L_pos e).trans c
  have rank {z} (e : z ≤ x+y) :
      rk (image C v ν z l u) = max (u-l) 0 * z.mass := by
    rw [image, A.ar.rk_sp, hub.rk_mark (a.mono e) (room e)]
  have inc {z} (e : z ≤ x+y) : image C v ν z l u ≤ image C v ν (x+y) l u :=
    A.ar.sp_mono v (T.mono h a e) l u
  have sep : image C v ν x l u ⊓ image C v ν y l u = ⊥ :=
    hub.apart (a.mono xle) (a.mono yle) p (room (sup_le xle yle)) l u
  refine eq_of_le_of_rk_ge (sup_le (inc xle) (inc yle)) ?_
  rw [rank le_rfl, StepProfile.mass_add, mul_add, ← rank xle, ← rank yle,
    ← rk_sup_add_rk_inf, sep, Sb.rk_bot, add_zero]

private lemma pieces {ι : Type} (f : ι → StepProfile K.G)
    (p : Pairwise (fun i j => (r.phase v).Apart (f i) (f j)))
    (S : Finset ι)
    (a : Admit r D (∑ i ∈ S, f i)) (c : (r.phase v).cost (∑ i ∈ S, f i) ≤ rest D ν) (l u) :
    image C v ν (∑ i ∈ S, f i) l u = S.sup (fun i => image C v ν (f i) l u) := by
  classical
  have pos := (tests r v).valid.L_pos
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sup_empty, image, H.zero h, A.ar.sp_bot]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi] at a c ⊢
    rw [Finset.sup_insert, ← ih (a.mono le_add_self)
      (((r.phase v).cost_mono pos le_add_self).trans c)]
    refine (disjoint g H v h ?_ a c l u).symm
    intro t k
    rw [(r.phase v).fold_sum pos]
    exact or_iff_not_imp_left.mpr fun b =>
      Finset.sum_eq_zero fun _ hj => (p (ne_of_mem_of_not_mem hj hi).symm t k).resolve_left b

omit g H h in
private lemma scale {a b : ℝ} (ha : 0 ≤ a) (e : a ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ t*b = a := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨0, le_rfl, zero_le_one, zero_mul _⟩
  have hb := ha.trans_le e
  exact ⟨a/b, by positivity, (div_le_one hb).mpr e, div_mul_cancel₀ _ hb.ne'⟩

omit h in
theorem sheets : Sheets C v where
  rank h := (hubAPI g H h v).rk_mark
  away h := away g H v h
  pieces h _ _ f p := pieces g H v h f p _
  fill {ν μ} h k e q {x} a p t l u := by
    have mass := (tests r v).mass p
    rw [mass] at t
    have pos : (0:ℝ) < K.d := by exact_mod_cast K.d_pos
    obtain ⟨b, hb, hb', eq⟩ := scale k.rest_nonneg ((mul_le_mul_iff_right₀ pos).mp t)
    let y := x.scale b
    have yle : y ≤ x :=
      (StepProfile.scale_mono le_rfl hb').trans (StepProfile.scale_one _).le
    have c : (r.phase v).cost y ≤ rest D μ := by
      rw [show y = x.scale b from rfl, (r.phase v).cost_scale (tests r v).valid.L_pos,
        max_eq_left hb, eq]
    have top : C.mark μ y = ⊤ := by
      apply eq_of_le_of_rk_ge le_top
      rw [Sb.rk_top, H.len k, (hubAPI g H k v).rk_mark (a.mono yle) c,
        StepProfile.mass_scale, max_eq_left hb, mass, mul_left_comm b, eq]
    apply top_unique
    have smaller := A.ar.sp_mono v ((traffic g H).mono h a yle) l u
    refine le_trans ?_ ((project C v ν μ l u).push_mono smaller)
    change ⊤ ≤ Mor.push _ (image C v ν y l u)
    rw [away g H v h k e q (a.mono yle) c, image, top, A.ar.sp_top]

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
