module

public import OAI.NumberTheory.ShaAV.Mark.API
public import OAI.NumberTheory.ShaAV.Mark.Outer
public import OAI.NumberTheory.ShaAV.Seed.Inner.Patch
import OAI.NumberTheory.ShaAV.Mark.Inertia
import OAI.NumberTheory.ShaAV.Mark.Constants
import OAI.NumberTheory.ShaAV.Seed.SecBasic

/-! ## Targets and stable marking -/

public section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Inner

variable [NNData] [NNTheory] [MetricKit] [SmoothKit] [Pads]

section

variable {X : AV} [X.Standard] [X.Algebraic]
variable {p : Nat.Primes} {e : Pad p} {K : Amb} {m L : ℕ}
variable {ι : Type} [Fintype ι] {z : ι → X} {k : ι → X.ι}

local notation "w" => World.fin e

lemma Setup.success (S : Setup X e K m L z k) (hg : 0 < X.g)
    {f : Fin X.g → X → ℂ} (hf : ∀ i, f i ∈ X.forms L)
    (hb : ∀ i x, X.fee 1 L w (f i) x ≤ 1)
    (outer : Outer X e L z f)
    (inner : ∀ a, Results X w (z a)
      (fun i => m * X.factor i) (fun i => (p.val : ℝ)⁻¹ ^ X.wt i) L f) :
    Success X e K m L z f where
  count a := by
    rw [(inner a).count, Finset.prod_mul_distrib, X.factor_prod hg]
    simp [mul_comm]
  transverse x hx := by
    by_cases h : ∀ a, 1 ≤ X.chord w (z a) x
    · exact (outer.simple S.good hf hb h hx).1
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [PV.chord_comm] at ha
    exact (inner a).transverse hx ha
  fixed hpad x hx hrat g hi hfix hy := by
    have hc := hrat.chord_inertia (S.defined hfix).toStable hi
    by_cases h : ∀ a, 1 ≤ X.chord w (z a) x
    · exact (outer.simple S.good hf hb h hx).2 _ hy hc
    push Not at h
    obtain ⟨a,ha⟩ := h
    rw [PV.chord_comm] at ha
    have hd : X.chord w (X.act g x) (z a) < 1 :=
      (X.chord_triangle_ultra w _ x _).trans_lt (max_lt hc ha)
    exact (inner a).separated hy hd hx ha fun i =>
      inertia_parameter S.defined hpad (S.rat a) hrat hi hfix ((inner a).radius hx ha i)

end

variable [DiscKit] [BertiniTheory] [PacketKit] [PatchKit]

lemma target (arc : ∀ {X : AV} {K : Amb}, X.Defined K → (X.param.arc 0).Rat K) :
    Target where
  target X _ _ hg := by
    obtain ⟨C,hC⟩ := marking_constants X
    refine ⟨C, ?_⟩
    intro m L hm ι _ hd p hp e K hK z hz hsep
    obtain ⟨good,hRob,hp',degree⟩ := hC m L _ hd p hp e
    let w := World.fin e
    choose k hk using fun a => X.exists_peak w (z a)
    have S : Setup X e K m L z k :=
      ⟨good,hK,hz,hk,fun {_ _} h => (hsep _ _ h).ge,degree⟩

    -- Request a binomial jet. On weighting parameters by powers of p,
    -- this will give a split-simple diagonal system on the special fiber.
    let n (i) := m * X.factor i
    let N := m * X.e
    let c := (p.val : ℂ) ^ N
    let r := (p.val : ℝ)⁻¹
    have hr : 0 < r := inv_pos.mpr (by exact_mod_cast p.property.pos)
    have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast p.property.one_lt)
    have hN : 0 < N := Nat.mul_pos hm X.e_pos
    have vc : w.v c = r ^ N := by simp [c,w,r,World.v_p]
    have hc : 0 < w.v c := vc.symm ▸ pow_pos hr _
    have hc' : w.v c < 1 := vc.trans_lt (pow_lt_one₀ hr.le hr' hN.ne')
    have hcK : c ∈ K := K.pow_mem (natCast_mem K p.val) N
    obtain ⟨t,ht,hcov,hfee,hjet,houter⟩ :=
      S.outer (arc hK) hRob (fun i _ => binomial i (n i) c)
        (fun i _ => coeff_binomial_mem hcK i (n i))
        (fun i _ => coeff_binomial_int w hc'.le i (n i))

    refine ⟨t, ht, hcov, hfee, ?_⟩
    intro f hf happ hnear
    have bound (i x) : X.fee 1 L w (f i) x ≤ 1 := by
      rw [← sub_add_cancel (f i) (t i)]
      exact (X.fee_add_le ..).trans (max_le ((happ i x).trans hr'.le) (hfee i x))
    apply S.success hg hf bound (houter.perturb good ht hf hr' happ)
    intro a

    -- Apply the patch lemma on this marked disk.
    have hn (i) : 0 < n i := Nat.mul_pos hm (X.factor_pos i)
    have hu (i) : w.v (n i : ℂ) = 1 := by
      have hl : n i ≤ m * X.e := Nat.mul_le_mul_left m (X.factor_le i)
      exact (World.v_nat_unit e _).mpr (Nat.not_dvd_of_pos_of_lt (hn i) (hl.trans_lt hp'))
    have hw (i) : n i * X.wt i = N := by simp [n,N,mul_assoc,X.factor_mul_wt]
    have scale (i) : (r ^ X.wt i) ^ n i = w.v c := by rw [vc,pow_right_comm,← pow_mul,hw]
    have hB : r ^ (N+1) < w.v c := by
      rw [pow_succ,← vc]
      exact mul_lt_of_lt_one_right hc hr'
    apply PatchKit.patch good.disc good.slack (hk a) hn hu hc hc' (fun _ => pow_pos hr _)
      scale hN (fun i => (hw i).le) hf ht (fun i => hjet i a) bound hB
    intro i s hs
    apply hnear i a
    have hs' : w.sup s ≤ r :=
      w.sup_le hr.le fun j => (hs j).le.trans (pow_le_of_le_one hr.le hr'.le (X.wt_pos j).ne')
    rw [good.disc.add_chord_zero _ (hs'.trans_lt hr')]
    exact hs'

end SAV.Mark
