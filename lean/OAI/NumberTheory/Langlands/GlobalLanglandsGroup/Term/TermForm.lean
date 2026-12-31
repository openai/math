module

import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.RealizationBasic
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermLevi
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term.TermBasic
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.AdelicHeight
public import OAI.NumberTheory.Langlands.MGL.ArchAPI

/-!
# Bounded cuspidal forms on the Levi

From an invariant distribution, cuspidal on each block, restrict to
det-norm-one on each block and show boundedness, uniform on compact
sets of level inputs. Use rapid decay on one block at a time.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term

open Filter _root_.MeasureTheory MGL Topology

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
  {π : HilbRep (MGL n (Adele F))}
  {ι : Type} [Fintype ι] [LinearOrder ι] {s : Blocks n ι}
  {L : π.ASmooth →ₗ[ℂ] ℂ}

local notation "G" => MGL n (Adele F)
local notation "B" i:max => MGL (s.size i) (Adele F)

open Function

/-- Raw form (no exponent shift). -/
def raw (s : Blocks n ι) (L : π.ASmooth →ₗ[ℂ] ℂ) : π.ASmooth →ₗ[ℂ]
    ((∀ i, MGL (s.size i) (Adele F)) → ℂ) where
  toFun v x := L (π.aρ (s.block x) v)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma raw_mul (v : π.ASmooth) (x y : ∀ i, B i) :
    raw s L v (x * y) = raw s L (π.aρ (s.block y) v) x := by
  change L (π.aρ (s.block _) _) = _
  rw [map_mul, π.aρ_mul]
  rfl

lemma raw_cont (hL : Invariant π s L) {m : ℕ} (hm : 0 < m) :
    Continuous (fun p : π.aLevel m × (∀ i, B i) => raw s L p.1 p.2) := by
  obtain ⟨_, _, _, h⟩ := hL.bound
  let c : Continuous (fun p : π.aLevel m × (∀ i, B i) => (p.1, s.block p.2)) :=
    continuous_fst.prodMk (s.continuous_block.comp continuous_snd)
  simp only [show ∀ v x, raw s L v x = L (π.aρ (s.block x) v) from fun _ _ => rfl]
  simpa only [comp_def] using
    (HilbRep.continuous_on_level (ℓ := L) (fun _ => h.continuous) hm).comp c

lemma upd_mul (i : ι) (x : ∀ i, B i) (g k : B i) :
    update x i (g*k) = Pi.mulSingle i g * update x i k := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

lemma upd_mul' (i : ι) (x : ∀ i, B i) (g k : B i) :
    update x i (g*k) = update x i g * Pi.mulSingle i k := by
  funext j
  by_cases hj : j = i
  · subst j; simp
  · simp [hj]

lemma raw_rat (hL : Invariant π s L) (v) (x : ∀ i, B i) (i : ι) (γ g) :
    raw s L v (update x i (rat γ * g)) = raw s L v (update x i g) := by
  rw [upd_mul, raw_mul]
  exact hL.ins i γ _

lemma raw_cusp (hc : Cuspidal π s L) (v) (x : ∀ i, B i) (i : ι) :
    IsCuspidal (fun g => raw s L v (update x i g)) := by
  have h g : update x i g = Pi.mulSingle i g * update x i 1 := by simpa using upd_mul i x g 1
  simp_rw [show (fun g => raw s L v (update x i g)) =
    (fun g => raw s L (π.aρ (s.block (update x i 1)) v) (Pi.mulSingle i g)) by
      funext g; rw [h, raw_mul]]
  exact hc _ i

private lemma insertArch (s : Blocks n ι) (i : ι) :
    ∃ φ : ArchGL (s.size i) F →ₜ* ArchGL n F,
      ∀ g, ofArch (φ g) = s.block (Pi.mulSingle i (ofArch g)) := by
  refine ⟨⟨arch.comp ((insertBlock s i).comp ofArch),
    continuous_arch.comp ((continuous_insert s i).comp continuous_ofArch)⟩, fun g => ?_⟩
  refine ext_eval fun v => ?_
  cases v with
  | infinite => rfl
  | finite v =>
    rw [eval_ofArch_finite, s.eval_block, ← map_one s.block]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j; simp
    · simp [hj]


variable {m : ℕ}

lemma raw_bound [NeZero n] [HaveAutoGrowth] [HaveArchDecay F] (hu : π.Unitary)
    (hs : ∀ i, 0 < s.size i) (hL : Invariant π s L) (hc : Cuspidal π s L)
    (hm : 0 < m) (S : Finset ι) :
    ∃ d : ℕ, ∀ V : Set (π.aLevel m), IsCompact V →
      ∃ C : ℝ, 0 < C ∧ ∀ v ∈ V, ∀ x : ∀ i, B i,
        (∀ i ∈ S, detNorm (x i) = 1) →
        ‖raw s L v x‖ ≤ C * (∏ i ∈ Sᶜ, height (x i)) ^ d := by
  induction S using Finset.induction with
  | empty =>
    obtain ⟨d, hd⟩ := hL.bounded
    obtain ⟨D, C, hC, hb⟩ := hd.growth hu
    refine ⟨D, fun V hV => ?_⟩
    obtain ⟨A, hA⟩ := hV.bddAbove_image ((π.continuous_aSemi d).comp
      continuous_subtype_val).continuousOn
    refine ⟨C * m ^ d * max A 1, by positivity, fun v hv x _ => ?_⟩
    rw [Finset.compl_empty]
    have hAv : π.aSemi d v ≤ max A 1 := (hA ⟨v, hv, rfl⟩).trans (le_max_left ..)
    have h0 := height_pos (s.block x)
    calc
      _ ≤ C * height (s.block x) ^ D * m ^ d * π.aSemi d v := hb _ _ hm _ v.property
      _ ≤ C * (∏ i, height (x i)) ^ D * m ^ d * max A 1 := by
        have hh := s.height_block_le x
        have h1 := h0.trans_le hh
        gcongr
      _ = _ := by ring
  | @insert i S hi ih =>
    obtain ⟨d, hd⟩ := ih
    let X := {x : ∀ i, B i // ∀ j ∈ S, detNorm (x j) = 1}
    let w (x : X) := (∏ j ∈ (insert i S)ᶜ, height (x.1 j)) ^ d
    have wpos x : 0 < w x := pow_pos (Finset.prod_pos fun _ _ => height_pos _) _
    let f (x : X) (v : π.ASmooth) (g : B i) := raw s L v (update x.1 i g) / w x
    have bd (x : X) (v g C) : ‖f x v g‖ ≤ C ↔
        ‖raw s L v (update x.1 i g)‖ ≤ C * w x := by
      simp [f, abs_of_pos (wpos x), div_le_iff₀ (wpos x)]
    obtain ⟨φ, hφ⟩ := insertArch (F := F) s i
    have hp : ArchPacket π m φ f := by
      constructor
      · intros; ext; simp [f, add_div]
      · intros; ext; simp [f, mul_div_assoc]
      · intros
        dsimp [f]
        rw [upd_mul', raw_mul, hφ]
      · intros
        dsimp [f]
        rw [raw_rat hL]
      · intro x
        dsimp only [f]
        apply Continuous.div_const
        have c : Continuous (fun p : π.aLevel m × B i => (p.1, update x.1 i p.2)) :=
          continuous_fst.prodMk <| (continuous_update i).comp <|
            (continuous_const (y := x.1)).prodMk continuous_snd
        simpa only [comp_def] using (raw_cont hL hm).comp c
      · refine ⟨m, hm, fun x v hv g k hk => ?_⟩
        dsimp [f]
        rw [upd_mul', raw_mul, π.mem_aLevel_iff.mp hv]
        rw [s.block_mem_levelK]
        intro j
        by_cases hj : j = i
        · subst j; simpa
        · simp [hj]
      · refine ⟨d, fun V hV => ?_⟩
        obtain ⟨C, hC, b⟩ := hd V hV
        refine ⟨C, hC, fun x v hv g => (bd ..).mpr ?_⟩
        refine (b v hv _ ?_).trans (le_of_eq ?_)
        · intro j hj
          have hji : j ≠ i := by rintro rfl; contradiction
          simpa [hji] using x.2 j hj
        · have he : Sᶜ = insert i (insert i S)ᶜ := by
            ext j
            by_cases hj : j = i
            · subst j; simp [hi]
            · simp [hj]
          rw [he, Finset.prod_insert (by simp), update_self, mul_pow, ← mul_assoc]
          simp only [w]
          congr 2
          exact Finset.prod_congr rfl fun j hj => by simp at hj; simp [hj.1]
    have hf x : ∀ v ∈ π.aLevel m, IsCuspidal (f x v) := by
      intro v _ a b h ha hb g
      simp only [f, integral_div, raw_cusp hc v x.1 i a b h ha hb g, zero_div]
    refine ⟨d, fun V hV => ?_⟩
    obtain ⟨C, hC, b⟩ := HaveArchDecay.rapid (hs i) hp hf 0 hV
    refine ⟨C, hC, fun v hv x hx => ?_⟩
    let x' : X := ⟨x, fun j hj => hx j (Finset.mem_insert_of_mem hj)⟩
    have b' : ‖f x' v (x i)‖ ≤ C := by simpa using b x' v hv (x i) (hx i (by simp))
    simpa [w, x'] using (bd ..).mp b'


def ctr (x : ∀ i, B i) : ∀ i, B i := fun i => centered (x i)

lemma ctr_update (i : ι) (x : ∀ i, B i) g :
    ctr (update x i g) = update (ctr x) i (centered g) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [ctr]
  · simp [ctr, hj]

variable (s L) in
/-- Form centered on each factor. -/
def form : π.ASmooth →ₗ[ℂ] ((∀ i, B i) → ℂ) where
  toFun v x := raw s L v (ctr x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

lemma form_apply (v : π.ASmooth) x : form s L v x = raw s L v (ctr x) := rfl

lemma form_one (v : π.ASmooth) : form s L v 1 = L v := by
  change L (π.aρ (s.block (ctr 1)) _) = _
  rw [show ctr (s := s) (F := F) 1 = 1 by ext1; simp [ctr], map_one, π.aρ_one]

lemma form_cont (hL : Invariant π s L) (hm : 0 < m) :
    Continuous (fun p : π.aLevel m × (∀ i, B i) => form s L p.1 p.2) := by
  have c : Continuous (fun p : π.aLevel m × (∀ i, B i) => (p.1, ctr p.2)) :=
    continuous_fst.prodMk <| continuous_pi fun i =>
      continuous_centered.comp <| (continuous_apply i).comp continuous_snd
  simpa only [form_apply, comp_def] using (raw_cont hL hm).comp c

lemma form_bound [NeZero n] [HaveAutoGrowth] [HaveArchDecay F] (hu : π.Unitary)
    (hs : ∀ i, 0 < s.size i) (hL : Invariant π s L) (hc : Cuspidal π s L)
    (hm : 0 < m) (V : Set (π.aLevel m)) (hV : IsCompact V) :
    ∃ C : ℝ, 0 < C ∧ ∀ v ∈ V, ∀ x, ‖form s L v x‖ ≤ C := by
  obtain ⟨d, hd⟩ := raw_bound hu hs hL hc hm Finset.univ
  obtain ⟨C, hC, b⟩ := hd V hV
  refine ⟨C, hC, fun v hv x => ?_⟩
  simpa [form_apply] using b v hv (ctr x) fun i _ => detNorm_centered _

lemma form_rat (hL : Invariant π s L) (v) (x : ∀ i, B i) (i : ι) (γ g) :
    form s L v (update x i (rat γ * g)) = form s L v (update x i g) := by
  simp only [form_apply, ctr_update, map_mul, centered_of_detNorm (detNorm_rat _), raw_rat hL]

lemma form_split (v) (x : ∀ i, B i) (i : ι) t g :
    form s L v (update x i (split _ F t * g)) = form s L v (update x i g) := by
  simp only [form_apply, ctr_update, map_mul, centered_split, one_mul]

lemma form_cusp (hc : Cuspidal π s L) (v) (x : ∀ i, B i) (i : ι) :
    IsCuspidal (fun g => form s L v (update x i g)) := by
  intro a b h ha hb g
  have e (u : (Blocks.bin a b h).unipotent (Adele F)) : centered u.1 = u.1 := by
    apply centered_of_detNorm
    change uvol (det u.1) = _
    rw [Blocks.det_of_mem_unipotent _ u.2, map_one]
  simp only [form_apply, ctr_update, map_mul, e]
  exact raw_cusp hc _ _ i a b h ha hb _

lemma form_unip (hL : Invariant π s L) {u} (hu : u ∈ s.lowerUnipotent (Adele F)) (v) :
    form s L (π.aρ u v) = form s L v :=
  funext fun x => hL.unip_after (ctr x) hu v

variable {z : ι → ℂ}

lemma Exponents.prod (hz : Exponents π s L z) (t : ι → Multiplicative ℝ) (v) :
    L (π.aρ (s.block (fun i => split _ F (t i))) v) =
      (∏ i, Complex.exp (z i * (t i).toAdd)) * L v := by
  let r (a : ι → Multiplicative ℝ) : ∀ i, B i := fun i => split _ F (a i)
  change L (π.aρ (s.block (r t)) _) = _
  induction t using Pi.mulSingle_induction generalizing v with
  | one =>
    rw [show r 1 = 1 by funext i; simp [r], map_one, π.aρ_one]
    simp
  | mul t u ht hu =>
    rw [show r (t*u) = r t * r u from funext fun _ => map_mul _ _ _,
      map_mul, π.aρ_mul, ht, hu]
    simp [mul_add, Complex.exp_add, Finset.prod_mul_distrib, mul_assoc]
  | mulSingle i a =>
    have e : r (Pi.mulSingle i a) = Pi.mulSingle i (split _ F a) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [r]
      · simp [r, hj]
    rw [e, hz, Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

lemma form_equiv (hz : Exponents π s L z) (v) (g x : ∀ i, B i) :
    form s L (π.aρ (s.block g) v) x = (∏ i, nu (z i) (g i)) * form s L v (x * g) := by
  rw [form_apply, ← raw_mul]
  have e : ctr x * g = (fun i => split _ F (logDet (g i))) * ctr (x * g) := by
    funext i
    simp only [ctr, Pi.mul_apply, map_mul]
    rw [(split_commute ..).left_comm, split_mul_centered]
  rw [e, raw_mul]
  change L (π.aρ (s.block _) _) = _
  rw [hz.prod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  have h := detNorm_pos (g i)
  rw [nu_apply, Complex.cpow_def_of_ne_zero (by exact_mod_cast h.ne'),
    ← Complex.ofReal_log h.le, mul_comm]
  rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Term
