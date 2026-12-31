module
public import OAI.NumberTheory.Langlands.LatticeModifications.Ops
public import OAI.NumberTheory.Langlands.LatticeModifications.Delta
public import OAI.CategoryTheory.Langlands.FBWin

/-!
# From assembled windows to bundle

If the mask kernels reduce onto one another from larger windows,
assembly lifts canonically to bundles. No further regularity hypothesis:
the characterization suffices, since reduction makes contributions
to the shorter window. We also lift the universal property to bundle
morphisms, useful for Rees deformations.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
variable {C : Ac} [Abel C] {M : Type*} [GeneralizedBooleanAlgebra M] {Ω : M}

theorem Contrib.exists_desc {U V X : C} {K : M → Sb U} {b : M → Mor U X}
    (h : Contrib Ω K b) {f : Mor U V} (hf : f.Epic) (he : ∀ i, f.ker ≤ (b i).ker) :
    ∃ g, Contrib Ω (fun i => f.push (K i)) g ∧ ∀ i, f ≫ₐ g i = b i := by
  choose g hg using fun i => hf.exists_desc _ (he i)
  refine ⟨g,{
    add := ⟨hf.cancel.mp (by rw [hg, Mor.seq_zero, h.add.bot]),
      fun _ _ d => hf.cancel.mp (by rw [Mor.seq_add, hg, hg, hg, h.add.add d])⟩
    supp := fun _ => hf.cancel.mp (by rw [hg, hg, h.supp])
    kill := fun i => by rw [Mor.push_le_iff, ← Mor.ker_seq, hg]; exact h.kill i
  }, hg⟩

variable [Tau C] [Measured C] [LengthComplete C]

theorem Assembly.exact_act {U V X Y : C} {K : M → Sb U} {L : M → Sb V}
    {b : M → Mor U X} {g : M → Mor V Y} {μ ν : M → ℝ}
    (h : Assembly Ω K μ b) (hg : Assembly Ω L ν g)
    {f : Mor U V} (he : f.Epic) (hf : ∀ i, f.push (K i) = L i)
    {a : ℝ} (hex : ExactA (tau a U) f) :
    ExactA (tau a X) (act b g f) := by
  have hc := h.comm hg (fun i => (hf i).le)
  refine ExactA.iff_range.mpr (le_antisymm ?_ ?_)
  · rw [Mor.range_le_ker_iff]
    refine h.ext fun i => ?_
    rw [← Mor.seq_assoc, ← tau_nat, Mor.seq_assoc, hc, ← Mor.seq_assoc,
      hex.seq_eq_zero, Mor.zero_seq, Mor.seq_zero]
  · let q := (tau a X).range.proj
    have hd (i) : f.ker ≤ (b i ≫ₐ q).ker := by
      rw [← hex.range, Mor.range_le_ker_iff, ← Mor.seq_assoc, tau_nat, Mor.seq_assoc]
      have : tau a X ≫ₐ q = 0 := by rw [← Mor.range_le_ker_iff, Sb.ker_proj]
      rw [this, Mor.seq_zero]
    obtain ⟨u,hu,e⟩ := (h.seq q).exists_desc he hd
    rw [funext hf] at hu
    have e' : act b g f ≫ₐ Mor.extendFamily g u = q :=
      h.ext fun i => by rw [← Mor.seq_assoc, hc, Mor.seq_assoc, hg.extend hu, e]
    unfold q at e'
    rw [← (tau a X).range.ker_proj, ← e']
    exact Mor.ker_le_seq ..

omit [LengthComplete C] in
public theorem prefix_of_len (X : ℝ → C) (r : ℝ)
    (f : ∀ ⦃d e : ℝ⦄, d ≤ e → Mor (X e) (X d))
    (hf : ∀ d e (h : d ≤ e), (f h).Epic)
    (hx : ∀ d e (h : d ≤ e), ExactA (tau d _) (f h))
    (hl : ∀ d, len C (X d) = max d 0 * r)
    {d e : ℝ} (h : d ≤ e) :
    ∃ g, f h ≫ₐ g = tau (e-d) (X e) ∧ g.Monic := by
  have hz : tau e (X e) = 0 := by
    let k := le_refl e
    exact (hf _ _ k).cancel.mp (by rw [← tau_nat, (hx _ _ k).seq_eq_zero, Mor.seq_zero])
  have hv : tau d (X e) ≫ₐ tau (e-d) (X e) = 0 := by
    rcases le_or_gt 0 d with hd | hd
    · rw [← tau_add hd (sub_nonneg.mpr h), add_sub_cancel, hz]
    rcases le_or_gt 0 e with he | he
    · rw [sub_eq_add_neg, tau_add he (neg_nonneg.mpr hd.le), hz, Mor.zero_seq, Mor.seq_zero]
    · rw [tau_nonpos hd.le, ← tau_nonpos he.le, hz, Mor.zero_seq]
  obtain ⟨g,hg⟩ := (hf _ _ h).exists_desc (tau (e-d) _) (by
    rw [← (hx _ _ h).range, Mor.range_le_ker_iff, hv])
  refine ⟨g,hg,(len_faithful C).monic_of_rk ?_⟩
  rcases le_or_gt d 0 with hd | hd
  · refine le_antisymm ((len C).rk_le_src _) ?_
    rw [hl, max_eq_right hd, zero_mul]
    exact (len C).rk_nonneg _
  rw [← (len C).rk_epic_seq (hf _ _ h), hg]
  have k : e - d ≤ e := sub_le_self _ hd.le
  have h' := (len C).rk_add (hx _ _ k)
  rw [(len C).rk_epic (hf _ _ k), hl, hl, max_eq_left (sub_nonneg.mpr h),
    max_eq_left (hd.le.trans h)] at h'
  rw [hl, max_eq_left hd.le]
  linarith

public section

omit [Tau C] in
theorem Assembly.reuse {V X Y : C} {K : M → Sb V} {b : M → Mor V X}
    {g : M → Mor V Y} {μ ν : M → ℝ}
    (h : Assembly Ω K μ b) (k : Assembly Ω K ν g) :
    Assembly Ω K μ g :=
  let e := tendsto_nhds_unique k.tendsto_stage_len h.tendsto_stage_len
  ⟨k.toContrib,h.toMaskBound,k.attains.trans e,k.generates⟩

omit [Tau C] in
theorem collect_spec {V : C} {K : M → Sb V} {μ : M → ℝ}
    (h : ∃ (X : C) (b : M → Mor V X), Assembly Ω K μ b) :
    Assembly Ω K μ (collect Ω K).β := by
  obtain ⟨X,b,h⟩ := h
  have : ∃ ν, Assembly Ω K ν (collect Ω K).β :=
    Classical.epsilon_spec (p := fun d => ∃ ν, Assembly Ω K ν (DeltaData.β d))
      ⟨⟨X,b⟩,μ,h⟩
  obtain ⟨ν,k⟩ := this
  exact h.reuse k

variable {V W X Y : FB C}

variable {K : ∀ d, M → Sb (win d V)} {μ : M → ℝ}

theorem collectBundle_spec
    (h : ∃ (X : FB C) (b : M → Mor V X), BundleAssembly Ω K μ b) :
    BundleAssembly Ω K μ (collectBundle Ω K).β := by
  obtain ⟨X,b,h⟩ := h
  have : ∃ ν, BundleAssembly Ω K ν (collectBundle Ω K).β :=
    Classical.epsilon_spec (p := fun d => ∃ ν, BundleAssembly Ω K ν (DeltaData.β d))
      ⟨⟨X,b⟩,μ,h⟩
  obtain ⟨ν,k⟩ := this
  exact fun d => (h d).reuse (k d)

theorem bundle_exists
    (hk : ∀ d e (h : d ≤ e) i, (down V h).push (K e i) = K d i)
    (hh : ∀ d, ∃ (X : C) (b : M → Mor (win d V) X),
      Assembly Ω (K d) (fun i => max d 0 * μ i) b) :
    ∃ (X : FB C) (b : M → Mor V X), BundleAssembly Ω K μ b := by
  choose X b hb using hh
  let f {d e : ℝ} (h : d ≤ e) := act (b e) (b d) (down V h)
  have hc (d e) (h : d ≤ e) (i) : b e i ≫ₐ f h = down V h ≫ₐ b d i :=
    (hb e).comm (hb d) (fun i => (hk d e h i).le) _
  have he (d e) (h : d ≤ e) : (f h).Epic :=
    (hb e).epic (hb d) (fun i => (hk d e h i).le) (epic_down V h)
  have hx (d e) (h : d ≤ e) : ExactA (tau d _) (f h) :=
    (hb e).exact_act (hb d) (epic_down V h) (hk d e h) (exact_tau_down V h)
  let T : FB.Tower C := {
    obj := X
    down := f
    trans := fun h k => (hb _).ext fun i => by
      rw [← Mor.seq_assoc, hc, Mor.seq_assoc, hc, ← Mor.seq_assoc, down_trans, hc]
    epic := he _ _
    exact := hx _ _
    prefix_exists := prefix_of_len X (μ Ω) (@f) he hx (fun d => (hb d).attains)
  }
  exact ⟨T.toFB, fun i => FB.mkMor (fun d => b d i) (fun h => (hc _ _ h i).symm), hb⟩

namespace BundleAssembly
variable {b : M → Mor V X} (h : BundleAssembly Ω K μ b)
include h

omit [LengthComplete C] in
theorem ext {f f' : Mor X Y} (hf : ∀ i, b i ≫ₐ f = b i ≫ₐ f') : f = f' :=
  FB.ext fun d => (h d).ext fun i => by rw [← AF.map_seq, hf, AF.map_seq]

theorem extend {g : M → Mor V Y}
    (hg : ∀ d, Contrib Ω (K d) (fun i => (win d).map (g i))) (i : M) :
    b i ≫ₐ Mor.extendFamily b g = g i := by
  let f (d) := Mor.extendFamily (fun i => (win d).map (b i)) (fun i => (win d).map (g i))
  have hf (d) (i) : (win d).map (b i) ≫ₐ f d = (win d).map (g i) :=
    (h d).extend (hg d) i
  suffices hx : ∃ F, ∀ i, b i ≫ₐ F = g i from Classical.epsilon_spec hx i
  refine ⟨FB.mkMor f ?_, fun i => FB.ext fun d => by rw [AF.map_seq, FB.win_mkMor, hf]⟩
  intro d e he
  refine (h e).ext fun i => ?_
  rw [← Mor.seq_assoc, ← down_nat, Mor.seq_assoc, hf, down_nat,
    ← Mor.seq_assoc ((win e).map (b i)), hf]

theorem seq_projector (a i : M) : b i ≫ₐ projector b a = b (a ⊓ i) :=
  h.extend (fun d => (h d).cut (h d).anti _ _ inf_le_left) _

variable {L : ∀ d, M → Sb (win d W)} {ν : M → ℝ} {g : M → Mor W Y}

theorem comm (hg : BundleAssembly Ω L ν g) {f : Mor V W}
    (hf : ∀ d i, ((win d).map f).push (K d i) ≤ L d i) (a : M) :
    b a ≫ₐ act b g f = f ≫ₐ g a :=
  h.extend (fun d => by simpa using (hg d).pre _ (hf d)) _

theorem win_act (hg : BundleAssembly Ω L ν g) {f : Mor V W}
    (hf : ∀ d i, ((win d).map f).push (K d i) ≤ L d i) (d : ℝ) :
    (win d).map (act b g f) =
      act (fun i => (win d).map (b i)) (fun i => (win d).map (g i)) ((win d).map f) :=
  (h d).ext fun i => by rw [← AF.map_seq, h.comm hg hf, AF.map_seq, (h d).comm (hg d) (hf d)]

theorem strictEpi (hg : BundleAssembly Ω L ν g) {f : Mor V W}
    (hf : ∀ d i, ((win d).map f).push (K d i) ≤ L d i) (he : f.StrictEpi) :
    (act b g f).StrictEpi := by
  intro d
  rw [h.win_act hg hf d]
  exact (h d).epic (hg d) (hf d) (he d)

end BundleAssembly
end
end OAI.NumberTheory.Langlands.LatticeModifications
