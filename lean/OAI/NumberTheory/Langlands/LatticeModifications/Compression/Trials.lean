module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Abundant
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Catalyst

/-!
# Existence of full finite presentations

Arbitrarily accurate approximations on full boxes, and the basic API for
`trials`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Filter

variable {ι B : Type} [AddCommGroup B] {σ : V ι}
  {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D}

/-- Any catalyst on the grid gives a full box when the sides are sufficiently
divisible. -/
lemma Catalyst.Valid.ev_full {d : ℕ+} {a : Catalyst ι B}
    (hc : a.Valid (grid (grain σ d) B)) :
    ∀ᶠ n in abundant, Stage.Full ⟨a, homBox ι d n⟩ σ := by
  obtain ⟨H,h⟩ := hc.exists_models
  let K := grid (grain σ d) B
  filter_upwards [ev_dvd _ h.pos] with n hn
  rintro ⟨x,b⟩ hx hb
  obtain rfl : b = 0 := hb
  obtain ⟨y,hy,rfl⟩ := exists_nsmul_of_spanBox hn (mem_grid_iff.mp hx)
  have hz : (y,0) ∈ K := mem_grid_iff.mpr (net_le_grain σ d hy)
  have hz' : H.relIndex K • (y,0) ∈ H := (H.addSubgroupOf K).nsmul_index_mem ⟨_,hz⟩
  have : (H.relIndex K • y,0) ∈ H := by simpa using hz'
  exact (h.zero_iff (h.le this)).mpr this

lemma Mark.Valid.exists_models [Fintype ι] [Finite B]
    (hv : J.Valid) {g : V ι} (hg : Vpos g) (h : J.J ≤ grid g B) :
    ∃ a : Catalyst ι B, a.Models J.J0 (grid g B) :=
  have := hv.lattice0
  Catalyst.exists_models (J.J0_le.trans h) (relIndex_grid_pos hg (J.J0_le.trans h))

variable [Fintype ι] {ε δ : ℝ}

lemma ev_stage [Finite B] (hm : m.Valid) (hv : J.Valid)
    (h : ∀ᶠ d in abundant,
      J.J ≤ grid (grain m.σ d) B ∧ ∀ v, m.m v ∈ grid (grain m.σ d) B) :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, ∃ a : Catalyst ι B,
      a.Models J.J0 (grid (grain m.σ d) B) ∧
      Stage.Valid ⟨a,homBox ι d n⟩ m J ∧ Stage.Full ⟨a,homBox ι d n⟩ m.σ := by
  filter_upwards [h, ev_supports m.smooth] with d hd hs
  obtain ⟨a,ha⟩ := hv.exists_models (grain_pos hm.pos d) hd.1
  exact ha.ev_full.mono fun n hn =>
    ⟨a,ha,⟨ha.covers le_rfl hd.1, hs n, hd.2⟩,hn⟩

lemma Trial.Good.mono {t} (h : Trial.Good t m J ε) (he : ε ≤ δ) :
    Trial.Good t m J δ where
  change := h.change.mono he
  coord _ := (h.coord _).trans he
  tag := h.tag
  valid := h.valid
  box := h.box.mono he

namespace Trial

omit [AddCommGroup B] [Fintype ι] in
lemma msg_valid (t : Trial ι B M) (h : m.Valid) :
    (t.msg m).Valid :=
  ⟨h.pos,h.fair⟩

lemma mark_valid (t : Trial ι B M) (h : J.Valid) :
    (t.mark J).Valid := h.push ..

/-- A presentation already on-grid. -/
def stay (m : Msg ι B M) (s : Stage ι B) : Trial ι B M :=
  ⟨.refl ..,m.m,s⟩

lemma stay_good {s : Stage ι B} (hs : s.Valid m J) (hb : s.b.Good ε) (he : 0 ≤ ε) :
    (stay m s).Good m J ε where
  change := NearId.refl _ he
  coord _ := by simpa [stay]
  tag _ := rfl
  valid := by simpa only [stay, msg, mark, Mark.push_refl]
  box := hb

lemma stay_input {H : EN.Geo finiteKit} (s : Stage ι B) (m : Msg ι B M)
    (J : Mark ι B D) (T : ℝ) (x : EN.State H D.lab) :
    (stay m s).input m J T x = s.input m J T x := by
  simp [stay, input, msg, mark]

end Trial

lemma IsML.ev_near (J : ML ι B) [IsML J] (h : Vpos σ) (he : 0 < ε) :
    ∀ᶠ d in abundant, ∃ L : V ι ≃ₗ[ℝ] V ι,
      NearId σ L ε ∧ J.push L (.refl _) ≤ grid (grain σ d) B := by
  obtain ⟨c,hc,hw⟩ := IsML.wide J h
  let p := min ε (1/2)
  have hp : 0 < p := lt_min he (by norm_num)
  let k := (Nat.card ι : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  let r := p / ((k+1)*c)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [ev_big hr] with d hd
  have hs : k * r * c ≤ p :=
    calc
      _ ≤ (k+1) * r * c := by gcongr; linarith
      _ = p := by unfold r; field_simp
  obtain ⟨L,hL,hg⟩ := hw.round_grid h (grain_pos h d) hr.le (grain_le h hd) hs
    ((min_le_right ..).trans_lt (by norm_num))
  exact ⟨L,hL.mono (min_le_left ..),hg⟩

lemma ev_trials [Finite B] (hm : m.Valid) (hv : J.Valid) (he : 0 < ε) :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, ∃ t : Trial ι B M,
      t.Good m J ε ∧ t.stage.Full m.σ ∧ t.stage.b = homBox ι d n ∧
      t.stage.a.Models (t.mark J).J0 (grid (grain m.σ d) B) := by
  have := hv.lattice
  filter_upwards [IsML.ev_near J.J hm.pos he, ev_good ι he, ev_big he,
    ev_supports m.smooth] with d h hg hd hs

  obtain ⟨L,near,hle⟩ := h
  have hp := grain_pos hm.pos d
  obtain ⟨a,ha⟩ := (hv.push L (.refl _)).exists_models hp hle
  filter_upwards [hg,ha.ev_full] with n hn full
  let t : Trial ι B M := ⟨L, fun v =>
    (snapV (grain m.σ d) (L (m.m v).1),(m.m v).2), a, homBox ι d n⟩
  exact ⟨t, ⟨near, fun v => snapV_close hm.pos hp he.le (grain_le hm.pos hd) _,
    fun _ => rfl, ⟨ha.covers le_rfl hle, hs n,
      fun _ => mem_grid_iff.mpr (snapV_mem _ _)⟩, hn⟩, full,rfl,ha⟩

lemma exists_trial [Finite B] (hm : m.Valid) (hv : J.Valid) (he : 0 < ε) :
    ∃ t : Trial ι B M, t.Good m J ε ∧ t.stage.Full m.σ := by
  obtain ⟨_,hd⟩ := (ev_trials hm hv he).exists
  obtain ⟨_,t,ht,hf,_⟩ := hd.exists
  exact ⟨_,ht,hf⟩

lemma trials_basis :
    (trials m J).HasBasis (fun ε => 0 < ε) (fun ε => {t | t.Good m J ε}) :=
  hasBasis_biInf_principal'
    (fun _ hi _ hj => ⟨_,lt_min hi hj, fun _ h => Trial.Good.mono h (min_le_left ..),
      fun _ h => Trial.Good.mono h (min_le_right ..)⟩)
    ⟨1,one_pos⟩

lemma eventually_good (he : 0 < ε) : ∀ᶠ t in trials m J, t.Good m J ε :=
  trials_basis.mem_of_mem he

lemma trials_neBot [Finite B] (hm : m.Valid) (hv : J.Valid) :
    NeBot (trials m J) :=
  trials_basis.neBot_iff.mpr fun he =>
    let ⟨_,ht,_⟩ := exists_trial hm hv he
    ⟨_,ht⟩

open Topology

lemma tendsto_trials {X : Type*} {l : Filter X}
    {t : X → Trial ι B M} {eps : X → ℝ}
    (lim : Tendsto eps l (𝓝 0)) (h : ∀ᶠ x in l, (t x).Good m J (eps x)) :
    Tendsto t l (trials m J) :=
  trials_basis.tendsto_right_iff.mpr fun _ he =>
    (h.and (lim.eventually (ge_mem_nhds he))).mono fun _ hx => hx.1.mono hx.2

lemma trials_full_frequently [Finite B] (hm : m.Valid) (hv : J.Valid) :
    ∃ᶠ t in trials m J, t.stage.Full m.σ :=
  trials_basis.frequently_iff.mpr fun _ he => exists_trial hm hv he

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
