module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.StaffBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.AngleCuts
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dial
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Detection at a split spot

A long string auto-reference has nonzero full trace. We can use the
same reference and target transmission gain as the arch slack tends
to zero, up to a controlled common phase, by the reservoir property.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open Grid GlobalLanglandsGroup Filter Topology

private lemma rate_gap (d : ℕ) :
    Tendsto (fun j : ℕ => rate (j+d) false - rate j false) atTop (𝓝 0) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : Tendsto (fun j : ℕ => 1 / ((↑(j+d):ℝ) + 1/2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat _)))
    simpa [← Nat.add_assoc, rate_succ, add_sub_right_comm] using ih.add h

private lemma rate_mono : Monotone (fun j => rate j false) :=
  monotone_nat_of_le_succ fun n => by
    simp only [rate_succ,Bool.false_eq_true,↓reduceIte,le_add_iff_nonneg_right]
    positivity


variable [PeriodRings]
    (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {z : Spot F} {X Y : FRep (QpBar ℓ) (AbsGal F)} {n : ℕ} {τ : F →+* QpBar ℓ}
    [GeoAPI]

set_option backward.isDefEq.respectTransparency.types false in
private lemma pair_lower [SplitAngles K] [ArchAPI K] (i : ImagSplit F ℓ)
    (hx : Cool ι X) (hy : Cool ι Y) (sx : X.Simple) (sy : Y.Simple) {j : ℕ}
    (gap : ∀ a ∈ X.ht τ, ∀ b ∈ Y.ht τ, a+j ≤ b) :
    rate j false ≤ pairScore K e ι X Y := by
  have arch {U} (u : Cool ι U) :
      (aut K e ι U).archWeights (ι.toRingHom.comp τ) = (U.ht τ).map node := by
    simpa [node] using (SplitAngles.angles (K := K) e i u τ)
  have dx := sx.dim_pos
  have dy := sy.dim_pos
  rw [pairScore,score_imag i.1 _ (ι.toRingHom.comp τ),angle_tensor,
    arch hx, arch hy, angleCost_nodes,le_div_iff₀ (by positivity)]
  have h : tally (X.ht τ) (fun _ => tally (Y.ht τ) (fun _ => rate j false)) ≤
      interaction (X.ht τ) (Y.ht τ) :=
    tally_mono fun a ha => tally_mono fun b hb => rate_mono (by have := gap a ha b hb; omega)
  rw [tally_const,tally_const,hx.geom.ht_card,hy.geom.ht_card,nsmul_eq_mul,nsmul_eq_mul] at h
  rwa [mul_comm, mul_assoc]


variable {K e}

set_option backward.isDefEq.respectTransparency.types false in
private lemma turn (r : Reservoir K e ι z n) {U} (hu : r.has U) (ht : U.ht τ = {1}) (m : ℕ) :
    ∃ V, r.has V ∧ V.ht τ = {(m:ℤ)} := by
  induction m with
  | zero => exact ⟨1,r.one, FRep.ht_one τ⟩
  | succ m ih =>
    obtain ⟨V,hv,h⟩ := ih
    exact ⟨_,r.tensor hv hu, by
      rw [(r.cool hv).geom.ht_tensor (r.cool hu).geom,h,ht]
      simp⟩

omit [GeoAPI] in
private lemma width [WeightConjugation] (i : ImagQuad F)
    (hx : Cool ι X) (hy : Cool ι Y) {b : ℤ} {k : ℕ}
    (h : ∀ a, a ∈ X.ht τ ∨ a = 0 ∨ a ∈ Y.ht τ → b-k ≤ a ∧ a ≤ b) (υ : F →+* QpBar ℓ) :
    ∃ c, ∀ a, a ∈ X.ht υ ∨ a = 0 ∨ a ∈ Y.ht υ → c-k ≤ a ∧ a ≤ c := by
  by_cases hn : τ = υ
  · exact ⟨b,hn ▸ h⟩
  rw [hx.ht_imag i hn,hy.ht_imag i hn]
  refine ⟨k-b, ?_⟩
  rintro a (ha|rfl|ha)
  · obtain ⟨a,hb,rfl⟩ := Multiset.mem_map.mp ha
    have := h a (.inl hb)
    omega
  · have := h 0 (.inr (.inl rfl))
    omega
  · obtain ⟨a,hb,rfl⟩ := Multiset.mem_map.mp ha
    have := h a (.inr (.inr hb))
    omega


variable [WeightConjugation] [SplitAngles K] [ArchAPI K] [SatakeAPI K] [LiftAPI K]

private lemma shift (i : ImagSplit F ℓ) (g : Ground K e ι)
    (r : Reservoir K e ι z (n+1)) {U} (hu : r.has U) (ht : U.ht τ = {1})
    (hx : Cool ι X) (sx : X.Simple) (dx : X.dim ≤ n+1)
    (hy : Staff K e ι z.prime n Y) {δ : ℝ} (hd : 0 < δ) :
    ∃ V, r.has V ∧ V.dim = 1 ∧
      ∃ k, Tray K e ι z.prime (n+1) δ k X (Y.tensor V) := by
  obtain ⟨d,h⟩ := exists_fits (X.ht τ + Y.ht τ)
  obtain ⟨fx,fy⟩ := fits_add.mp h
  obtain ⟨j,hj⟩ := ((rate_gap (4*d)).eventually (gt_mem_nhds hd)).exists
  obtain ⟨V,hv,v⟩ := turn r hu ht (j+2*d)
  have cv := r.cool hv
  have dv : V.dim = 1 := by rw [← cv.geom.ht_card τ,v,Multiset.card_singleton]
  have s := hy.on_line g cv dv
  have sy := s.simple g
  have off b (hb : b ∈ (Y.tensor V).ht τ) : (j:ℤ)+d ≤ b ∧ b ≤ j+3*d := by
    rw [hy.cool.geom.ht_tensor cv.geom,v] at hb
    obtain ⟨a,ha,ha'⟩ := Multiset.mem_bind.mp hb
    rw [Multiset.map_singleton, Multiset.mem_singleton] at ha'
    have ha'' := fy a ha
    unfold Has at ha''
    omega
  have low : rate (j+4*d) false - δ ≤ rate j false := sub_le_comm.mp hj.le

  unfold Fits Has at fx
  exact ⟨V,hv,dv,j+4*d,{
    simple_x := sx
    simple_y := sy
    short := dx
    long := s.dim.le
    tall := s.tall
    interval := width i.1 hx s.cool (b := (j:ℤ)+3*d) (τ := τ) (by
      rintro a (ha|rfl|ha)
      · have := fx a ha; omega
      · omega
      · have := off a ha; omega)
    cost_x := low.trans (pair_lower K e i hx s.cool sx sy (τ := τ) fun a ha b hb => by
      have := off b hb; have := fx a ha; omega)
    cost_one := low.trans (pair_lower K e i Cool.one s.cool FRep.simple_one sy (τ := τ) (by
      rw [FRep.ht_one]
      intro a ha b hb
      have := Multiset.mem_singleton.mp ha
      have := off b hb; omega))
  }⟩


variable [Lines K] [Glass] [HasStaff K] [PalettePressure K]

private lemma detect (i : ImagSplit F ℓ) (g : Ground K e ι)
    (sp : Split (fieldMask e) z.prime.val) (ne : z.prime.val ≠ ℓ)
    (hx : Cool ι X) (sx : X.Simple) :
    z.geo ι X = z.spectral K e ι X := by
  obtain ⟨Y,hy⟩ := HasStaff.get g z.prime X.dim
  let τ := (algebraMap ℚ_[ℓ] (QpBar ℓ)).comp i.2.some
  obtain ⟨U,hu⟩ := exists_dial K i.1 e ι τ 1
  obtain ⟨r,hr⟩ := PalettePressure.supply g (fun _ => no_chord i.1) z ne sp
    (Nat.succ_pos X.dim) (X := ![X,Y,U]) (by
      intro a
      fin_cases a
      · exact hx
      · exact hy.cool
      · exact hu.cool)
  have rx : r.has X := hr 0
  have ry : r.has Y := hr 1
  have ru : r.has U := hr 2
  have cm {Z} (hz : Cool ι Z) : z.geo ι Z ∈ maximalCM ℂ :=
    (Glass.glass hz (v := z.v) ne).cm z.w
  refine Palette.detect (T := r.T) (cm hx) (cm hy.cool) (hy.spectral_ne g) r.pos ?_
  intro δ hd
  obtain ⟨V,hv,dv,k,t⟩ := shift i g r ru hu.ht hx sx (Nat.le_succ _) hy hd
  have cv := r.cool hv
  obtain ⟨ph,norm⟩ := phase_line g ne cv dv
  refine ⟨_,cm cv,by rw [ph]; exact norm,?_⟩

  have h : z.geo ι V * z.geo ι Y = z.geo ι (Y.tensor V) :=
    (mul_comm ..).trans (gRead_tensor ..).symm
  have a : z.geo ι V * z.spectral K e ι Y = z.spectral K e ι (Y.tensor V) := by
    rw [ph]
    exact (mul_comm ..).trans (g.aRead_tensor hy.cool cv ..).symm
  rw [h,a]
  exact r.bound rx (r.tensor ry hv) t

variable (K)

public theorem splitTrace [WeakBase K] : SplitTrace K where
  spec e _ _ _ X v i sx hx hw sp ne w hd := by
    have h := detect i (Ground.imag K e _ i) (z := ⟨v,w,hd⟩) (split_imag e sp)
      ne ⟨hx,hw⟩ sx
    exact (div_left_inj' (by exact_mod_cast sx.dim_pos.ne')).mp h.symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
