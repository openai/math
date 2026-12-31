module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger.Approx

/-!
# Passage to the limit in comparison
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly.Ledger

open CFT WeilAtlas

variable {F E : GObj} {D W : Type} [Group D] [TopologicalSpace D]
  [Group W] [TopologicalSpace W] {A : Ledger D} {B : Ledger W}

theorem Target.tendsto_one (t : B.Target) {L : Filter W}
    (hg : Tendsto B.gal L (𝓝 (B.gal 1)))
    (h : ∀ {F : GObj} (f : High F), Tendsto (B.mark f.toArrow) L (𝓝 1)) :
    L ≤ 𝓝 1 := by
  let X := AbsGal ℚ × ((i : Σ F, High F) → IdeleClass i.1)
  let e (w) : X := (B.gal w, fun i => B.mark i.2.toArrow w)
  have c : Continuous e :=
    B.gal.continuous.prodMk (continuous_pi (fun i => B.continuous _))
  have p : IsProperMap e :=
    isProperMap_of_comp_of_t2 c (show Continuous (fun x : X => x.2 ⟨_,base⟩) by
      exact (continuous_apply (⟨_,base⟩ : Σ F, High F)).comp continuous_snd) t.proper
  have l : Tendsto e L (𝓝 (e 1)) :=
    hg.prodMk_nhds (tendsto_pi_nhds.mpr (fun i => by
      dsimp
      rw [B.one]
      exact h _))
  have fiber : e ⁻¹' {e 1} = {1} := Set.ext fun w => by
    constructor
    · intro (hw : e w = e 1)
      apply t.separates
      intro F f
      have g : B.gal w = 1 := (congrArg Prod.fst hw).trans (map_one B.gal)
      exact ⟨show B.gal w ∈ f.range by rw [g]; exact f.range.one_mem,
        (congrFun (congrArg Prod.snd hw) ⟨_,f⟩).trans (B.one _)⟩
    · rintro rfl; rfl
  rw [← nhdsSet_singleton,← fiber]
  exact (tendsto_iff_comap.mp l).trans p.isClosedMap.comap_nhds_le

variable [IsTopologicalGroup W]

theorem Respects.continuous [IsTopologicalGroup D] {u : D →* W}
    (h : A.Respects B u) (t : B.Target) :
    Continuous u := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt,map_one]
  apply t.tendsto_one
  · rw [tendsto_map'_iff,
        show _ ∘ _ = _ from funext h.gal, ← map_one u, h.gal]
    exact A.gal.continuous.tendsto _
  · intro F f
    rw [tendsto_map'_iff]
    have l := (A.continuous f.toArrow).tendsto 1
    rw [A.one] at l
    exact l.congr' (eventually_of_mem ((A.op f.toArrow).mem_nhds (A.over _).one_mem)
      fun x hx => (h.mark (A.high f) x hx).symm)

variable [GlobalFormation]

theorem tail (T : Atlas P Q) (i : Posn F) :
    ∀ᶠ n in atTop, (T.f n).range ≤ i.range :=
  (T.eventually_cut i).mono fun _ h => h.elim fun _ d => d.le

theorem gal_small (T : Atlas P Q) {x : ℕ → AbsGal ℚ}
    (h : ∀ n, x n ∈ (T.f n).range) : Tendsto x atTop (𝓝 1) := by
  intro U hU
  obtain ⟨n,hn⟩ := T.basis.mem_iff.mp hU
  exact (eventually_ge_atTop n).mono fun m hm => hn (T.basis.antitone hm (h m))

omit [IsTopologicalGroup W] in
theorem Target.small (t : B.Target) (T : Atlas P Q) {x : ℕ → W}
    (h : ∀ n, x n ∈ B.over (T.f n).toArrow ∧ B.mark (T.f n).toArrow (x n) = 1) :
    Tendsto x atTop (𝓝 1) := by
  apply t.tendsto_one
  · rw [tendsto_map'_iff,map_one]
    exact gal_small T (fun n => (h n).1)
  · intro F f
    rw [tendsto_map'_iff]
    refine tendsto_const_nhds.congr' ((tail T f.toArrow).mono fun n hn => ?_)
    obtain ⟨g,hg⟩ := f.toArrow.factors _ hn
    rw [Function.comp_apply,t.coherent (B.high f) (B.high (T.f n)) g hg _ (h n).1,
      (h n).2,map_one]

variable [T2Space W] [IsTopologicalGroup D]

theorem lift (t : B.Target) (ha : A.Coherent)
    (d : A.Full ∨ A.Plenty B)
    (p : ∀ {F : GObj} (f : High F), ∃ u, A.Approx B f u) :
    ∃ u : D →ₜ* W, A.Respects B u := by
  obtain ⟨T⟩ := exists_atlas P Q
  choose u hu using fun n => p (T.f n)
  let U := Ultrafilter.of (atTop (α := ℕ))
  have lim (x) : ∃ w, Tendsto (fun n => u n x) (U : Filter ℕ) (𝓝 w) := by
    have c := t.proper.isCompact_preimage (isCompact_singleton (x := A.mark base.toArrow x))
    have e (n) := (hu n).lower ha d t.toFull (fun y _ => mem_base y) (A.high base) x (A.base_mem _)
    obtain ⟨w,-,hw⟩ := c.ultrafilter_le_nhds (U.map (fun n => u n x))
      (le_principal_iff.mpr (mem_map.mpr (Eventually.of_forall e)))
    exact ⟨w,hw⟩
  choose v hv using lim
  have le : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have m (x y) : v (x*y) = v x * v y := by
    have s := t.small T fun n => ⟨(hu n).defect_mem x y,(hu n).mul x y⟩
    exact (div_eq_one.mp (tendsto_nhds_unique
      (((hv x).mul (hv y)).div' (hv (x*y))) (s.mono_left le))).symm
  let r : D →* W := ⟨⟨v, by simpa using m 1 1⟩, m⟩
  have h : A.Respects B r := by
    constructor
    · intro x
      have g : Tendsto (fun n => B.gal (u n x) / A.gal x) atTop (𝓝 1) := by
        apply gal_small T
        intro n
        rw [← (T.f n).one_iff,map_div,div_eq_one]
        exact (hu n).proj x
      exact div_eq_one.mp (tendsto_nhds_unique
        (((B.gal.continuous.tendsto _).comp (hv x)).div' tendsto_const_nhds) (g.mono_left le))
    · intro F i wi x hx
      apply tendsto_nhds_unique (((B.continuous i).tendsto _).comp (hv x))
      exact tendsto_const_nhds.congr' (le ((tail T i).mono fun n hn =>
        ((hu n).lower ha d t.toFull hn wi x hx).symm))
  exact ⟨⟨r, h.continuous t⟩,h⟩

omit [T2Space W] in
/-- A closed subgroup covering Galois and surjecting on marks is everything. -/
theorem Target.promotion (t : B.Target) (H : Subgroup W)
    (hc : IsClosed (H : Set W))
    (h : ∀ {F : GObj} (f : High F), (∀ g, ∃ x ∈ H, B.proj f x = g) ∧
      (∀ c, ∃ x ∈ H, x ∈ B.over f.toArrow ∧ B.mark f.toArrow x = c))
    (z : W) : z ∈ H := by
  obtain ⟨T⟩ := exists_atlas P Q
  have step {F : GObj} (f : High F) : ∃ w ∈ H, z/w ∈ B.over f.toArrow ∧
      B.mark f.toArrow (z/w) = 1 := by
    obtain ⟨x,hx,g⟩ := (h f).1 (B.proj f z)
    have hm : z/x ∈ B.over f.toArrow := (B.one_iff ..).mp (by rw [map_div,g,div_self'])
    obtain ⟨y,hy,m,e⟩ := (h f).2 (B.mark f.toArrow (z/x))
    refine ⟨y*x,H.mul_mem hy hx,?_⟩
    rw [div_mul_eq_div_div_swap]
    exact ⟨(B.over _).div_mem hm m, by rw [B.div hm m,e,div_self']⟩
  choose w hw p using fun n => step (T.f n)
  have l := (t.small T p).inv.mul (tendsto_const_nhds (x := z))
  have : Tendsto w atTop (𝓝 z) := by simpa using l
  exact hc.mem_of_tendsto this (Eventually.of_forall hw)

end OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
