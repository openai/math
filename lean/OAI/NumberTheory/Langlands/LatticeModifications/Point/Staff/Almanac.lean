module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff.Ice

/-! # Weather bulletin, including drifted dawn detectors -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff

open Filter _root_.Topology Wall FieldSetup Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {I : Type} (s : Study l I)

open Garland Rates Drift MGL

def Morning (i : I) (δ : Offset S.n F) (x : Actor s i) : Prop :=
  x.string false ∈ s.blotter.center i ∧
  ∃ g ∈ s.blot.mask, x.label = s.blot.addr (δ * g)

variable {s} (t : Deck s)

structure Bulletin (F₀ : S.Metar) (r u : ℝ) (T : Patch s)
    (i) (δ : Offset S.n F) : Prop where
  dawn (x) : Morning s i δ x →
    Mild (plates s x) F₀ r u ∧ Silent t.b t.iter r u (plates s x)
  mild (x : Actor s i) (w) (d) : landed s T x w d → u / cap r ≤ d →
    Mild (plates s (x.window w)) F₀ r u

def Calm (A : roots s) (K : Set (FinGL S.n F)) (F₀ : S.Metar) (r : ℝ) : Prop :=
  ∀ T : Patch s, (∀ i, T.root i ∈ A) → T.Roof K (pot r 0.030) →
    ∀ δ, Tendsto δ s.U.f (𝓝 1) → ∀ᶠ u in 𝓝[>] (0:ℝ),
      ∀ᶠ i in s.U.f, Bulletin t F₀ r u T i (δ i)

variable (s) in
private lemma dawn_roof (h : S.RoofLaws) :
    ∃ K : Set (FinGL S.n F), IsCompact K ∧ ∀ᶠ r in atTop, ∀ᶠ δ in 𝓝 1,

      ∀ g ∈ s.blot.mask, s.blot.addr (δ * g) ∈ S.roof K (pot r 0.030) := by
  obtain ⟨V,vc,hV⟩ := exists_compact_mem_nhds (1 : Offset S.n F)
  have c : Continuous fun z : Offset S.n F × Offset S.n F => s.blot.addr (z.1 * z.2) := by
    unfold Blot.addr
    fun_prop
  obtain ⟨K,hK,H,-,hH⟩ := h.covers ((vc.prod s.blot.mask.isJordan.compact).image c)
  have ht : Tendsto (fun r => pot r 0.030) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num))
  refine ⟨K,hK,?_⟩
  filter_upwards [ht.eventually (eventually_ge_atTop H)] with r hr
  filter_upwards [hV] with δ hd g hg
  exact S.roof_mono Set.Subset.rfl hr (hH ⟨(δ,g), ⟨hd,subset_closure hg⟩, rfl⟩)

variable (s)

private lemma sunshine :
    ∃ d > (0 : ℝ), ∀ᶠ i in s.U.f, TagSynch d (s.q i).tag (fun _ => Tag.residual p _) ∧
      ∀ x ∈ s.blotter.center i, Tags.String.Synch d s.root x := by
  obtain ⟨d,pos,tag⟩ := TagSynch.residual (Q s).tag
  obtain ⟨d',pos',near⟩ := s.light.near
  refine ⟨_,lt_min pos pos',?_⟩
  have ev : ∀ᶠ i in s.U.f, TagSynch d (s.q i).tag (Q s).tag :=
    eventually_all.mpr fun _ => s.climate.venue _ (memSlot s) _ _
  filter_upwards [ev, near] with i hi hi'

  obtain ⟨x,hx,r⟩ := hi'
  refine ⟨(hi.trans tag).mono (min_le_left _ _), fun y hy => ?_⟩
  have : y = x := Option.some.inj (Eq.trans (Eq.symm hy) hx)
  exact this ▸ r.mono (min_le_right ..)

private def lats (A : roots s) : Set (S.Lat0 p) :=
  insert (s.root.lat (Fin.last _)) (Set.range fun j : ↥A => (radio j.val).lat (Fin.last _))

variable {s} {t}

lemma Deck.Ready.calm [HaveLocale] (hr : t.Ready) (h : S.RoofLaws)
    (A : roots s) {K} (hK : IsCompact K) :
    ∃ F₀, ∀ᶠ r in atTop, Calm t A K F₀ r := by
  obtain ⟨L,hL,hroof⟩ := dawn_roof s h
  have fin : (lats s A).Finite := (Set.finite_range _).insert _
  obtain ⟨n,u₀,pos,fc⟩ := Flurry.forecast l s.shape fin
  let F₀ : S.Metar := ⟨K ∪ L,hK.union hL,n⟩
  refine ⟨F₀,?_⟩
  filter_upwards [hroof] with r roof T ha ht δ hδ
  obtain ⟨d,pd,sun⟩ := sunshine s
  obtain ⟨song,term,hush⟩ := hr.hush
  have small (c) : ∀ᶠ u in 𝓝[>] (0:ℝ), c*u < min u₀ d :=
    mem_nhdsWithin_of_mem_nhds <|
      (continuous_const.mul continuous_id').continuousAt.eventually
        (gt_mem_nhds (by simpa using lt_min pos pd))
  have silent : Tendsto (fun u => cap r ^ 3 * u) (𝓝[>] 0) (𝓝[>] 0) := by

    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun u => cap r ^ 3 * u) from
        continuous_const.mul continuous_id').tendsto 0
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Set.mem_Ioi.mpr (mul_pos (by positivity) hu)
  filter_upwards [silent.eventually hush, small (pot r 0.020), small (cap r)⁻¹,
    small (cap r ^ 3)] with u hsong tag clear bound
  rw [inv_mul_eq_div, lt_min_iff] at clear
  filter_upwards [sun, hδ.eventually roof] with i sun' hd
  have tags := sun'.1.mono (lt_min_iff.mp tag).2.le
  constructor
  · rintro x ⟨center,g,hg,label⟩
    have near := sun'.2 _ center
    have hx : x.label ∈ S.roof F₀.level (pot r 0.030) := by
      rw [label]
      exact S.roof_mono Set.subset_union_right le_rfl (hd g hg)
    refine ⟨fun _ => ?_,song,term,fun c => ?_⟩
    · exact fc.weather (q := s.q i) (F₀ := F₀) (x := x) tags hx
         clear.1.le (Set.mem_insert _ _) ((near.mono clear.2.le).lat _) false
    · have sync := near.symm.mono (lt_min_iff.mp bound).2.le
      have pres : (s.q i).Presents (plates s x c) (x.string false) := (s.q i).presents_plate ..
      apply hsong
      · intro j
        rw [pres.vertex]
        exact sync.lat j
      · intro j
        rw [pres.aux]
        exact sync.aux j
  · rintro x w b ⟨-,j,hx,near⟩ le _
    have high : (x.window w).label ∈ S.roof F₀.level (pot r 0.030) :=

      S.roof_mono Set.subset_union_left le_rfl
        (ht _ (fun _ => (x.window w).label) (T.print_subset j (trace_print _ _ hx)))
    have low : (radio (T.root j)).lat (Fin.last _) ∈ lats s A :=
      Set.mem_insert_of_mem _ ⟨⟨_,ha j⟩,rfl⟩
    exact fc.weather (q := s.q i) (F₀ := F₀) (x := x.window w) tags high
       clear.1.le low ((near.mono le).symm.lat _) false

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Staff
